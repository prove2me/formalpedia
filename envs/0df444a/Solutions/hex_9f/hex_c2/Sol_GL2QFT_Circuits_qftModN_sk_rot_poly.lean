-- Prove2me | solution 1 for GL2QFT.Circuits.qftModN_sk_rot_poly
-- status  : ACCEPTED   (disprove)
-- author  : @marozols
-- created : 2026-11-30T02:18:16.622422+00:00
-- url     : https://prove2.me/submissions/9250e18a-09ae-4df8-8f3d-61dc6b518088

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity Filter Topology
namespace OneQubitDet

private theorem sum_qubits1 {α : Type*} [AddCommMonoid α] (f : Qubits 1 → α) :
    ∑ q : Qubits 1, f q = f (fun _ => false) + f (fun _ => true) := by
  let e : Qubits 1 ≃ Bool := ⟨fun q => q 0, fun b _ => b,
    fun q => by funext i; fin_cases i; rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun q => by
    dsimp [e]; congr 1; funext i; fin_cases i; rfl)]
  rw [Fintype.sum_bool, add_comm]

private theorem circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

private theorem circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private abbrev zeroQ : Qubits 1 := fun _ => false
private abbrev oneQ : Qubits 1 := fun _ => true
private def det2 (M : Matrix (Qubits 1) (Qubits 1) ℂ) : ℂ :=
  M zeroQ zeroQ * M oneQ oneQ - M zeroQ oneQ * M oneQ zeroQ

private theorem det_mul (M N : Matrix (Qubits 1) (Qubits 1) ℂ) :
    det2 (M*N) = det2 M * det2 N := by
  simp only [det2,Matrix.mul_apply,sum_qubits1]
  ring

private theorem wire_entry (M : Matrix Bool Bool ℂ) (i : Fin 1) (x y : Qubits 1) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) x y = M (x 0) (y 0) := by
  have h : ∀ j : Fin 1, j ∉ Set.range (wire1 i) → x j=y j := by
    intro j hj
    exact (hj ⟨0, Subsingleton.elim _ _⟩).elim
  change (if ∀ j : Fin 1, j ∉ Set.range (wire1 i) → x j = y j then M (x i) (y i) else 0) = _
  rw [if_pos h]
  change M (x i) (y i) = _
  rw [Subsingleton.elim i 0]

private theorem wire_det (M : Matrix Bool Bool ℂ) (i : Fin 1) :
    det2 (embedOp (Gate.ofMatrix1 M).mat (wire1 i)) =
      M false false * M true true - M false true * M true false := by
  simp only [det2,wire_entry,zeroQ,oneQ]

private theorem instr_det (i : Instr 1) :
    (det2 (embedOp (instrApp i).gate.mat (instrApp i).wires)) ^ 8 = 1 := by
  cases i with
  | h i =>
    change det2 (embedOp (Gate.ofMatrix1 hadamard).mat (wire1 i)) ^ 8 = 1
    rw [wire_det]
    norm_num [hadamard]
    have h : (Real.sqrt 2 : ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    ring_nf at h ⊢
    rw [show 16=2*8 by decide, pow_mul, h]
    norm_num
  | s i =>
    change det2 (embedOp (Gate.ofMatrix1 phaseS).mat (wire1 i)) ^ 8 = 1
    rw [wire_det]
    norm_num [phaseS,Matrix.diagonal_apply]
    rw [show 8=2*4 by decide,pow_mul,Complex.I_sq]
    norm_num
  | t i =>
    change det2 (embedOp (Gate.ofMatrix1 gateT).mat (wire1 i)) ^ 8 = 1
    rw [wire_det]
    simp only [gateT,Matrix.diagonal_apply,if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,
      one_mul,zero_mul,sub_zero]
    rw [← Complex.exp_nat_mul,show (8:ℕ)*(Complex.I*Real.pi/4) = 2*Real.pi*Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  | x i =>
    change det2 (embedOp (Gate.ofMatrix1 pauliX).mat (wire1 i)) ^ 8 = 1
    rw [wire_det]
    norm_num [pauliX]
  | cnot i j hij => exact (hij (Subsingleton.elim _ _)).elim

private theorem circuit_det (c : List (Instr 1)) : det2 (circUnitary c) ^ 8 = 1 := by
  induction c with
  | nil =>
    rw [circUnitary_nil]
    have h : zeroQ ≠ oneQ := fun e => Bool.false_ne_true (congrFun e 0)
    simp [det2, Matrix.one_apply, h, Ne.symm h]
  | cons i c ih =>
    rw [show i::c = [i]++c from rfl, circUnitary_append,det_mul,mul_pow,ih,one_mul]
    have he : circUnitary [i] = embedOp (instrApp i).gate.mat (instrApp i).wires := by
      simp [circUnitary,Circuit.unitary]
    rw [he,instr_det]

private def A : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun i j =>
  if i=j then (if i 0 then (Real.cos (Real.pi / (2 : ℝ)^3) : ℂ) +
    (Real.sin (Real.pi / (2 : ℝ)^3) : ℂ) * Complex.I else 1) else 0

private theorem target_det : det2 A ^ 8 = -1 := by
  have h : zeroQ ≠ oneQ := fun e => Bool.false_ne_true (congrFun e 0)
  simp only [det2,A,Matrix.of_apply,if_pos rfl,if_neg h,if_neg (Ne.symm h),zero_mul,sub_zero]
  change (1 * ((Real.cos _ : ℂ) + (Real.sin _ : ℂ) * Complex.I))^8 = _
  rw [one_mul, ← Complex.exp_ofReal_mul_I, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2 <;> push_cast <;> ring

private theorem coordinate_error (c : List (Instr 1)) (ε : ℝ)
    (h : Implements (circUnitary c) id id A ε) (i j : Qubits 1) :
    ‖(circUnitary c) i j - A i j‖ ≤ ε := by
  let v := EuclideanSpace.single j (1 : ℂ)
  have hembed (z : EuclideanSpace ℂ (Qubits 1)) : embedVec id z = z := by
    apply WithLp.ofLp_injective
    funext q
    simp [embedVec]
  have e := h v
  rw [hembed, hembed, show ‖v‖=1 by simp [v], mul_one] at e
  refine (le_trans ?_ e)
  have hp := PiLp.norm_apply_le (act (circUnitary c) v - WithLp.toLp 2 (A.mulVec v.ofLp)) i
  simpa [act, Matrix.mulVec, dotProduct, v, EuclideanSpace.single_apply, eq_comm] using hp

private theorem impossible (h : ∀ k : ℕ, ∃ c : List (Instr 1),
    Implements (circUnitary c) id id A ((1/2:ℝ)^k)) : False := by
  choose c hc using h
  have hh (i j : Qubits 1) : Tendsto (fun k => circUnitary (c k) i j) atTop (𝓝 (A i j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun k => coordinate_error (c k) _ (hc k) i j)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd := (((hh zeroQ zeroQ).mul (hh oneQ oneQ)).sub ((hh zeroQ oneQ).mul (hh oneQ zeroQ))).pow 8
  change Tendsto (fun k => det2 (circUnitary (c k)) ^ 8) atTop (𝓝 (det2 A ^ 8)) at hd
  simp only [circuit_det,target_det] at hd
  have hz : (1 : ℂ) = -1 := tendsto_nhds_unique tendsto_const_nhds hd
  norm_num at hz

end OneQubitDet
open OneQubitDet

theorem solution : ¬ (
    ∃ (f : Str → Str) (C : ℕ), PolyTimeComputable f ∧
      ∀ (W k N : ℕ), 1 ≤ N → N ≤ 2 ^ W →
        ∃ (c_phi c_fix : List (Instr 1)) (rotCircs : ℕ → List (Instr 1)),
          let t := 2 * W + 2 * k + 12
          let b := W + k + 10
          let H := 2 * W + 3 * k + 30
          let k_sk := 2 * W + 3 * k + 20
          let ε_sk : ℝ := 28 / (2 : ℝ) ^ H + (1 / 2 : ℝ) ^ (k_sk + 8)
          let m := Nat.clog 2 (4 * N) - 2
          let M : ℝ := (2 ^ m : ℕ)
          f (encNat W ++ encNat k ++ LocalHamiltonian.encBin N) =
            encCirc ([c_phi, c_fix] ++ (List.range (t + 2)).map rotCircs) ∧
          c_phi.length ≤ C * (W + k + C) ^ 4 ∧
          c_fix.length ≤ C * (W + k + C) ^ 4 ∧
          (∀ j ≤ t + 1, (rotCircs j).length ≤ C * (W + k + C) ^ 4) ∧
          (2 * (t : ℝ) ^ 2 + 2 * (b : ℝ) + 5) * ε_sk ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ∧
          (∀ j ≤ t + 1, Implements (circUnitary (rotCircs j)) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (Real.cos (Real.pi / (2 : ℝ) ^ j) : ℂ) + (Real.sin (Real.pi / (2 : ℝ) ^ j) : ℂ) * Complex.I else 1) else 0) ε_sk) ∧
          Implements (circUnitary c_phi) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) + (Real.sqrt (M / (4 * N)) : ℂ) * Complex.I else 1) else 0) ε_sk ∧
          Implements (circUnitary c_fix) (fun q => q) (fun q => q)
            (Matrix.of fun q1 q2 => if q1 = q2 then (if q1 0 then (-Real.sqrt (M / (4 * N)) : ℂ) + (Real.sqrt ((4 * (N : ℝ) - M) / (4 * N)) : ℂ) * Complex.I else 1) else 0) ε_sk) := by
  rintro ⟨f,C,_,hs⟩
  apply impossible
  intro k
  obtain ⟨_,_,r,hr⟩ := hs 1 k 1 (by decide) (by decide)
  have hb := hr.2.2.2.2.1
  have hc := hr.2.2.2.2.2.1 3 (by omega)
  refine ⟨r 3, fun ψ => ?_⟩
  apply (hc ψ).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hleft : (0 : ℝ) ≤ 28 / 2 ^ (2 * 1 + 3 * k + 30) + (1 / 2 : ℝ) ^ (2 * 1 + 3 * k + 20 + 8) := by positivity
  have ht : (1 : ℝ) ≤ 2 * ((2*1+2*k+12 : ℕ) : ℝ)^2 + 2 * ((1+k+10 : ℕ) : ℝ) + 5 := by nlinarith [sq_nonneg (((2*1+2*k+12 : ℕ) : ℝ)), Nat.cast_nonneg (α := ℝ) (1+k+10)]
  have hh := mul_le_mul_of_nonneg_right ht hleft
  rw [one_mul] at hh
  exact (hh.trans hb).trans (by nlinarith [show (0:ℝ) ≤ (1/2:ℝ)^k by positivity])
