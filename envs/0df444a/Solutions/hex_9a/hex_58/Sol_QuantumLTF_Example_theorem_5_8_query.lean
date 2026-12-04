-- Prove2me | solution 1 for QuantumLTF.Example.theorem_5_8_query
-- status  : ACCEPTED   (disprove)
-- author  : @stockfish-soup
-- created : 2026-12-03T09:49:02.324635+00:00
-- url     : https://prove2.me/submissions/46eb4a96-a4d7-432e-9da4-5b4a29f57fce

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

namespace FixedPointCounterexample

-- Adapted from the Householder construction in the proof of continuous Theorem 5.12.
section Householder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def householderFun (v : H) (f : H) : H :=
  ((2 / (‖v‖ ^ 2 : ℝ) : ℝ) : ℂ) • (inner ℂ v f • v) - f

lemma householderFun_invol {v : H} (hv : v ≠ 0) (f : H) :
    householderFun v (householderFun v f) = f := by
  unfold householderFun
  have h_in : inner ℂ v (((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v f • v) - f) = inner ℂ v f := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]
    push_cast
    have hv_c : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    field_simp [hv_c]
    ring
  rw [h_in]
  abel

lemma householderFun_norm {v : H} (hv : v ≠ 0) (f : H) :
    ‖householderFun v f‖ = ‖f‖ := by
  have hv2 : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  unfold householderFun
  rw [@norm_sub_sq ℂ H]
  have h_t1 : ‖((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v f • v)‖ ^ 2 =
      4 / ‖v‖ ^ 2 * ‖inner ℂ v f‖ ^ 2 := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [hv2]
    ring
  have h_t2 : RCLike.re (inner ℂ (((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v f • v)) f) =
      2 / ‖v‖ ^ 2 * ‖inner ℂ v f‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_left]
    simp only [Complex.conj_ofReal]
    have h_conj : (starRingEnd ℂ) (inner ℂ v f) * inner ℂ v f = ((‖inner ℂ v f‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h_conj, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  rw [h_t1, h_t2]
  ring

noncomputable def householderEquiv {v : H} (hv : v ≠ 0) : H ≃ₗᵢ[ℂ] H where
  toFun := householderFun v
  invFun := householderFun v
  left_inv := householderFun_invol hv
  right_inv := householderFun_invol hv
  map_add' x y := by
    unfold householderFun
    rw [inner_add_right, add_smul, smul_add]
    abel
  map_smul' c x := by
    unfold householderFun
    rw [inner_smul_right, RingHom.id_apply, smul_smul, smul_smul, smul_sub, smul_smul]
    congr 1
    ring_nf
  norm_map' := householderFun_norm hv

lemma householderEquiv_apply_of_real_inner {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (him : (inner ℂ x y).im = 0) (hre : 0 ≤ (inner ℂ x y).re) :
    ∃ hv : x + y ≠ 0, householderEquiv hv x = y := by
  have h_sq : ‖x + y‖ ^ 2 = 2 * (1 + (inner ℂ x y).re) := by
    rw [@norm_add_sq ℂ H, hx, hy]
    simp only [RCLike.re_to_complex]
    ring
  have hv_pos : 2 ≤ ‖x + y‖ ^ 2 := by linarith
  have hv : x + y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_pos
    norm_num at hv_pos
  refine ⟨hv, ?_⟩
  change householderFun (x + y) x = y
  unfold householderFun
  have h_in : inner ℂ (x + y) x = ((1 + (inner ℂ x y).re : ℝ) : ℂ) := by
    rw [inner_add_left, inner_self_eq_norm_sq_to_K, hx]
    have hyx : inner ℂ y x = inner ℂ x y := by
      rw [← inner_conj_symm y x, Complex.conj_eq_iff_im.mpr him]
    rw [hyx, Complex.ext_iff]
    simp [him]
  rw [h_in, h_sq, smul_smul]
  have h1 : ((2 / (2 * (1 + (inner ℂ x y).re)) : ℝ) : ℂ) * ((1 + (inner ℂ x y).re : ℝ) : ℂ) = 1 := by
    have hden_r : (1 + (inner ℂ x y).re : ℝ) ≠ 0 := by linarith
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hden_r]
  rw [h1, one_smul]
  abel

end Householder

-- The grid reindexing used in the one-query phase preparation.
noncomputable def section5_snoc_equiv (N : ℕ) :
    Qubits (N+1) ≃ Qubits N × Bool where
  toFun z := (Fin.init z,z (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := by
    apply Prod.ext <;> simp

noncomputable def section5_grid_amplitude {n q : ℕ} (x : Qubits (n*q)) : ℂ :=
  (Real.sqrt (gridWeight x / ∑ z : Qubits (n*q), gridWeight z):ℂ)

private theorem qex_unit {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖qexKet (q := q) w‖ = 1 := by
  classical
  have hp (x : Qubits (n*q)) : 0 < gridWeight x := Real.exp_pos _
  have hZ : 0 < ∑ x : Qubits (n*q), gridWeight x :=
    Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty
  have hket (x : Qubits (n*q)) (t : Bool) :
      qexKet (q := q) w (Fin.snoc x t) =
        if t = decide (ltf w 0 (gridPoint x) = -1) then section5_grid_amplitude x else 0 := by
    simp [qexKet, section5_grid_amplitude]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  let g (z : Qubits (n*q+1)) := ‖qexKet (q := q) w z‖ ^ 2
  change (∑ z, g z) = 1
  rw [← Equiv.sum_comp (section5_snoc_equiv (n*q)).symm g, Fintype.sum_prod_type]
  have hterm (x : Qubits (n*q)) :
      (∑ t : Bool, g ((section5_snoc_equiv (n*q)).symm (x,t))) =
        gridWeight x / ∑ z : Qubits (n*q), gridWeight z := by
    simp only [Fintype.sum_bool]
    change g (Fin.snoc x true) + g (Fin.snoc x false) = _
    dsimp only [g]
    rw [hket, hket]
    cases h : decide (ltf w 0 (gridPoint x) = -1) <;>
      simp [h, section5_grid_amplitude, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hp x).le hZ.le)]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_self hZ.ne']

private theorem qex_exists {n q : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∃ U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ, IsQEX (q := q) w U := by
  let e := zeroKet (n*q+1)
  let ψ := qexKet (q := q) w
  have he : ‖e‖ = 1 := by simp [e, zeroKet, ket]
  have hentry : inner ℂ e ψ = ψ (fun _ => false) := by
    simp [e, zeroKet, ket, EuclideanSpace.inner_single_left]
  have hpos : (inner ℂ e ψ).im = 0 ∧ 0 ≤ (inner ℂ e ψ).re := by
    rw [hentry]
    simp only [ψ, qexKet, PiLp.toLp_apply]
    split_ifs <;> simp [Real.sqrt_nonneg]
  obtain ⟨hv, hRefl⟩ :=
    householderEquiv_apply_of_real_inner he (qex_unit (q := q) w) hpos.1 hpos.2
  let A := Matrix.toEuclideanCLM (n := Qubits (n*q+1)) (𝕜 := ℂ)
  let V := householderEquiv hv
  let U := A.symm (V : EuclideanSpace ℂ (Qubits (n*q+1)) →L[ℂ] EuclideanSpace ℂ (Qubits (n*q+1)))
  have hA : A U = (V : EuclideanSpace ℂ (Qubits (n*q+1)) →L[ℂ] EuclideanSpace ℂ (Qubits (n*q+1))) :=
    A.apply_symm_apply _
  have hV : (V : EuclideanSpace ℂ (Qubits (n*q+1)) →L[ℂ] EuclideanSpace ℂ (Qubits (n*q+1))) ∈ unitary _ :=
    (Unitary.linearIsometryEquiv.symm V).property
  refine ⟨U, Unitary.map_mem A.symm hV, ?_⟩
  have hact : act U e = ψ := by
    change A U e = ψ
    rw [hA]
    exact hRefl
  exact congrArg WithLp.ofLp hact

private theorem sq_mod_four (a : ℤ) :
    a ^ 2 % 4 = if a % 2 = 0 then 0 else 1 := by
  have hre : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by
    simpa only [pow_two] using (Int.mul_emod a a 4)
  have hpar : a % 4 % 2 = a % 2 := by omega
  have hlo : 0 ≤ a % 4 := Int.emod_nonneg _ (by decide)
  have hhi : a % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  rw [hre, ← hpar]
  interval_cases a % 4 <;> norm_num

private theorem int_unit_axis (k : ℕ) (a b : ℤ) (hs : a^2 + b^2 = (4:ℤ)^k) :
    a = 0 ∨ b = 0 := by
  induction k generalizing a b with
  | zero =>
    by_contra! h
    have ha : 0 < a^2 := sq_pos_of_ne_zero h.1
    have hb : 0 < b^2 := sq_pos_of_ne_zero h.2
    norm_num at hs
    omega
  | succ k ih =>
    have hr : (a^2 + b^2) % 4 = 0 := by
      rw [hs, pow_succ]
      omega
    rw [Int.add_emod, sq_mod_four, sq_mod_four] at hr
    have ha : a % 2 = 0 := by
      by_contra h
      by_cases hb : b % 2 = 0 <;> simp [h, hb] at hr
    have hb : b % 2 = 0 := by
      by_contra h
      simp [ha, h] at hr
    have hea : a = 2 * (a / 2) := by omega
    have heb : b = 2 * (b / 2) := by omega
    have ht : (a / 2)^2 + (b / 2)^2 = (4:ℤ)^k := by
      calc
        _ = (a^2 + b^2) / 4 := by
          conv_rhs => rw [hea, heb]
          rw [show (2 * (a / 2))^2 + (2 * (b / 2))^2 =
            ((a / 2)^2 + (b / 2)^2) * 4 by ring]
          omega
        _ = _ := by rw [hs, pow_succ]; omega
    rcases ih (a/2) (b/2) ht with h | h <;> omega

private theorem read_dyadic {ℓ m : ℕ} (wire : Fin ℓ ↪ Fin m) (f : ℕ) (z : Qubits m) :
    ∃ a : ℤ, readFp wire f z = (a : ℝ) / (2 : ℝ) ^ (f+1) := by
  refine ⟨2 * (bitsToNat (z ∘ wire) : ℤ) - (2 : ℤ)^ℓ, ?_⟩
  unfold readFp fpVal
  push_cast
  rw [pow_succ]
  have hn : (2 : ℝ)^f ≠ 0 := by positivity
  field_simp [hn] <;> ring

private noncomputable def targetDir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ => 1 / Real.sqrt 2)

private theorem target_unit : ‖targetDir‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [targetDir, PiLp.toLp_apply, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2)]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem no_success {m ℓ f : ℕ} (out : Fin 2 → (Fin ℓ ↪ Fin m))
    (z : Qubits m) :
    ¬ (let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => readFp (out i) f z
       ‖v‖ = 1 ∧ ‖v - targetDir‖ ≤ 1/4) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => readFp (out i) f z
  change ¬ (‖v‖ = 1 ∧ ‖v - targetDir‖ ≤ 1/4)
  rintro ⟨hn, hc⟩
  obtain ⟨a, ha⟩ := read_dyadic (out 0) f z
  obtain ⟨b, hb⟩ := read_dyadic (out 1) f z
  change v 0 = _ at ha
  change v 1 = _ at hb
  have hs : (v 0)^2 + (v 1)^2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq v
    rw [hn, one_pow, Fin.sum_univ_two] at hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh.symm
  rw [ha, hb, div_pow, div_pow, ← add_div] at hs
  have hreal : (a : ℝ)^2 + (b : ℝ)^2 = (4 : ℝ)^(f+1) := calc
    _ = ((2 : ℝ)^(f+1))^2 := by
      simpa only [one_mul] using (div_eq_iff (by positivity)).mp hs
    _ = ((2 : ℝ)^2)^(f+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by norm_num
  have hInt : a^2 + b^2 = (4 : ℤ)^(f+1) := by exact_mod_cast hreal
  have hcoord (i : Fin 2) : 0 < v i := by
    have hd := (PiLp.norm_apply_le (v - targetDir) i).trans hc
    change ‖v i - 1 / Real.sqrt 2‖ ≤ (1 : ℝ)/4 at hd
    rw [Real.norm_eq_abs] at hd
    have hroot : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hquarter : (1 : ℝ)/4 < 1 / Real.sqrt 2 :=
      (lt_div_iff₀ (by positivity)).2 (by linarith)
    linarith [(abs_le.mp hd).1]
  rcases int_unit_axis (f+1) a b hInt with h | h
  · have hh := hcoord 0
    simp [ha, h] at hh
  · have hh := hcoord 1
    simp [hb, h] at hh

end FixedPointCounterexample

open FixedPointCounterexample

theorem solution :
  ¬ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (q m ℓo fo : ℕ)
        (c : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) m)
        (out : Fin n → (Fin ℓo ↪ Fin m)),
        (c.queryCount 0 : ℝ) ≤ C * Real.rpow n (1 / 4) / Real.sqrt ε ∧
        ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
          ∀ U : Matrix (Fin (n * q + 1) → Bool) (Fin (n * q + 1) → Bool) ℂ, IsQEX w U →
            probEvent (act (c.unitary fun _ => U) (zeroKet m))
              (fun z => let wt := WithLp.toLp 2 fun i => readFp (out i) fo z
                ‖wt‖ = 1 ∧ ‖wt - w‖ ≤ ε) ≥ 2 / 3) := by
  classical
  rintro ⟨C, _, hc⟩
  obtain ⟨q,m,ℓ,f,c,out,_,hgood⟩ := hc 2 (by decide) (1/4) (by norm_num) (by norm_num)
  obtain ⟨U,hU⟩ := qex_exists (q := q) targetDir
  have h := hgood targetDir target_unit U hU
  have hz : (Finset.univ.filter (fun z : Qubits m =>
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => readFp (out i) f z
      ‖v‖ = 1 ∧ ‖v - targetDir‖ ≤ 1/4)) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact no_success out z
  unfold probEvent at h
  rw [hz, Finset.sum_empty] at h
  norm_num at h
