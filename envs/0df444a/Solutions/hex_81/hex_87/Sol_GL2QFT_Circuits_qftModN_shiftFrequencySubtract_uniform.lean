-- Prove2me | solution 1 for GL2QFT.Circuits.qftModN_shiftFrequencySubtract_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T06:20:19.235597+00:00
-- url     : https://prove2.me/submissions/7f36694e-74b8-48c3-9f1e-b5d16bdcaa03
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6f.hex_27.Def_GL2QFT_Circuits_CyclicFrequency
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Theorems.hex_3f.hex_c6.Thm_GL2QFT_Circuits_cyclicFrequency_rounding_mass
import Theorems.hex_0e.hex_dc.Thm_GL2QFT_Circuits_cyclicFrequency_clock_poly
/-! The normalized Fourier orthogonality argument uses the accepted cyclic-QFT
sketch  on Prove2Me (Apache-2.0). -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
namespace FrequencyMath
variable {n : ℕ} [NeZero n]
lemma chi (x y : ZMod n) :
    qftModMat n y x = FieldData.isqrt n * ZMod.stdAddChar (x*y) := by
  have h := ZMod.toCircle_natCast (N := n) (x.val*y.val)
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h
  simpa only [qftModMat, Matrix.of_apply, Nat.cast_mul, ZMod.stdAddChar_apply, h]

lemma chi_star (t : ZMod n) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change star ((ZMod.toCircle t : Circle) : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma scale (n : ℕ) [NeZero n] :
    (FieldData.isqrt n * FieldData.isqrt n) * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := Real.sq_sqrt hn.le
  have hsp := Real.sqrt_pos.2 hn
  simp only [FieldData.isqrt]
  norm_cast
  field_simp
  nlinarith

lemma scale_star (n : ℕ) : star (FieldData.isqrt n) = FieldData.isqrt n := by
  simp [FieldData.isqrt, RCLike.star_def]

lemma orthogonal (a x : ZMod n) :
    ∑ z, star (qftModMat n z a) * qftModMat n z x = if a = x then 1 else 0 := by
  have hs (t : ZMod n) : ∑ z, ZMod.stdAddChar (t*z) = if t=0 then (n:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
  have term (z : ZMod n) : star (qftModMat n z a) * qftModMat n z x =
      (FieldData.isqrt n * FieldData.isqrt n) * ZMod.stdAddChar ((x-a)*z) := by
    rw [chi, chi, star_mul, chi_star, scale_star, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, hs]
  by_cases h : a=x
  · subst x; simpa using scale n
  · simp [sub_ne_zero.mpr (Ne.symm h), h]


lemma norm_phase (t : ℝ) : ‖phase t‖=1 := by simp [phase,Complex.norm_exp]
lemma phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by
  unfold phase;rw [←Complex.exp_add];congr 1;push_cast;ring
lemma phase_int (k : ℤ) : phase (k:ℝ)=1 := by
  unfold phase;convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;> push_cast <;> ring
lemma phase_pow (t : ℝ) (k : ℕ) : (phase t)^k=phase ((k:ℝ)*t) := by
  unfold phase;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
lemma phase_star (t : ℝ) : star (phase t)=phase (-t) := by simp [phase,RCLike.star_def,←Complex.exp_conj,map_ofNat]
lemma fourier_eq (x y : ZMod n) : qftModMat n y x=FieldData.isqrt n*phase ((x.val:ℝ)*y.val/n) := by
  unfold qftModMat phase;simp only [Matrix.of_apply];congr 2;push_cast;ring
lemma symm_fourier (x y : ZMod n) : qftModMat n x y=qftModMat n y x := by simp only [chi,mul_comm x y]
lemma sq_scale (n : ℕ) [NeZero n] : FieldData.isqrt n*FieldData.isqrt n=(n:ℂ)⁻¹ := by
  apply (eq_inv_of_mul_eq_one_left (scale n))
lemma Fourier_le_one (x y : ZMod n) : ‖qftModMat n x y‖≤1 := by
  rw [fourier_eq,norm_mul,norm_phase,mul_one];simp only [FieldData.isqrt,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply inv_le_one_of_one_le₀;apply Real.one_le_sqrt.mpr;exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))

lemma zmod_range {M : ℕ} [NeZero M] {α : Type} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j : ZMod M,f j.val=∑ j ∈ Finset.range M,f j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M);subst M
  exact Fin.sum_univ_eq_sum_range _ _
lemma prob_re (z : ℂ) : (star z*z).re=‖z‖^2 := by
  rw [RCLike.star_def,mul_comm,Complex.mul_conj];exact Complex.normSq_eq_norm_sq z

def seed (M : ℕ) (v : ℝ) (j : ZMod M) := FieldData.isqrt M*phase ((j.val:ℝ)*v)
lemma clock_transform (N M : ℕ) [NeZero M] (x : ZMod N) (y : ZMod M) :
    amplitude N M x y = ∑ j : ZMod M,star (qftModMat M j y)*seed M ((x.val:ℝ)/N) j := by
  unfold amplitude;rw [Finset.mul_sum,←zmod_range (fun j => (M:ℂ)⁻¹ * (phase ((x.val:ℝ)/N-(y.val:ℝ)/M))^j)]
  apply Finset.sum_congr rfl;intro j _
  rw [phase_pow,fourier_eq,star_mul,scale_star,phase_star,seed,←sq_scale]
  rw [show (j.val:ℝ)*((x.val:ℝ)/N-(y.val:ℝ)/M) = -((y.val:ℝ)*j.val/M)+((j.val:ℝ)*((x.val:ℝ)/N)) by ring,phase_add];ring
lemma parseval (M : ℕ) [NeZero M] (v : ZMod M → ℂ) :
    ∑ y : ZMod M,star (∑ j : ZMod M,star (qftModMat M j y)*v j)*(∑ j : ZMod M,star (qftModMat M j y)*v j)=
    ∑ j : ZMod M,star (v j)*v j := by
  simp only [star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm]
  calc _ = ∑ k : ZMod M,(star (v k)*v j)*(∑ y : ZMod M,star (qftModMat M y j)*qftModMat M y k) := by
             apply Finset.sum_congr rfl;intro k _;rw [Finset.mul_sum]
             apply Finset.sum_congr rfl;intro y _;rw [symm_fourier j y,symm_fourier k y];ring
       _ = _ := by simp_rw [orthogonal];simp
lemma normalization (N M : ℕ) [NeZero M] (x : ZMod N) : (∑ y : ZMod M,‖amplitude N M x y‖^2)=1 := by
  let v := seed M ((x.val:ℝ)/N)
  have h : (∑ y : ZMod M,star (amplitude N M x y)*amplitude N M x y)=1 := by
    simp_rw [clock_transform];rw [parseval]
    have he (j : ZMod M) : star (v j)*v j=(M:ℂ)⁻¹ := by
      unfold v seed;rw [star_mul,scale_star,phase_star,←sq_scale];let t := (j.val:ℝ)*((x.val:ℝ)/N)
      change (phase (-t)*_)*(_*phase t)=_
      calc _ = (FieldData.isqrt M*FieldData.isqrt M)*(phase (-t)*phase t) := by ring
           _ = _ := by rw [←phase_add,neg_add_cancel];simp [phase]
    change (∑ j : ZMod M,star (v j)*v j)=1
    simp_rw [he];simp [ZMod.card,NeZero.ne M]
  have hh := congrArg Complex.re h
  simpa only [Complex.re_sum,prob_re,Complex.one_re] using hh
end FrequencyMath
end

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators
namespace SeedControlledH
lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    symm
    refine Finset.sum_nbij' (fun (u : Qubits n) (i : Fin k) => u (w i)) mkU ?_ ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; funext i; exact hmkU_w v i
    · intro _ _; rfl
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M.conjTranspose w = (embedOp M w).conjTranspose := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 fun a ha => (h1 a ha).symm
  · exfalso; exact h1 fun a ha => (h3 a ha).symm
  · simp

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change embedOp M w * (embedOp M w).conjTranspose = 1
  rw [← embedOp_conjTranspose, ← embedOp_mul]
  change M * M.conjTranspose = 1 at hM
  rw [hM, embedOp_one]

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def q2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

lemma embedOp1_apply {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (z y : Qubits n) :
    embedOp (M.submatrix q1Equiv q1Equiv) (wire1 i) z y =
      if ∀ a : Fin n, a ∉ Set.range (wire1 i) → z a = y a then M (z i) (y i) else 0 := rfl

lemma embedOp2_apply {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (z y : Qubits n) :
    embedOp (M.submatrix q2Equiv q2Equiv) (wire2 i j hij) z y =
      if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → z a = y a then
        M (z i, z j) (y i, y j) else 0 := rfl

lemma submatrix_equiv_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma submatrix_equiv_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext x y
  simp [Matrix.one_apply, e.apply_eq_iff_eq]

lemma submatrix_equiv_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := rfl

lemma hadamard_conjTranspose : hadamard.conjTranspose = hadamard := by
  ext a b; cases a <;> cases b <;> simp [hadamard]

lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

lemma phaseS_cube : phaseS * phaseS * phaseS = phaseS.conjTranspose := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma phaseS_unitary : phaseS * phaseS.conjTranspose = 1 := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma gateT_seven :
    gateT * gateT * gateT * gateT * gateT * gateT * gateT = gateT.conjTranspose := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h1 : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 =
      -(Complex.I * ↑Real.pi / 4) + (1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp only [mul_one]
  congr 1; ring

lemma gateT_unitary : gateT * gateT.conjTranspose = 1 := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp [map_div₀, map_mul, map_ofNat]; ring

lemma cnot_conjTranspose : cnot.conjTranspose = cnot := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [cnot]

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

lemma submatrix1_unitary {M : Matrix Bool Bool ℂ} (hM : M * M.conjTranspose = 1) :
    (Gate.ofMatrix1 M).mat * (Gate.ofMatrix1 M).mat.conjTranspose = 1 := by
  change M.submatrix q1Equiv q1Equiv * (M.submatrix q1Equiv q1Equiv).conjTranspose = 1
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hM, submatrix_equiv_one]

lemma submatrix2_unitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ} (hM : M * M.conjTranspose = 1) :
    (Gate.ofMatrix2 M).mat * (Gate.ofMatrix2 M).mat.conjTranspose = 1 := by
  change M.submatrix q2Equiv q2Equiv * (M.submatrix q2Equiv q2Equiv).conjTranspose = 1
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hM, submatrix_equiv_one]

lemma instr_mem_unitaryGroup {n : ℕ} (g : Instr n) :
    embedOp (instrApp g).gate.mat (instrApp g).wires ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  apply embedOp_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff]
  change (instrApp g).gate.mat * (instrApp g).gate.mat.conjTranspose = 1
  cases g with
  | h i => exact submatrix1_unitary (by rw [hadamard_conjTranspose, hadamard_mul_self])
  | s i => exact submatrix1_unitary phaseS_unitary
  | t i => exact submatrix1_unitary gateT_unitary
  | x i => exact submatrix1_unitary (by rw [pauliX_conjTranspose, pauliX_mul_self])
  | cnot i j hij => exact submatrix2_unitary (by rw [cnot_conjTranspose, cnot_mul_self])

lemma circUnitary_mem_unitaryGroup {n : ℕ} (c : List (Instr n)) :
    circUnitary c ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil =>
    simp only [circUnitary, Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil]
    exact one_mem _
  | cons g c ih =>
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact mul_mem ih (instr_mem_unitaryGroup g)
end SeedControlledH
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace SortToolbox.Linear

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)
end SortToolbox.Linear
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open FrequencyMath SortToolbox.Linear
namespace FrequencyCompose
variable {n : ℕ} [NeZero n]
def pair (w m : ℕ) (p : ZMod n × ZMod n) := padTo m (appendCode (zmodCode w n) (zmodCode w n) p)
def erase (n : ℕ) := Matrix.of fun (p' p : ZMod n × ZMod n) =>
  qftModMat n p'.1 (p.1-p'.2)*star (qftModMat n p.2 (p.1-p'.2))
lemma code_injective {w : ℕ} (hn : n≤2^w) : Function.Injective (zmodCode w n) := by
  intro x y h;apply ZMod.val_injective;apply Nat.eq_of_testBit_eq;intro k
  by_cases hk : k< w
  · exact congrFun h ⟨k,hk⟩
  · have hb : 2^w≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hn.trans hb)),Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hn.trans hb))]
lemma pair_inj (w m : ℕ) (hn : n≤2^w) (hw : 2*w≤ m) : Function.Injective (pair (n:=n) w m) := by
  intro p q h
  have he : appendCode (zmodCode w n) (zmodCode w n) p=appendCode (zmodCode w n) (zmodCode w n) q := by
    funext i;have hi := congrFun h ⟨i.val,lt_of_lt_of_le i.isLt (by omega)⟩
    simpa [pair,padTo,i.isLt] using hi
  apply Prod.ext <;> apply code_injective hn <;> funext i
  · simpa [appendCode] using congrFun he (Fin.castAdd w i)
  · simpa only [appendCode,Fin.append_right] using congrFun he (Fin.natAdd w i)

lemma ket_inner {m : ℕ} (u v : Qubits m) : inner ℂ (ket u) (ket v)=if u=v then 1 else 0 := by
  simp [ket,EuclideanSpace.inner_single_left,Pi.single_apply,eq_comm]
lemma expansion_norm {m : ℕ} (q : ZMod n → Qubits m) (hq : Function.Injective q) (x : ZMod n) :
    ‖∑ z : ZMod n,qftModMat n z x • ket (q z)‖=1 := by
  let s := ∑ z : ZMod n,qftModMat n z x • ket (q z)
  have H : inner ℂ s s=1 := by
    simp only [s,sum_inner,inner_sum,inner_smul_left,inner_smul_right,ket_inner,hq.eq_iff]
    calc _ = ∑ z : ZMod n,star (qftModMat n z x)*qftModMat n z x := by
               apply Finset.sum_congr rfl;intro z _;simp [mul_ite,mul_comm]
         _ = _ := by simpa only [eq_self_iff_true,if_true] using (orthogonal x x)
  have hsq := inner_self_eq_norm_sq (𝕜:=ℂ) s
  rw [H] at hsq
  change ‖s‖=1;have := norm_nonneg s;change (1:ℝ)=‖s‖^2 at hsq;nlinarith
lemma state_norm (sw : Bool) (w m : ℕ) (hn : n≤2^w) (hw : 2*w≤ m) (a x : ZMod n) :
    ‖state sw w m n a x‖=1 := by
  apply expansion_norm (fun z => pair w m (if sw then (z,a-x) else (a,z))) _ x
  intro i j hh;have h := pair_inj w m hn hw hh
  cases sw
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

lemma reconstruct (w m : ℕ) (a z : ZMod n) :
    (∑ x : ZMod n,star (qftModMat n z x) • state false w m n a x)=ket (pair w m (a,z)) := by
  simp only [state,Bool.false_eq_true,if_false,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  change (∑ y : ZMod n,∑ x : ZMod n,(star (qftModMat n z x)*qftModMat n y x) • ket (pair w m (a,y)))=_
  simp_rw [←Finset.sum_smul]
  have H (y : ZMod n) : (∑ x : ZMod n,star (qftModMat n z x)*qftModMat n y x)=if z=y then 1 else 0 := by
    simpa only [symm_fourier z _,symm_fourier y _] using (orthogonal z y)
  simp_rw [H];simp [ite_smul]
lemma assemble (w m : ℕ) (a z : ZMod n) :
    (∑ x : ZMod n,star (qftModMat n z x) • state true w m n a x)=
      ∑ v : ZMod n × ZMod n,erase n v (a,z) • ket (pair w m v) := by
  simp only [state,if_true,Finset.smul_sum,smul_smul,Fintype.sum_prod_type]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro y _
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ ?_
  intro x; simp only [Equiv.subLeft_apply,erase,Matrix.of_apply,sub_sub_cancel]
  rw [mul_comm];rfl

lemma column_error (w m : ℕ) (c : List (Instr m)) (e : ℝ) (he : 0≤ e)
    (h : ∀ a x : ZMod n,‖act (circUnitary c) (state false w m n a x)-state true w m n a x‖≤ e)
    (p : ZMod n × ZMod n) :
    ‖act (circUnitary c) (ket (pair w m p))-(∑ v : ZMod n × ZMod n,erase n v p • ket (pair w m v))‖≤ n*e := by
  rcases p with ⟨a,z⟩
  rw [←reconstruct w m a z,←assemble w m a z,act_sum,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _≤∑ _ : ZMod n,e := by
         apply Finset.sum_le_sum;intro x _;rw [act_smul,←smul_sub,norm_smul,norm_star]
         exact (mul_le_mul (Fourier_le_one _ _) (h a x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
       _=_ := by simp [ZMod.card]
lemma implement_columns {X : Type} [Fintype X] {m : ℕ} (q : X → Qubits m) (U : Matrix (Qubits m) (Qubits m) ℂ)
    (F : Matrix X X ℂ) (e : ℝ) (h : ∀ x,‖act U (ket (q x))-(∑ y,F y x • ket (q y))‖≤ e) :
    Implements U q q F (Fintype.card X*e) := by
  intro ψ
  have expand (v : EuclideanSpace ℂ X) : embedVec q v=∑ x,v x • ket (q x) := by
    apply WithLp.ofLp_injective;funext i;rw [ofLp_sum,Finset.sum_apply];simp [embedVec,ket_apply,eq_comm]
  rw [expand,expand,act_sum]
  have H : (∑ x : X,(WithLp.toLp 2 (F.mulVec (WithLp.ofLp ψ))) x • ket (q x))=
      ∑ x : X,ψ x • (∑ y : X,F y x • ket (q y)) := by
    simp only [Matrix.mulVec,dotProduct,WithLp.ofLp_toLp,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro y _;rw [mul_comm]
  rw [H,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _≤∑ _ : X,‖ψ‖*e := by
         apply Finset.sum_le_sum;intro x _;rw [act_smul,←smul_sub,norm_smul]
         exact mul_le_mul (PiLp.norm_apply_le ψ x) (h x) (norm_nonneg _) (norm_nonneg _)
       _=_ := by simp;ring
end FrequencyCompose
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open FrequencyMath
namespace FrequencyCompose
def halfDepth (w k : ℕ) := 4*w+k+6
lemma clock_value (w k : ℕ) : (clock w k : ℝ)=((2:ℝ)^(halfDepth w k))^2 := by
  unfold clock CyclicFrequency.depth halfDepth;push_cast;rw [←pow_mul];congr 1;omega
def eigError (w k N : ℕ) : ℝ := 2*N/2^(halfDepth w k)
lemma eig_bound (w k N m : ℕ) [NeZero N] (c : List (Instr m)) (hn : N≤2^w) (hm : 2*w≤ m)
    (a x : ZMod N) (hc : success N (clock w k) x-1/(clock w k:ℝ)≤ overlap w m N c a x) :
    ‖act (circUnitary c) (state false w m N a x)-state true w m N a x‖≤ eigError w k N := by
  have hN : (1:ℝ)≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hmass := cyclicFrequency_rounding_mass N (clock w k) x
  have hcn : ‖act (circUnitary c) (state false w m N a x)‖=1 := by
    rw [act_norm_of_mem_unitaryGroup (SeedControlledH.circUnitary_mem_unitaryGroup c),state_norm false _ _ hn hm]
  have htn := state_norm true w m hn hm a x
  apply (sq_le_sq₀ (norm_nonneg _) (show 0≤ eigError w k N by unfold eigError;positivity)).mp
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),htn,hcn]
  change 1^2-2*overlap w m N c a x+1^2≤_
  let R : ℝ := 2^(halfDepth w k)
  have hr : 0< R := by dsimp [R];positivity
  have h : 1^2-2*overlap w m N c a x+1^2≤2*((N:ℝ)^2+1)/R^2 := by
    rw [clock_value] at hc hmass
    change success N (clock w k) x-1/R^2≤_ at hc
    change 1-(N:ℝ)^2/R^2≤_ at hmass
    have en : 2*((N:ℝ)^2+1)/R^2=2*((N:ℝ)^2/R^2)+2*(1/R^2) := by ring
    rw [en];linarith
  apply h.trans
  change _ ≤ (2*(N:ℝ)/R)^2
  rw [div_pow];apply div_le_div_of_nonneg_right _ (by positivity);nlinarith [sq_nonneg ((N:ℝ)-1)]

lemma error_final (w k N : ℕ) (hn : N≤2^w) :
    (N:ℝ)*N*(N*eigError w k N)≤(1/2:ℝ)^k := by
  have h1 : (N:ℝ)^4≤((2:ℝ)^w)^4 := by gcongr;exact_mod_cast hn
  unfold eigError halfDepth
  have h2 : (2:ℝ)^(4*w+k+6)=((2:ℝ)^w)^4*2^k*64 := by rw [pow_add,pow_add,←pow_mul,Nat.mul_comm w 4];norm_num
  rw [h2,one_div_pow]
  have hR : (0:ℝ)<((2:ℝ)^w)^4*2^k*64 := by positivity
  field_simp
  nlinarith only [h1,show (0:ℝ)≤((2:ℝ)^w)^4 by positivity]

theorem uniform (A : CyclicInterval.Data) :
    UniformlyImplementsOn A.P (fun D => appendCode (zmodCode (A.W D) (A.N D)) (zmodCode (A.W D) (A.N D)))
      (fun D => appendCode (zmodCode (A.W D) (A.N D)) (zmodCode (A.W D) (A.N D))) (fun D => erase (A.N D)) := by
  obtain ⟨m,c,f,C,hf,h⟩ := cyclicFrequency_clock_poly A
  refine ⟨m,c,f,C,hf,fun D hd k => (h D hd k).1,fun D hd k => (h D hd k).2.1,?_⟩
  intro D hd k
  obtain ⟨_,_,hw,hclock⟩ := h D hd k
  refine ⟨by change A.W D+A.W D≤ m D k;omega,by change A.W D+A.W D≤ m D k;omega,?_⟩
  let N := A.N D;let w := A.W D
  have hn := (A.fits D hd).2
  have he : 0≤ eigError w k N := by unfold eigError;positivity
  have hh := column_error w (m D k) (c D k) (eigError w k N) he (fun a x => eig_bound w k N _ _ hn hw a x (hclock a x))
  have H := implement_columns (pair w (m D k)) (circUnitary (c D k)) (erase N) _ hh
  intro ψ;apply (H ψ).trans;apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul] using error_final w k N hn
end FrequencyCompose
end


open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

open GL2QFT.Circuits

theorem solution
    {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c) :
    UniformlyImplementsOn P
      (fun D => appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))
      (fun D => appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))
      (fun D => Matrix.of fun (p' p : ZMod (N D) × ZMod (N D)) =>
        qftModMat (N D) p'.1 (p.1 - p'.2) * star (qftModMat (N D) p.2 (p.1 - p'.2))) := by
  let A : CyclicInterval.Data := ⟨P,N,W,inferInstance,hN,hfN,hfW,hWbnd⟩
  exact FrequencyCompose.uniform A

