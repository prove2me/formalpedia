-- Prove2me | solution 1 for OptLindbladSim.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:22:49.835522+00:00
-- url     : https://prove2.me/submissions/f9f74ece-863b-4f34-9bf5-6bc3e1f34180

import Definitions.hex_7c.hex_d1.Def_OptLindbladSim_RationalStep
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open OptLindbladSim
open LindbladQueryOptimal.Simulation
open QAlgorithms (traceNorm)

namespace W22

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]

theorem traceNorm_eq_wilde (X : Op a) : traceNorm X = WildeQIT.traceNorm X := by
  unfold traceNorm WildeQIT.traceNorm
  rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self X).nonneg, cfcₙ_eq_cfc]

theorem unitary_norm_le (U : Op a) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  nlinarith only [h, (le_of_eq (CStarRing.norm_one (E := Op a))), norm_nonneg U]

theorem trace_pair_bound (X B : Op a) (hB : ‖B‖ ≤ 1) :
    ‖(X * B).trace‖ ≤ traceNorm X := by
  rw [traceNorm_eq_wilde]
  exact HKOT23.LocalTraceNorm.trace_pairing_contraction X B hB

theorem trace_norm_le_of_pairing {X : Op a} {c : ℝ}
    (h : ∀ B : Op a, ‖B‖ ≤ 1 → ‖(X * B).trace‖ ≤ c) : traceNorm X ≤ c := by
  rw [traceNorm_eq_wilde]
  obtain ⟨U, hu, htrace⟩ := (WildeQIT.DiamondDist.property_9_1_6 X).1
  rw [htrace]
  exact h U (unitary_norm_le U (Unitary.star_mul_self_of_mem hu))

theorem trace_norm_nonneg (X : Op a) : 0 ≤ traceNorm X := by
  simpa using trace_pair_bound X 0 (by simp)

theorem trace_norm_add_le (X Y : Op a) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  apply trace_norm_le_of_pairing
  intro B hB
  rw [add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (trace_pair_bound X B hB) (trace_pair_bound Y B hB))

theorem trace_norm_smul_le (c : ℂ) (X : Op a) :
    traceNorm (c • X) ≤ ‖c‖ * traceNorm X := by
  apply trace_norm_le_of_pairing
  intro B hB
  rw [smul_mul_assoc, trace_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (trace_pair_bound X B hB) (norm_nonneg _)

theorem trace_pair_scaled (X B : Op a) : ‖(X * B).trace‖ ≤ traceNorm X * ‖B‖ := by
  by_cases h : B = 0
  · simp [h]
  have hb : 0 < ‖B‖ := norm_pos_iff.mpr h
  have heq : ‖((‖B‖⁻¹ : ℝ) : ℂ)‖ = ‖B‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : ‖(((‖B‖⁻¹ : ℝ) : ℂ) • B)‖ ≤ 1 := by
    rw [norm_smul, heq, inv_mul_cancel₀ hb.ne']
  have hp := trace_pair_bound X _ hn
  rw [mul_smul_comm, trace_smul, norm_smul, heq, ← div_eq_inv_mul, div_le_iff₀ hb] at hp
  exact hp

theorem trace_norm_sandwich (A X B : Op a) :
    traceNorm (A * X * B) ≤ ‖A‖ * ‖B‖ * traceNorm X := by
  apply trace_norm_le_of_pairing
  intro T hT
  rw [mul_assoc (A * X), trace_mul_cycle, trace_mul_comm (B * T * A) X]
  calc
    _ ≤ traceNorm X * ‖B * T * A‖ := trace_pair_scaled _ _
    _ ≤ traceNorm X * (‖B‖ * ‖T‖ * ‖A‖) := by
      exact mul_le_mul_of_nonneg_left
        ((norm_mul_le (B * T) A).trans (mul_le_mul_of_nonneg_right (norm_mul_le B T) (norm_nonneg A)))
        (trace_norm_nonneg X)
    _ ≤ traceNorm X * (‖B‖ * 1 * ‖A‖) := by gcongr; exact trace_norm_nonneg X
    _ = _ := by ring

def amplify {r : Type} [Fintype r] [DecidableEq r] : Op a →⋆ₐ[ℂ] Op (r × a) where
  toFun A := (1 : Op r) ⊗ₖ A
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [conjTranspose_kronecker, star_eq_conjTranspose]

theorem amplify_norm {r : Type} [Fintype r] [DecidableEq r] [Nonempty r] (A : Op a) :
    ‖amplify (r := r) A‖ = ‖A‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro B C h
  let i : r := Classical.choice inferInstance
  ext j k
  simpa [amplify, Matrix.one_apply] using congrFun (congrFun h (i,j)) (i,k)

def pairColumn (A B : Op a) : Matrix (Fin 2 × a) a ℂ :=
  fun i j => (if i.1 = 0 then A else B) i.2 j

theorem pairColumn_gram (A B : Op a) :
    (pairColumn A B)ᴴ * pairColumn A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairColumn]

theorem pairColumn_compress (A B T : Op a) :
    (pairColumn A B)ᴴ * amplify (r := Fin 2) T * pairColumn A B = Aᴴ * T * A + Bᴴ * T * B := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairColumn, amplify, Matrix.one_apply]

theorem kraus_contraction (A B : Op a) (hK : Aᴴ * A + Bᴴ * B = 1) (X : Op a) :
    traceNorm (A * X * Aᴴ + B * X * Bᴴ) ≤ traceNorm X := by
  apply trace_norm_le_of_pairing
  intro T hT
  let K := pairColumn A B
  have hKn : ‖K‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self K
    rw [show Kᴴ * K = 1 from (pairColumn_gram A B).trans hK] at h
    nlinarith only [h, (le_of_eq (CStarRing.norm_one (E := Op a))), norm_nonneg K]
  have hC : ‖Kᴴ * amplify (r := Fin 2) T * K‖ ≤ 1 := calc
    _ ≤ ‖Kᴴ‖ * ‖amplify (r := Fin 2) T‖ * ‖K‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose, amplify_norm]; simpa using
        (show ‖K‖ * ‖T‖ * ‖K‖ ≤ 1 * 1 * 1 by gcongr)
  have hcycle (M : Op a) : ((M * X * Mᴴ) * T).trace = (X * (Mᴴ * T * M)).trace := by
    rw [mul_assoc (M * X), Matrix.trace_mul_cycle]
    simp [mul_assoc, Matrix.trace_mul_comm X]
  rw [add_mul, trace_add, hcycle, hcycle, ← trace_add, ← mul_add, ← pairColumn_compress]
  exact trace_pair_bound X _ hC

abbrev Super (a : Type) := Op (a × a)

def act (S : Super a) : Op a →ₗ[ℂ] Op a where
  toFun X i j := (S *ᵥ fun k => X k.1 k.2) (i,j)
  map_add' X Y := by
    ext i j
    exact congrFun (Matrix.mulVec_add S (fun k => X k.1 k.2) (fun k => Y k.1 k.2)) (i,j)
  map_smul' c X := by
    ext i j
    exact congrFun (Matrix.mulVec_smul S c (fun k => X k.1 k.2)) (i,j)

@[local simp] theorem act_one (X : Op a) : act 1 X = X := by
  ext i j
  exact congrFun (Matrix.one_mulVec (fun k : a × a => X k.1 k.2)) (i,j)

theorem act_mul (S T : Super a) (X : Op a) : act (S * T) X = act S (act T X) := by
  ext i j
  exact (congrFun (Matrix.mulVec_mulVec (fun k : a × a => X k.1 k.2) S T) (i,j)).symm

def actOn (X : Op a) : Super a →ₗ[ℂ] Op a where
  toFun S := act S X
  map_add' S T := by
    ext i j
    exact congrFun (Matrix.add_mulVec S T (fun k : a × a => X k.1 k.2)) (i,j)
  map_smul' c S := by
    ext i j
    exact congrFun (Matrix.smul_mulVec c S (fun k : a × a => X k.1 k.2)) (i,j)

def sandwich (A B : Op a) : Super a := A ⊗ₖ Bᵀ

theorem act_sandwich (A B X : Op a) : act (sandwich A B) X = A * X * B := by
  ext i j
  have h := congrFun (Matrix.kronecker_mulVec_vec Bᵀ Xᵀ A) (i,j)
  rw [show Bᵀ * Xᵀ * Aᵀ = (A * X * B)ᵀ by simp only [transpose_mul, mul_assoc]] at h
  exact h

theorem trace_norm_neg_le (X : Op a) : traceNorm (-X) ≤ traceNorm X := by
  simpa using trace_norm_smul_le (-1 : ℂ) X

theorem trace_norm_finset {ι : Type} (s : Finset ι) (f : ι → Op a) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (trace_norm_add_le _ _).trans (add_le_add_right ih _)

theorem trace_norm_hasSum {f : ℕ → Op a} {X : Op a} (h : HasSum f X)
    {C : ℝ} (hC : ∀ n, (∑ i ∈ Finset.range n, traceNorm (f i)) ≤ C) : traceNorm X ≤ C := by
  apply trace_norm_le_of_pairing
  intro B hB
  let ftrace : Op a → ℂ := fun Z => (Z * B).trace
  have hcont : Continuous ftrace :=
    (Matrix.traceLinearMap (n := a) (R := ℂ) ℂ).continuous_of_finiteDimensional.comp
      (continuous_id.mul continuous_const)
  refine le_of_tendsto ((hcont.tendsto X).comp h.tendsto_sum_nat).norm
    (Filter.Eventually.of_forall fun n => ?_)
  exact (trace_pair_bound _ _ hB).trans ((trace_norm_finset _ _).trans (hC n))

theorem act_pow_bound (S : Super a) (c : ℝ) (hc : 0 ≤ c)
    (hS : ∀ X : Op a, traceNorm (act S X) ≤ c * traceNorm X) (n : ℕ) (X : Op a) :
    traceNorm (act (S ^ n) X) ≤ c^n * traceNorm X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' S, act_mul, pow_succ' c]
    exact (hS _).trans ((mul_le_mul_of_nonneg_left ih hc).trans_eq (mul_assoc _ _ _).symm)


theorem exp_div_pow (D : Super a) (s : ℝ) (m : ℕ) (hm : 0 < m) :
    NormedSpace.exp (((s / m : ℝ) : ℂ) • D) ^ m = NormedSpace.exp ((s : ℂ) • D) := by
  let _ : NormedAlgebra ℚ (Super a) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [show (m : ℝ) * (s / m) = s by field_simp]

theorem act_pow_eq_iterate (S : Super a) (m : ℕ) (X : Op a) :
    act (S^m) X = (act S)^[m] X := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', act_mul, Function.iterate_succ_apply', ih]


theorem iterate_contract_bound (P E : Op a →ₗ[ℂ] Op a) (c : ℝ) (hc : 0 ≤ c)
    (hP : ∀ X, traceNorm (P X) ≤ traceNorm X) (hE : ∀ X, traceNorm (E X) ≤ traceNorm X)
    (hDiff : ∀ X, traceNorm (P X - E X) ≤ c * traceNorm X) (m : ℕ) (X : Op a) :
    traceNorm (P^[m] X - E^[m] X) ≤ m * c * traceNorm X := by
  have hEm (k : ℕ) : traceNorm (E^[k] X) ≤ traceNorm X := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hE _).trans ih
  induction m with
  | zero => simp [traceNorm]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [show P (P^[m] X) - E (E^[m] X) =
        P (P^[m] X - E^[m] X) + (P (E^[m] X) - E (E^[m] X)) by rw [map_sub]; abel]
    calc
      _ ≤ traceNorm (P (P^[m] X - E^[m] X)) + traceNorm (P (E^[m] X) - E (E^[m] X)) :=
        trace_norm_add_le _ _
      _ ≤ m * c * traceNorm X + c * traceNorm X :=
        add_le_add ((hP _).trans ih) ((hDiff _).trans (mul_le_mul_of_nonneg_left (hEm m) hc))
      _ = _ := by push_cast; ring

open RandomDimReduction.Channel (stabilize)

def superLift : Super a →ₐ[ℂ] Super (b × a) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodProdProdComm b b a a)).toAlgHom.comp
    (amplify (r := b × b)).toAlgHom

theorem superLift_apply (S : Super a) (i j : (b × a) × (b × a)) :
    superLift S i j = (1 : Op (b × b)) (i.1.1,i.2.1) (j.1.1,j.2.1) *
      S (i.1.2,i.2.2) (j.1.2,j.2.2) := rfl

theorem superLift_act (S : Super a) (X : Op (b × a)) :
    act (superLift S) X = stabilize (act S) X := by
  ext i j
  change (∑ k : (b × a) × (b × a), superLift S (i,j) k * X k.1 k.2) =
    ∑ k : a × a, S (i.2,j.2) k * X (i.1,k.1) (j.1,k.2)
  rw [← (Equiv.prodProdProdComm b b a a).sum_comp, Fintype.sum_prod_type]
  simp [superLift_apply, Matrix.one_apply, ite_mul]

theorem superLift_sandwich (A B : Op a) :
    superLift (b := b) (sandwich A B) = sandwich (amplify A) (amplify B) := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨p,q⟩,⟨r,s⟩⟩
  rw [superLift_apply]
  change (1 : Op (b × b)) (i,k) (p,r) * (A j q * B s l) =
    ((1 : Op b) i p * A j q) * ((1 : Op b) r k * B s l)
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : i = p <;> by_cases h₂ : k = r <;>
    simp [h₁, h₂, eq_comm, mul_assoc]

theorem amplify_adj (A : Op a) : amplify (r := b) Aᴴ = (amplify A)ᴴ := by
  exact map_star (amplify (r := b)) A

theorem amplify_inv (A : Op a) : amplify (r := b) A⁻¹ = (amplify A)⁻¹ := by
  change (1 : Op b) ⊗ₖ A⁻¹ = ((1 : Op b) ⊗ₖ A)⁻¹
  rw [Matrix.inv_kronecker]
  simp

theorem stabilize_iterate (f : Op a → Op a) (m : ℕ) (X : Op (b × a)) :
    stabilize (f^[m]) X = (stabilize (b := a) f)^[m] X := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    ext i j
    rw [Function.iterate_succ' f m, Function.iterate_succ_apply']
    change f (fun k l => f^[m] (fun p q => X (i.1,p) (j.1,q)) k l) i.2 j.2 = _
    rw [show (fun k l => f^[m] (fun p q => X (i.1,p) (j.1,q)) k l) =
        (fun k l => ((stabilize (b := a) f)^[m] X) (i.1,k) (j.1,l)) by
      funext k l
      exact congrFun (congrFun (ih X) (i.1,k)) (j.1,l)]
    rfl

end W22

namespace R82Aux

open Matrix

section Lind

variable {a : Type} [Fintype a] [DecidableEq a]

/-- `X ↦ AX` on the matrix-unit basis. -/
def GLf (A : Op a) : Op (a × a) := Matrix.of fun x y => A x.1 y.1 * (if x.2 = y.2 then 1 else 0)
/-- `X ↦ XA` on the matrix-unit basis. -/
def GRf (A : Op a) : Op (a × a) := Matrix.of fun x y => (if x.1 = y.1 then 1 else 0) * A y.2 x.2
/-- `X ↦ AXA†` on the matrix-unit basis. -/
def GSf (A : Op a) : Op (a × a) := Matrix.of fun x y => A x.1 y.1 * star (A x.2 y.2)

lemma sA_add (M N : Op (a × a)) (X : Op a) :
    superApply (M + N) X = superApply M X + superApply N X := by
  ext i k; simp [superApply, add_mul, Finset.sum_add_distrib]

lemma sA_sub (M N : Op (a × a)) (X : Op a) :
    superApply (M - N) X = superApply M X - superApply N X := by
  ext i k; simp [superApply, sub_mul, Finset.sum_sub_distrib]

lemma sA_smul (c : ℂ) (M : Op (a × a)) (X : Op a) :
    superApply (c • M) X = c • superApply M X := by
  ext i k; simp [superApply, Finset.mul_sum, mul_assoc]

lemma sA_sum {m : ℕ} (M : Fin m → Op (a × a)) (X : Op a) :
    superApply (∑ j, M j) X = ∑ j, superApply (M j) X := by
  ext i k; simp [superApply, Matrix.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

lemma sA_GL (A X : Op a) : superApply (GLf A) X = A * X := by
  ext i k
  simp [superApply, GLf, Fintype.sum_prod_type, Matrix.mul_apply]

lemma sA_GR (A X : Op a) : superApply (GRf A) X = X * A := by
  ext i k
  simp [superApply, GRf, Fintype.sum_prod_type, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro y _; ring

lemma sA_GS (A X : Op a) : superApply (GSf A) X = A * X * Aᴴ := by
  ext i k
  simp only [superApply, GSf, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma generator_dec {m : ℕ} (H : Op a) (L : Fin m → Op a) :
    generator H L = (-Complex.I) • (GLf H - GRf H) +
      ∑ j, (GSf (L j) - (1 / 2 : ℂ) • (GLf ((L j)ᴴ * L j) + GRf ((L j)ᴴ * L j))) := by
  ext x y
  simp only [generator, GLf, GRf, GSf, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]

lemma lind_expand {m : ℕ} (H : Op a) (L : Fin m → Op a) (X : Op a) :
    lindApply H L X = (-Complex.I) • (H * X - X * H) +
      ∑ j, (L j * X * (L j)ᴴ - (1 / 2 : ℂ) • ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j))) := by
  rw [lindApply, generator_dec, sA_add, sA_smul, sA_sub, sA_GL, sA_GR, sA_sum]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [sA_sub, sA_GS, sA_smul, sA_add, sA_GL, sA_GR]

end Lind

section Jump

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma jump_sum (L : Fin m → Op ι) (X : Op ι) :
    ∑ j, L j * X * (L j)ᴴ = traceE (stackB L * X * (stackB L)ᴴ) := by
  ext x y
  simp only [traceE, Matrix.sum_apply]
  rw [Fin.sum_univ_succ]
  have h0 : (stackB L * X * (stackB L)ᴴ) (0, x) (0, y) = 0 := by
    simp [Matrix.mul_apply, stackB]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stackB]
  simp [Fin.succ_ne_zero]

lemma jump_gram (L : Fin m → Op ι) : ∑ j, (L j)ᴴ * L j = (stackB L)ᴴ * stackB L := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  simp [stackB, Fin.succ_ne_zero]

lemma lind_B (H : Op ι) (L : Fin m → Op ι) (X : Op ι) :
    lindApply H L X = (-Complex.I) • (H * X - X * H) +
      (traceE (stackB L * X * (stackB L)ᴴ) - (1 / 2 : ℂ) •
        ((stackB L)ᴴ * stackB L * X + X * ((stackB L)ᴴ * stackB L))) := by
  rw [lind_expand, ← jump_sum, ← jump_gram, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

end Jump

end R82Aux

namespace Lemma21Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The embedding `|0⟩_E ⊗ I_S`. -/
def Z0 : Matrix (Lab m × ι) ι ℂ := fun x y => if x.1 = 0 ∧ x.2 = y then 1 else 0

lemma Z0_mul_apply {α : Type} [Fintype α] (X : Matrix ι α ℂ) (k : Lab m) (i : ι) (y : α) :
    (Z0 (m := m) (ι := ι) * X) (k, i) y = if k = 0 then X i y else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [Matrix.mul_apply, Z0]
  · simp [Matrix.mul_apply, Z0, hk]

lemma Z0H_Z0 : (Z0 (m := m) (ι := ι))ᴴ * Z0 (m := m) (ι := ι) = 1 := by
  funext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Z0, ite_and]
  rw [Finset.sum_eq_single (0 : Lab m)]
  · by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hab, Ne.symm hab]
  · intro k _ hk; simp [hk]
  · simp

lemma stackB_zero (L : Fin m → Op ι) (x y : ι) : stackB L (0, x) y = 0 := by
  simp [stackB]

lemma Jdel_zero (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (x y : ι) : Jdel δ H L (0, x) y = 0 := by
  simp [Jdel, Matrix.mul_apply, stackB_zero]

lemma Z0H_J (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) :
    (Z0 (m := m) (ι := ι))ᴴ * Jdel δ H L = 0 := by
  funext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Z0,
    Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro i _
  by_cases hk : k = 0
  · subst hk; simp [Jdel_zero]
  · simp [hk]

lemma W_eq (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) :
    Wdel δ H L = Z0 (m := m) (ι := ι) * Ndel δ H L + Jdel δ H L := by
  funext x y
  rcases x with ⟨k, i⟩
  rw [Matrix.add_apply, Z0_mul_apply]
  simp [Wdel]

/-- `K + K† = B†B`. -/
lemma Kop_add_conj (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    Kop H L + (Kop H L)ᴴ = (stackB L)ᴴ * stackB L := by
  unfold Kop
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hI, h2]
  module

lemma det_ne_zero (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    (1 + (t : ℂ) • Kop H L).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  set A := 1 + (t : ℂ) • Kop H L with hA
  have hsum : A + Aᴴ = 1 + 1 + (t : ℂ) • ((stackB L)ᴴ * stackB L) := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, ← Kop_add_conj H L hH]
    module
  have hpd : (A + Aᴴ).PosDef := by
    rw [hsum]
    refine Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.add Matrix.PosDef.one) ?_
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast ht)
  have h0 : star v ⬝ᵥ ((A + Aᴴ) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, hAv, dotProduct_zero, zero_add,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hAv, star_zero,
      zero_dotProduct]
  have hpos := hpd.dotProduct_mulVec_pos hv
  rw [h0] at hpos
  exact lt_irrefl _ hpos

lemma NJ_identity (δ : ℝ) (hδ : 0 ≤ δ) (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    (Ndel δ H L)ᴴ * Ndel δ H L + (Jdel δ H L)ᴴ * Jdel δ H L = 1 := by
  set s : ℂ := ((δ / 2 : ℝ) : ℂ) with hs
  set K := Kop H L with hK
  set B := stackB L with hB
  set R := Rdel δ H L with hR
  have hR' : R = (1 + s • K)⁻¹ := rfl
  have hdet := det_ne_zero H L hH (δ / 2) (by positivity)
  have hAR : (1 + s • K) * R = 1 := by
    rw [hR']
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hN : Ndel δ H L = (1 - s • K) * R := rfl
  have hJ : Jdel δ H L = ((Real.sqrt δ : ℝ) : ℂ) • (B * R) := rfl
  have hss : star s = s := by rw [hs, Complex.star_def, Complex.conj_ofReal]
  have hrr : star ((Real.sqrt δ : ℝ) : ℂ) * ((Real.sqrt δ : ℝ) : ℂ) = 2 * s := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ, hs]
    push_cast
    ring
  have hrr' : ((Real.sqrt δ : ℝ) : ℂ) * star ((Real.sqrt δ : ℝ) : ℂ) = 2 * s := by
    rw [mul_comm, hrr]
  have hBB : Bᴴ * B = K + Kᴴ := (Kop_add_conj H L hH).symm
  have key : (1 - s • K)ᴴ * (1 - s • K) + (2 * s) • (Bᴴ * B) = (1 + s • K)ᴴ * (1 + s • K) := by
    rw [hBB]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hss, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  calc (Ndel δ H L)ᴴ * Ndel δ H L + (Jdel δ H L)ᴴ * Jdel δ H L
      = Rᴴ * ((1 - s • K)ᴴ * (1 - s • K) + (2 * s) • (Bᴴ * B)) * R := by
        rw [hN, hJ]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, hrr, hrr', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Rᴴ * ((1 + s • K)ᴴ * (1 + s • K)) * R := by rw [key]
    _ = ((1 + s • K) * R)ᴴ * ((1 + s • K) * R) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hAR, Matrix.conjTranspose_one, Matrix.one_mul]

lemma W_zero (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (x z : ι) :
    Wdel δ H L (0, x) z = Ndel δ H L x z := by
  simp [Wdel, Jdel_zero]

lemma W_succ (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (j : Fin m) (x z : ι) :
    Wdel δ H L (j.succ, x) z = Jdel δ H L (j.succ, x) z := by
  simp [Wdel, Fin.succ_ne_zero]

lemma W_isometry (δ : ℝ) (hδ : 0 ≤ δ) (H : Op ι) (L : Fin m → Op ι) (hH : H.IsHermitian) :
    (Wdel δ H L)ᴴ * Wdel δ H L = 1 := by
  rw [W_eq]
  set N := Ndel δ H L
  set J := Jdel δ H L
  set Z := Z0 (m := m) (ι := ι)
  have h1 : (Z * N + J)ᴴ * (Z * N + J) =
      Nᴴ * ((Zᴴ * Z) * N) + Nᴴ * (Zᴴ * J) + (Zᴴ * J)ᴴ * N + Jᴴ * J := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [h1, Z0H_Z0, Z0H_J, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.conjTranspose_zero,
    Matrix.zero_mul, add_zero]
  exact NJ_identity δ hδ H L hH

lemma Phi_kraus (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) (ρ : Op ι) :
    Phi δ H L ρ = Ndel δ H L * ρ * (Ndel δ H L)ᴴ + traceE (Jdel δ H L * ρ * (Jdel δ H L)ᴴ) := by
  funext x y
  simp only [Phi, traceE, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, W_zero, W_succ,
    Matrix.conjTranspose_apply, Jdel_zero, star_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add]

end Lemma21Aux

namespace W22

section Kraus

variable {a : Type} [Fintype a] [DecidableEq a] [Nonempty a]

/-- The column operator of a finite family. -/
def col {m : ℕ} (A : Fin m → Op a) : Matrix (Fin m × a) a ℂ := fun x y => A x.1 x.2 y

lemma col_gram {m : ℕ} (A : Fin m → Op a) : (col A)ᴴ * col A = ∑ j, (A j)ᴴ * A j := by
  ext i k
  simp only [col, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

lemma col_compress {m : ℕ} (A C : Fin m → Op a) (T : Op a) :
    (col C)ᴴ * amplify (r := Fin m) T * col A = ∑ j, (C j)ᴴ * T * A j := by
  ext i k
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, col, Matrix.conjTranspose_apply]
  have hamp : ∀ (j' j : Fin m) (z x : a), amplify (r := Fin m) T (j', z) (j, x) =
      if j' = j then T z x else 0 := by
    intro j' j z x
    change ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) (j', z) (j, x) = _
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp only [hamp]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro x _
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · simp

lemma kraus_bound {m : ℕ} (A C : Fin m → Op a) (X : Op a) :
    traceNorm (∑ j, A j * X * (C j)ᴴ) ≤ ‖col A‖ * ‖col C‖ * traceNorm X := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : traceNorm (0 : Op a) = 0 := by simp [traceNorm]
    rw [h0]
    have := trace_norm_nonneg X
    positivity
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply trace_norm_le_of_pairing
  intro T hT
  have hcyc : ((∑ j, A j * X * (C j)ᴴ) * T).trace =
      (X * ((col C)ᴴ * amplify (r := Fin m) T * col A)).trace := by
    rw [col_compress, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hM : ‖(col C)ᴴ * amplify (r := Fin m) T * col A‖ ≤ ‖col C‖ * 1 * ‖col A‖ := by
    calc ‖(col C)ᴴ * amplify (r := Fin m) T * col A‖
        ≤ ‖(col C)ᴴ * amplify (r := Fin m) T‖ * ‖col A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(col C)ᴴ‖ * ‖amplify (r := Fin m) T‖) * ‖col A‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖col C‖ * 1 * ‖col A‖ := by
          rw [Matrix.l2_opNorm_conjTranspose, amplify_norm]; gcongr
  calc ‖(X * ((col C)ᴴ * amplify (r := Fin m) T * col A)).trace‖
      ≤ traceNorm X * ‖(col C)ᴴ * amplify (r := Fin m) T * col A‖ := trace_pair_scaled _ _
    _ ≤ traceNorm X * (‖col C‖ * 1 * ‖col A‖) := by
        gcongr; exact trace_norm_nonneg X
    _ = ‖col A‖ * ‖col C‖ * traceNorm X := by ring

end Kraus

end W22

namespace W22

section Psd

lemma dot_self_re {n : Type} [Fintype n] (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma psd_norm_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℂ) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ((τ : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef) : ‖A‖ ≤ Real.sqrt τ := by
  have hdot : ∀ v : n → ℂ, (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ τ * (star v ⬝ᵥ v).re := by
    intro v
    have h1 := h.dotProduct_mulVec_nonneg v
    have h2 : star v ⬝ᵥ (((τ : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A) *ᵥ v) =
        (τ : ℂ) * (star v ⬝ᵥ v) - star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec]
    rw [h2] at h1
    have h3 := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h3
    linarith
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg τ)
  intro x
  have hx : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (Real.sqrt τ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hτ, EuclideanSpace.norm_sq_eq]
    have := hdot (WithLp.ofLp x)
    rw [dot_self_re, dot_self_re] at this
    simpa using this
  have h0 : 0 ≤ Real.sqrt τ * ‖x‖ := mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp hx


end Psd

section Step

variable {a : Type} [Fintype a] [DecidableEq a] [Nonempty a] {m : ℕ}

lemma norm_one_eq : ‖(1 : Op a)‖ = 1 := CStarRing.norm_one

lemma col_gram_stack (L : Fin m → Op a) : (col L)ᴴ * col L = (stackB L)ᴴ * stackB L := by
  rw [col_gram, R82Aux.jump_gram]

lemma col_mul (L : Fin m → Op a) (M : Op a) : col (fun j => L j * M) = col L * M := by
  ext x y
  simp [col, Matrix.mul_apply, Fintype.sum_prod_type]

lemma col_mul_norm (L : Fin m → Op a) (M : Op a) :
    ‖col (fun j => L j * M)‖ ≤ ‖col L‖ * ‖M‖ := by
  rw [col_mul]; exact Matrix.l2_opNorm_mul _ _

lemma gram_norm (L : Fin m → Op a) : ‖(stackB L)ᴴ * stackB L‖ = ‖col L‖ ^ 2 := by
  rw [← col_gram_stack, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

variable (H : Op a) (L : Fin m → Op a) (αH αB : ℝ)

lemma K_norm (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB) :
    ‖Kop H L‖ ≤ αH + αB ^ 2 / 2 := by
  unfold Kop
  have h1 : ‖Complex.I • H‖ ≤ αH := by rw [norm_smul, Complex.norm_I, one_mul]; exact hHn
  have h2 : ‖(1 / 2 : ℂ) • ((stackB L)ᴴ * stackB L)‖ ≤ αB ^ 2 / 2 := by
    rw [norm_smul, gram_norm]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have h3 : ‖col L‖ ^ 2 ≤ αB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBn 2
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

variable {H L}

/-- `A = I + (δ/2)K`. -/
def Aop (δ : ℝ) (H : Op a) (L : Fin m → Op a) : Op a := 1 + ((δ / 2 : ℝ) : ℂ) • Kop H L

lemma A_R (δ : ℝ) (hδ : 0 ≤ δ) (hH : H.IsHermitian) :
    Aop δ H L * Rdel δ H L = 1 ∧ Rdel δ H L * Aop δ H L = 1 := by
  have hdet := Lemma21Aux.det_ne_zero H L hH (δ / 2) (by positivity)
  have hu : IsUnit (Aop δ H L).det := isUnit_iff_ne_zero.mpr hdet
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

lemma R_norm (δ : ℝ) (hδ : 0 ≤ δ) (hH : H.IsHermitian) : ‖Rdel δ H L‖ ≤ 1 := by
  set c : ℂ := ((δ / 2 : ℝ) : ℂ) with hc
  set K := Kop H L
  set R := Rdel δ H L
  set A := Aop δ H L
  have hAR := (A_R (L := L) δ hδ hH).1
  have hcs : star c = c := by rw [hc, Complex.star_def, Complex.conj_ofReal]
  have hAA : Aᴴ * A - 1 = c • ((stackB L)ᴴ * stackB L) + (c * c) • (Kᴴ * K) := by
    have hBB : (stackB L)ᴴ * stackB L = K + Kᴴ := (Lemma21Aux.Kop_add_conj H L hH).symm
    rw [hBB]
    simp only [A, Aop, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← hc]
    module
  have hc0 : (0 : ℂ) ≤ c := by rw [hc]; exact_mod_cast (by positivity : (0 : ℝ) ≤ δ / 2)
  have hpsd : (Aᴴ * A - 1).PosSemidef := by
    rw [hAA]
    refine Matrix.PosSemidef.add ?_ ?_
    · exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hc0
    · exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (mul_nonneg hc0 hc0)
  have h2 : (((1 : ℝ) : ℂ) • (1 : Op a) - Rᴴ * R).PosSemidef := by
    have h3 := hpsd.conjTranspose_mul_mul_same R
    have h4 : Rᴴ * (Aᴴ * A - 1) * R = 1 - Rᴴ * R := by
      have : Rᴴ * (Aᴴ * A) * R = (A * R)ᴴ * (A * R) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, this, hAR, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
    rw [h4] at h3
    simpa using h3
  have := psd_norm_le R 1 zero_le_one h2
  simpa using this

lemma R_sub_one (δ : ℝ) (hδ : 0 ≤ δ) (hH : H.IsHermitian) :
    Rdel δ H L - 1 = -(((δ / 2 : ℝ) : ℂ) • (Kop H L * Rdel δ H L)) := by
  have hAR := (A_R (L := L) δ hδ hH).1
  unfold Aop at hAR
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at hAR
  rw [← hAR]
  abel

lemma N_eq (δ : ℝ) (hδ : 0 ≤ δ) (hH : H.IsHermitian) :
    Ndel δ H L = 1 - (δ : ℂ) • (Kop H L * Rdel δ H L) := by
  have hAR := (A_R (L := L) δ hδ hH).1
  unfold Aop at hAR
  unfold Ndel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at hAR
  have hcc : (δ : ℂ) = ((δ / 2 : ℝ) : ℂ) + ((δ / 2 : ℝ) : ℂ) := by push_cast; ring
  have h1 : Rdel δ H L - ((δ / 2 : ℝ) : ℂ) • (Kop H L * Rdel δ H L) =
      (Rdel δ H L + ((δ / 2 : ℝ) : ℂ) • (Kop H L * Rdel δ H L)) -
        (((δ / 2 : ℝ) : ℂ) + ((δ / 2 : ℝ) : ℂ)) • (Kop H L * Rdel δ H L) := by
    rw [add_smul]; abel
  rw [h1, hAR, ← hcc]

lemma N_norm (δ : ℝ) (hδ : 0 ≤ δ) (hH : H.IsHermitian) : ‖Ndel δ H L‖ ≤ 1 := by
  have hNJ := Lemma21Aux.NJ_identity δ hδ H L hH
  have h2 : (((1 : ℝ) : ℂ) • (1 : Op a) - (Ndel δ H L)ᴴ * Ndel δ H L).PosSemidef := by
    have : ((1 : ℝ) : ℂ) • (1 : Op a) - (Ndel δ H L)ᴴ * Ndel δ H L =
        (Jdel δ H L)ᴴ * Jdel δ H L := by
      rw [← hNJ]; simp
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  simpa using psd_norm_le _ 1 zero_le_one h2

lemma traceE_smul (c : ℂ) (M : Op (Lab m × a)) : traceE (c • M) = c • traceE M := by
  ext x y; simp [traceE, Finset.mul_sum]

lemma Phi_form (δ : ℝ) (hδ : 0 ≤ δ) (X : Op a) :
    Phi δ H L X = Ndel δ H L * X * (Ndel δ H L)ᴴ +
      (δ : ℂ) • ∑ j, (L j * Rdel δ H L) * X * (L j * Rdel δ H L)ᴴ := by
  rw [Lemma21Aux.Phi_kraus]
  congr 1
  unfold Jdel
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [traceE_smul]
  have hs : star ((Real.sqrt δ : ℝ) : ℂ) * ((Real.sqrt δ : ℝ) : ℂ) = (δ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ]
  rw [hs]
  congr 1
  have h := R82Aux.jump_sum L (Rdel δ H L * X * (Rdel δ H L)ᴴ)
  rw [Matrix.conjTranspose_mul]
  have e1 : stackB L * Rdel δ H L * X * ((Rdel δ H L)ᴴ * (stackB L)ᴴ) =
      stackB L * (Rdel δ H L * X * (Rdel δ H L)ᴴ) * (stackB L)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e1, ← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma lind_form (hH : H.IsHermitian) (X : Op a) :
    lindApply H L X = -(Kop H L * X) - X * (Kop H L)ᴴ + ∑ j, L j * X * (L j)ᴴ := by
  rw [R82Aux.lind_expand]
  have hK : Kop H L = Complex.I • H + (1 / 2 : ℂ) • ∑ j, (L j)ᴴ * L j := by
    unfold Kop; rw [R82Aux.jump_gram]
  have hKc : (Kop H L)ᴴ = (-Complex.I) • H + (1 / 2 : ℂ) • ∑ j, (L j)ᴴ * L j := by
    rw [hK, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hH.eq, Matrix.conjTranspose_sum]
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hI, h2]
    congr 2
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hKc, hK]
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, smul_sub,
    smul_add]
  module

variable (H L) in
lemma gen_bound (hH : H.IsHermitian) (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB) (X : Op a) :
    traceNorm (lindApply H L X) ≤ 2 * alphaTot αH αB * traceNorm X := by
  rw [lind_form hH]
  have hK := K_norm H L αH αB hHn hBn
  have hN := trace_norm_nonneg X
  have h1 : traceNorm (Kop H L * X) ≤ ‖Kop H L‖ * traceNorm X := by
    have := trace_norm_sandwich (Kop H L) X 1
    rw [Matrix.mul_one, norm_one_eq, mul_one] at this
    exact this
  have h2 : traceNorm (X * (Kop H L)ᴴ) ≤ ‖Kop H L‖ * traceNorm X := by
    have := trace_norm_sandwich 1 X (Kop H L)ᴴ
    rw [Matrix.one_mul, norm_one_eq, one_mul, Matrix.l2_opNorm_conjTranspose] at this
    exact this
  have h3 : traceNorm (∑ j, L j * X * (L j)ᴴ) ≤ ‖col L‖ * ‖col L‖ * traceNorm X :=
    kraus_bound L L X
  have hcol : ‖col L‖ * ‖col L‖ ≤ αB ^ 2 := by
    have := mul_le_mul hBn hBn (norm_nonneg _) (le_trans (norm_nonneg _) hBn)
    nlinarith
  calc traceNorm (-(Kop H L * X) - X * (Kop H L)ᴴ + ∑ j, L j * X * (L j)ᴴ)
      ≤ traceNorm (-(Kop H L * X) - X * (Kop H L)ᴴ) + traceNorm (∑ j, L j * X * (L j)ᴴ) :=
        trace_norm_add_le _ _
    _ ≤ (traceNorm (Kop H L * X) + traceNorm (X * (Kop H L)ᴴ)) +
          traceNorm (∑ j, L j * X * (L j)ᴴ) := by
        gcongr
        rw [sub_eq_add_neg]
        exact (trace_norm_add_le _ _).trans (add_le_add (trace_norm_neg_le _) (trace_norm_neg_le _))
    _ ≤ (‖Kop H L‖ * traceNorm X + ‖Kop H L‖ * traceNorm X) + ‖col L‖ * ‖col L‖ * traceNorm X := by
        gcongr
    _ ≤ ((αH + αB ^ 2 / 2) * traceNorm X + (αH + αB ^ 2 / 2) * traceNorm X) +
          αB ^ 2 * traceNorm X := by gcongr
    _ = 2 * alphaTot αH αB * traceNorm X := by unfold alphaTot; ring

variable (H L) in
lemma phi_euler (hH : H.IsHermitian) (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB) (hαH : 0 < αH)
    (hαB : 0 ≤ αB) (δ : ℝ) (hδ : 0 ≤ δ) (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (X : Op a) :
    traceNorm (Phi δ H L X - (X + (δ : ℂ) • lindApply H L X)) ≤
      4 * (alphaTot αH αB * δ) ^ 2 * traceNorm X := by
  set α := alphaTot αH αB with hαdef
  set K := Kop H L with hKdef
  set R := Rdel δ H L with hRdef
  set N := Ndel δ H L with hNdef
  set M : Op a := 1 - (δ : ℂ) • K with hMdef
  set N1 := traceNorm X with hN1
  have hN1n : 0 ≤ N1 := trace_norm_nonneg X
  have hαB2 : αB ^ 2 ≤ α := by rw [hαdef]; unfold alphaTot; linarith
  have hα0 : 0 ≤ α := le_trans (sq_nonneg αB) hαB2
  have hKn : ‖K‖ ≤ α := by
    have := K_norm H L αH αB hHn hBn
    rw [hαdef]; unfold alphaTot; nlinarith [sq_nonneg αB]
  have hRn : ‖R‖ ≤ 1 := R_norm δ hδ hH
  have hNn : ‖N‖ ≤ 1 := N_norm δ hδ hH
  have hR1 : R - 1 = -(((δ / 2 : ℝ) : ℂ) • (K * R)) := R_sub_one δ hδ hH
  have hNeq : N = 1 - (δ : ℂ) • (K * R) := N_eq δ hδ hH
  have hR1n : ‖R - 1‖ ≤ δ / 2 * α := by
    rw [hR1, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc δ / 2 * ‖K * R‖ ≤ δ / 2 * (‖K‖ * ‖R‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ δ / 2 * (α * 1) := by gcongr
      _ = δ / 2 * α := by ring
  have hNM : N - M = (((δ * (δ / 2)) : ℝ) : ℂ) • (K * (K * R)) := by
    have h1 : N - M = (δ : ℂ) • (K * (1 - R)) := by
      rw [hNeq, hMdef, Matrix.mul_sub, Matrix.mul_one, smul_sub]; abel
    have h2 : 1 - R = ((δ / 2 : ℝ) : ℂ) • (K * R) := by
      rw [← neg_sub, hR1, neg_neg]
    rw [h1, h2, Matrix.mul_smul, smul_smul]
    push_cast; ring_nf
  have hNMn : ‖N - M‖ ≤ δ ^ 2 / 2 * α ^ 2 := by
    rw [hNM, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc δ * (δ / 2) * ‖K * (K * R)‖ ≤ δ * (δ / 2) * (‖K‖ * (‖K‖ * ‖R‖)) := by
          gcongr; exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ δ * (δ / 2) * (α * (α * 1)) := by gcongr
      _ = δ ^ 2 / 2 * α ^ 2 := by ring
  have hMn : ‖M‖ ≤ 1 + α * δ := by
    rw [hMdef]
    calc ‖(1 : Op a) - (δ : ℂ) • K‖ ≤ ‖(1 : Op a)‖ + ‖(δ : ℂ) • K‖ := norm_sub_le _ _
      _ ≤ 1 + δ * α := by
          rw [norm_one_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]; gcongr
      _ = 1 + α * δ := by ring
  -- decomposition
  have hsum : ∑ j, (L j * R) * X * (L j * R)ᴴ - ∑ j, L j * X * (L j)ᴴ =
      ∑ j, (L j * (R - 1)) * X * (L j * R)ᴴ + ∑ j, L j * X * (L j * (R - 1))ᴴ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul]
    abel
  have hfirst : N * X * Nᴴ - X + (δ : ℂ) • (K * X) + (δ : ℂ) • (X * Kᴴ) =
      (N - M) * X * Nᴴ + M * X * (N - M)ᴴ + ((δ : ℂ) * δ) • (K * X * Kᴴ) := by
    have hsd : star (δ : ℂ) = δ := by rw [Complex.star_def, Complex.conj_ofReal]
    simp only [hMdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsd, smul_sub]
    module
  have hdec : Phi δ H L X - (X + (δ : ℂ) • lindApply H L X) =
      ((N - M) * X * Nᴴ + M * X * (N - M)ᴴ + ((δ : ℂ) * δ) • (K * X * Kᴴ)) +
        (δ : ℂ) • (∑ j, (L j * (R - 1)) * X * (L j * R)ᴴ + ∑ j, L j * X * (L j * (R - 1))ᴴ) := by
    rw [← hfirst, ← hsum, Phi_form δ hδ X, lind_form hH X]
    module
  rw [hdec]
  -- bounds
  have b1 : traceNorm ((N - M) * X * Nᴴ) ≤ δ ^ 2 / 2 * α ^ 2 * 1 * N1 := by
    refine (trace_norm_sandwich _ _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]; gcongr
  have b2 : traceNorm (M * X * (N - M)ᴴ) ≤ (1 + α * δ) * (δ ^ 2 / 2 * α ^ 2) * N1 := by
    refine (trace_norm_sandwich _ _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]; gcongr
  have b3 : traceNorm (((δ : ℂ) * δ) • (K * X * Kᴴ)) ≤ δ ^ 2 * (α * α * N1) := by
    refine (trace_norm_smul_le _ _).trans ?_
    have hn : ‖(δ : ℂ) * δ‖ = δ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]; ring
    rw [hn]
    gcongr
    refine (trace_norm_sandwich _ _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]; gcongr
  have hcR1 : ‖col (fun j => L j * (R - 1))‖ ≤ αB * (δ / 2 * α) :=
    (col_mul_norm L (R - 1)).trans (by gcongr)
  have hcR : ‖col (fun j => L j * R)‖ ≤ αB * 1 := (col_mul_norm L R).trans (by gcongr)
  have b4 : traceNorm (∑ j, (L j * (R - 1)) * X * (L j * R)ᴴ) ≤
      (αB * (δ / 2 * α)) * (αB * 1) * N1 :=
    (kraus_bound (fun j => L j * (R - 1)) (fun j => L j * R) X).trans (by gcongr)
  have b5 : traceNorm (∑ j, L j * X * (L j * (R - 1))ᴴ) ≤ αB * (αB * (δ / 2 * α)) * N1 :=
    (kraus_bound L (fun j => L j * (R - 1)) X).trans (by gcongr)
  have b6 : traceNorm ((δ : ℂ) • (∑ j, (L j * (R - 1)) * X * (L j * R)ᴴ +
      ∑ j, L j * X * (L j * (R - 1))ᴴ)) ≤
      δ * ((αB * (δ / 2 * α)) * (αB * 1) * N1 + αB * (αB * (δ / 2 * α)) * N1) := by
    refine (trace_norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hδ]
    gcongr
    exact (trace_norm_add_le _ _).trans (add_le_add b4 b5)
  have hx : α * δ ≤ 1 / 2 := hαδ
  have hx0 : 0 ≤ α * δ := by positivity
  calc traceNorm (((N - M) * X * Nᴴ + M * X * (N - M)ᴴ + ((δ : ℂ) * δ) • (K * X * Kᴴ)) +
        (δ : ℂ) • (∑ j, (L j * (R - 1)) * X * (L j * R)ᴴ + ∑ j, L j * X * (L j * (R - 1))ᴴ))
      ≤ (traceNorm ((N - M) * X * Nᴴ) + traceNorm (M * X * (N - M)ᴴ) +
          traceNorm (((δ : ℂ) * δ) • (K * X * Kᴴ))) +
        traceNorm ((δ : ℂ) • (∑ j, (L j * (R - 1)) * X * (L j * R)ᴴ +
          ∑ j, L j * X * (L j * (R - 1))ᴴ)) := by
        refine (trace_norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (trace_norm_add_le _ _).trans (add_le_add (trace_norm_add_le _ _) le_rfl)
    _ ≤ (δ ^ 2 / 2 * α ^ 2 * 1 * N1 + (1 + α * δ) * (δ ^ 2 / 2 * α ^ 2) * N1 +
          δ ^ 2 * (α * α * N1)) +
        δ * ((αB * (δ / 2 * α)) * (αB * 1) * N1 + αB * (αB * (δ / 2 * α)) * N1) := by
        gcongr
    _ ≤ 4 * (α * δ) ^ 2 * N1 := by
        have e1 : δ * ((αB * (δ / 2 * α)) * (αB * 1) * N1 + αB * (αB * (δ / 2 * α)) * N1) =
            αB ^ 2 * α * δ ^ 2 * N1 := by ring
        rw [e1]
        have e2 : αB ^ 2 * α * δ ^ 2 * N1 ≤ α * α * δ ^ 2 * N1 := by
          have : 0 ≤ α * δ ^ 2 * N1 := by positivity
          nlinarith
        have e3 : (1 + α * δ) * (δ ^ 2 / 2 * α ^ 2) * N1 ≤ (3 / 2) * (δ ^ 2 / 2 * α ^ 2) * N1 := by
          have : 0 ≤ (δ ^ 2 / 2 * α ^ 2) * N1 := by positivity
          nlinarith
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg α)) hN1n]

/-- The exact step `e^{sL}` as a linear map. -/
def exactStep (H : Op a) (L : Fin m → Op a) (s : ℝ) : Op a →ₗ[ℂ] Op a :=
  act (NormedSpace.exp ((s : ℂ) • generator H L))

lemma act_gen (X : Op a) : act (generator H L) X = lindApply H L X := rfl

lemma evolution_eq (s : ℝ) (X : Op a) : evolution H L s X = exactStep H L s X := rfl

variable (H L) in
lemma exp_euler (hH : H.IsHermitian) (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB) (hαH : 0 < αH)
    (δ : ℝ) (hδ : 0 ≤ δ) (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (X : Op a) :
    traceNorm (exactStep H L δ X - (X + (δ : ℂ) • lindApply H L X)) ≤
      (2 * Real.exp 1) * (alphaTot αH αB * δ) ^ 2 * traceNorm X := by
  set α := alphaTot αH αB with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef]; unfold alphaTot; positivity
  let c := 2 * (α * δ)
  let S := (δ : ℂ) • generator H L
  let N := traceNorm X
  have hN : 0 ≤ N := trace_norm_nonneg X
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hS (Z : Op a) : traceNorm (act S Z) ≤ c * traceNorm Z := by
    change traceNorm (actOn Z ((δ : ℂ) • generator H L)) ≤ _
    rw [map_smul]
    refine (trace_norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hδ]
    have hg := gen_bound H L αH αB hH hHn hBn Z
    change traceNorm (act (generator H L) Z) ≤ _ at hg
    calc δ * traceNorm (actOn Z (generator H L)) ≤ δ * (2 * α * traceNorm Z) := by
          gcongr; exact hg
      _ = c * traceNorm Z := by dsimp [c]; ring
  let f (n : ℕ) : Super a := ((n.factorial : ℂ)⁻¹) • S ^ n
  have hsum : HasSum f (NormedSpace.exp S) := NormedSpace.exp_series_hasSum_exp' S
  have hf : Summable (fun n => f (n+2)) := hsum.summable.comp_injective (by
    intro m n h; exact Nat.add_right_cancel h)
  have hsplit : 1 + S + ∑' n : ℕ, f (n+2) = NormedSpace.exp S := by
    have ht := hsum.summable.sum_add_tsum_nat_add 2
    rw [hsum.tsum_eq] at ht
    simpa [Finset.sum_range_succ, f] using ht
  have hTail : HasSum (fun n => actOn X (f (n+2)))
      (exactStep H L δ X - (X + (δ : ℂ) • lindApply H L X)) := by
    have ht := hf.hasSum.map (actOn X) (actOn X).continuous_of_finiteDimensional
    rw [eq_sub_of_add_eq' hsplit] at ht
    suffices heq : actOn X (NormedSpace.exp S - (1 + S)) =
        exactStep H L δ X - (X + (δ : ℂ) • lindApply H L X) by
      rw [← heq]
      exact ht
    rw [map_sub, map_add]
    change act (NormedSpace.exp S) X - (act 1 X + actOn X ((δ : ℂ) • generator H L)) = _
    rw [act_one, map_smul]
    rfl
  have hterm (n : ℕ) : traceNorm (actOn X (f (n+2))) ≤ (c^2 * N / 2) * ((n.factorial : ℝ)⁻¹) := by
    change traceNorm (actOn X (((n+2).factorial : ℂ)⁻¹ • S^(n+2))) ≤ _
    rw [map_smul]
    have hcast : ‖(((n+2).factorial : ℂ)⁻¹)‖ = ((n+2).factorial : ℝ)⁻¹ := by simp
    have hfac : ((n+2).factorial : ℝ)⁻¹ ≤ (1 / 2) * (n.factorial : ℝ)⁻¹ := by
      have h1 : (2 : ℝ) * n.factorial ≤ (n+2).factorial := by
        have : (n+2).factorial = (n+2) * ((n+1) * n.factorial) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
        rw [this]; push_cast
        have hf0 : (0 : ℝ) ≤ n.factorial := by positivity
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [mul_nonneg hn0 hf0, mul_nonneg (mul_nonneg hn0 hn0) hf0]
      have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) h1
    refine (trace_norm_smul_le _ _).trans ?_
    rw [hcast]
    calc
      _ ≤ ((n+2).factorial : ℝ)⁻¹ * (c^(n+2) * N) :=
        mul_le_mul_of_nonneg_left (act_pow_bound S c hc0 hS _ X) (by positivity)
      _ ≤ ((1 / 2) * (n.factorial : ℝ)⁻¹) * (c^2 * N) := by
        have hp : c ^ (n+2) ≤ c^2 := by
          rw [pow_add]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc0 hc1)
        gcongr
      _ = _ := by ring
  have hExp : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ))
  apply trace_norm_hasSum hTail
  intro n
  calc
    _ ≤ ∑ k ∈ Finset.range n, (c^2 * N / 2) * (k.factorial : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ ≤ c^2 * N / 2 * Real.exp 1 := by
      rw [← Finset.mul_sum, ← hExp.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hExp.summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := by dsimp [c, N]; ring

/-- The rational step as a superoperator matrix. -/
def PhiS (δ : ℝ) (H : Op a) (L : Fin m → Op a) : Super a :=
  sandwich (Ndel δ H L) (Ndel δ H L)ᴴ +
    (δ : ℂ) • ∑ j, sandwich (L j * Rdel δ H L) (L j * Rdel δ H L)ᴴ

lemma act_PhiS (δ : ℝ) (hδ : 0 ≤ δ) (X : Op a) : act (PhiS δ H L) X = Phi δ H L X := by
  rw [Phi_form δ hδ X]
  change actOn X (_ + _ • ∑ j, _) = _
  rw [map_add, map_smul, map_sum]
  change act (sandwich _ _) X + (δ : ℂ) • ∑ j, act (sandwich _ _) X = _
  simp only [act_sandwich]

lemma phi_contraction (δ : ℝ) (hδ : 0 ≤ δ) (hH : H.IsHermitian) (X : Op a) :
    traceNorm (Phi δ H L X) ≤ traceNorm X := by
  have hW := Lemma21Aux.W_isometry δ hδ H L hH
  set A : Fin (m + 1) → Op a := fun k => Matrix.of fun x y => Wdel δ H L (k, x) y with hA
  have hcol : col A = Wdel δ H L := by ext x y; rfl
  have hPhi : Phi δ H L X = ∑ k, A k * X * (A k)ᴴ := by
    ext x y
    simp only [Phi, traceE, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hA,
      Matrix.of_apply]
  rw [hPhi]
  refine (kraus_bound A A X).trans ?_
  rw [hcol]
  have hWn : ‖Wdel δ H L‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (Wdel δ H L)
    rw [hW, norm_one_eq] at h
    nlinarith [norm_nonneg (Wdel δ H L)]
  calc ‖Wdel δ H L‖ * ‖Wdel δ H L‖ * traceNorm X ≤ 1 * 1 * traceNorm X := by
        gcongr; exact trace_norm_nonneg X
    _ = traceNorm X := by ring

variable (H L) in
lemma step_error (hH : H.IsHermitian) (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB) (hαH : 0 < αH)
    (hαB : 0 ≤ αB) (δ : ℝ) (hδ : 0 ≤ δ) (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (X : Op a) :
    traceNorm (Phi δ H L X - exactStep H L δ X) ≤ 10 * (alphaTot αH αB * δ) ^ 2 * traceNorm X := by
  set U := X + (δ : ℂ) • lindApply H L X
  have h1 := phi_euler H L αH αB hH hHn hBn hαH hαB δ hδ hαδ X
  have h2 := exp_euler H L αH αB hH hHn hBn hαH δ hδ hαδ X
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hN := trace_norm_nonneg X
  rw [show Phi δ H L X - exactStep H L δ X = (Phi δ H L X - U) + -(exactStep H L δ X - U) by abel]
  calc traceNorm ((Phi δ H L X - U) + -(exactStep H L δ X - U))
      ≤ traceNorm (Phi δ H L X - U) + traceNorm (exactStep H L δ X - U) :=
        (trace_norm_add_le _ _).trans (add_le_add le_rfl (trace_norm_neg_le _))
    _ ≤ 4 * (alphaTot αH αB * δ) ^ 2 * traceNorm X +
          (2 * Real.exp 1) * (alphaTot αH αB * δ) ^ 2 * traceNorm X := add_le_add h1 h2
    _ ≤ 10 * (alphaTot αH αB * δ) ^ 2 * traceNorm X := by
        have : 0 ≤ (alphaTot αH αB * δ) ^ 2 * traceNorm X := by positivity
        nlinarith

variable (H L) in
lemma exact_contraction (hH : H.IsHermitian) (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB)
    (hαH : 0 < αH) (hαB : 0 ≤ αB) (s : ℝ) (hs : 0 ≤ s) (X : Op a) :
    traceNorm (exactStep H L s X) ≤ traceNorm X := by
  set α := alphaTot αH αB with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef]; unfold alphaTot; positivity
  open Filter in
  have hlim : Tendsto (fun m : ℕ => Real.exp (10 * (α * s)^2 / m) * traceNorm X)
      atTop (nhds (traceNorm X)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (10 * (α * s)^2))).mul_const (traceNorm X)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Filter.eventually_ge_atTop 1,
    Filter.Tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)
      (tendsto_const_div_atTop_nhds_zero_nat (α * s))] with m hm hsmall
  have hm' : 0 < m := hm
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hsmall0 : 0 ≤ s / (m : ℝ) := by positivity
  have hsm : α * (s / m) ≤ 1 / 2 := by
    rw [← mul_div_assoc]; exact hsmall.le
  have hgrow : ∀ Z : Op a, traceNorm (act (NormedSpace.exp (((s / m : ℝ) : ℂ) • generator H L)) Z) ≤
      (1 + 10 * (α * (s / m))^2) * traceNorm Z := by
    intro Z
    have P := phi_contraction (L := L) (s / m) hsmall0 hH Z
    have E := step_error H L αH αB hH hHn hBn hαH hαB (s / m) hsmall0 hsm Z
    change traceNorm (exactStep H L (s / m) Z) ≤ _
    set Ph := Phi (s / m) H L Z
    set Ex := exactStep H L (s / m) Z
    have heq : Ex = Ph + -(Ph - Ex) := by abel
    calc traceNorm Ex = traceNorm (Ph + -(Ph - Ex)) := congrArg traceNorm heq
      _ ≤ traceNorm Ph + traceNorm (Ph - Ex) :=
        (trace_norm_add_le _ _).trans (add_le_add le_rfl (trace_norm_neg_le _))
      _ ≤ traceNorm Z + 10 * (α * (s / m))^2 * traceNorm Z := add_le_add P E
      _ = _ := by ring
  change traceNorm (act (NormedSpace.exp ((s : ℂ) • generator H L)) X) ≤ _
  rw [← exp_div_pow _ s m hm', show 10 * (α * s)^2 / (m : ℝ) =
    (m : ℝ) * (10 * (α * (s / m))^2) by field_simp, Real.exp_nat_mul]
  refine (act_pow_bound _ (1 + 10 * (α * (s / m))^2) (by positivity) hgrow m X).trans ?_
  apply mul_le_mul_of_nonneg_right _ (trace_norm_nonneg X)
  apply pow_le_pow_left₀ (by positivity)
  simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (10 * (α * (s / m))^2)

variable (H L) in
lemma J_step (hH : H.IsHermitian) (hHn : ‖H‖ ≤ αH) (hBn : ‖col L‖ ≤ αB) (hαH : 0 < αH)
    (hαB : 0 ≤ αB) (t : ℝ) (J : ℕ) (ht : 0 ≤ t) (hJ : 1 ≤ J)
    (hαδ : alphaTot αH αB * (t / J) ≤ 1 / 2) (X : Op a) :
    traceNorm ((Phi (t / J) H L)^[J] X - exactStep H L t X) ≤
      10 * (alphaTot αH αB * t) ^ 2 / J * traceNorm X := by
  have hJ' : 0 < J := hJ
  have hJR : (J : ℝ) ≠ 0 := by positivity
  have hδ : 0 ≤ t / (J : ℝ) := by positivity
  have heq : (act (PhiS (t / J) H L) : Op a → Op a) = Phi (t / J) H L :=
    funext fun Y => act_PhiS (t / J) hδ Y
  rw [← heq, exactStep, ← exp_div_pow _ t J hJ', act_pow_eq_iterate]
  have h := iterate_contract_bound (act (PhiS (t / J) H L)) (exactStep H L (t / J))
    (10 * (alphaTot αH αB * (t / J))^2) (by positivity)
    (fun Y => (act_PhiS (t / J) hδ Y) ▸ phi_contraction (t / J) hδ hH Y)
    (fun Y => exact_contraction H L αH αB hH hHn hBn hαH hαB (t / J) hδ Y)
    (fun Y => (act_PhiS (t / J) hδ Y) ▸ step_error H L αH αB hH hHn hBn hαH hαB (t / J) hδ hαδ Y)
    J X
  refine h.trans_eq ?_
  congr 1
  field_simp

end Step

end W22

namespace W22

section Amp

open RandomDimReduction.Channel (stabilize)

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
  [Nonempty b] {m : ℕ}

lemma GLf_eq (A : Op a) : R82Aux.GLf A = sandwich A 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [R82Aux.GLf, sandwich, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma GRf_eq (A : Op a) : R82Aux.GRf A = sandwich 1 A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [R82Aux.GRf, sandwich, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma GSf_eq (A : Op a) : R82Aux.GSf A = sandwich A Aᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [R82Aux.GSf, sandwich, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

lemma generator_sandwich (H : Op a) (L : Fin m → Op a) :
    generator H L = (-Complex.I) • (sandwich H 1 - sandwich 1 H) +
      ∑ j, (sandwich (L j) (L j)ᴴ - (1 / 2 : ℂ) • (sandwich ((L j)ᴴ * L j) 1 +
        sandwich 1 ((L j)ᴴ * L j))) := by
  rw [R82Aux.generator_dec]
  simp only [GLf_eq, GRf_eq, GSf_eq]

lemma superLift_generator (H : Op a) (L : Fin m → Op a) :
    superLift (b := b) (generator H L) =
      generator (amplify (r := b) H) (fun j => amplify (r := b) (L j)) := by
  rw [generator_sandwich, generator_sandwich]
  simp only [map_add, map_sub, map_smul, map_sum, superLift_sandwich, map_one, map_mul,
    amplify_adj]

lemma amp_Kop (H : Op a) (L : Fin m → Op a) :
    amplify (r := b) (Kop H L) = Kop (amplify (r := b) H) (fun j => amplify (r := b) (L j)) := by
  unfold Kop
  rw [← R82Aux.jump_gram, ← R82Aux.jump_gram]
  simp only [map_add, map_smul, map_sum, map_mul, amplify_adj]

lemma amp_Rdel (δ : ℝ) (H : Op a) (L : Fin m → Op a) :
    amplify (r := b) (Rdel δ H L) =
      Rdel δ (amplify (r := b) H) (fun j => amplify (r := b) (L j)) := by
  unfold Rdel
  rw [amplify_inv, ← amp_Kop]
  simp only [map_add, map_smul, map_one]

lemma amp_Ndel (δ : ℝ) (H : Op a) (L : Fin m → Op a) :
    amplify (r := b) (Ndel δ H L) =
      Ndel δ (amplify (r := b) H) (fun j => amplify (r := b) (L j)) := by
  unfold Ndel
  rw [map_mul, amp_Rdel, ← amp_Kop]
  simp only [map_sub, map_smul, map_one]

lemma superLift_PhiS (δ : ℝ) (H : Op a) (L : Fin m → Op a) :
    superLift (b := b) (PhiS δ H L) =
      PhiS δ (amplify (r := b) H) (fun j => amplify (r := b) (L j)) := by
  unfold PhiS
  simp only [map_add, map_smul, map_sum, superLift_sandwich, amplify_adj, map_mul, amp_Ndel,
    amp_Rdel]

lemma stab_Phi (δ : ℝ) (hδ : 0 ≤ δ) (H : Op a) (L : Fin m → Op a) :
    (stabilize (b := a) (r := b) (Phi δ H L) : Op (b × a) → Op (b × a)) =
      Phi δ (amplify (r := b) H) (fun j => amplify (r := b) (L j)) := by
  funext Y
  have heq : (act (PhiS δ H L) : Op a → Op a) = Phi δ H L := funext fun X => act_PhiS δ hδ X
  rw [← heq, ← superLift_act, superLift_PhiS, act_PhiS δ hδ]

lemma stab_exact (s : ℝ) (H : Op a) (L : Fin m → Op a) (Y : Op (b × a)) :
    stabilize (exactStep H L s) Y =
      exactStep (amplify (r := b) H) (fun j => amplify (r := b) (L j)) s Y := by
  let _ : NormedAlgebra ℚ (Super a) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Super (b × a)) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold exactStep
  rw [← superLift_act, NormedSpace.map_exp (superLift (a := a) (b := b))
    ((superLift (a := a) (b := b)).toLinearMap.continuous_of_finiteDimensional),
    map_smul, superLift_generator]

lemma amp_herm (H : Op a) (hH : H.IsHermitian) : (amplify (r := b) H).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← amplify_adj, hH.eq]

lemma col_amp_norm (L : Fin m → Op a) :
    ‖col (fun j => amplify (r := b) (L j))‖ = ‖col L‖ := by
  have h1 : ‖col (fun j => amplify (r := b) (L j))‖ * ‖col (fun j => amplify (r := b) (L j))‖ =
      ‖col L‖ * ‖col L‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      col_gram, col_gram]
    have : ∑ j, (amplify (r := b) (L j))ᴴ * amplify (r := b) (L j) =
        amplify (r := b) (∑ j, (L j)ᴴ * L j) := by
      simp only [map_sum, map_mul, amplify_adj]
    rw [this, amplify_norm]
  have h0 := norm_nonneg (col (fun j => amplify (r := b) (L j)))
  have h0' := norm_nonneg (col L)
  nlinarith [sq_nonneg (‖col (fun j => amplify (r := b) (L j))‖ - ‖col L‖),
    sq_nonneg (‖col (fun j => amplify (r := b) (L j))‖ + ‖col L‖)]

end Amp

end W22

namespace W22

open RandomDimReduction.Channel (stabilize)

lemma spectral_eq2 {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :
    spectral A = ‖A‖ := by
  unfold spectral
  congr

lemma col_norm_stack {a : Type} [Fintype a] [DecidableEq a] [Nonempty a] {m : ℕ}
    (L : Fin m → Op a) : ‖col L‖ = ‖stackB L‖ := by
  have h1 : ‖col L‖ * ‖col L‖ = ‖stackB L‖ * ‖stackB L‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      col_gram_stack]
  have h0 := norm_nonneg (col L)
  have h0' := norm_nonneg (stackB L)
  nlinarith [sq_nonneg (‖col L‖ - ‖stackB L‖), sq_nonneg (‖col L‖ + ‖stackB L‖)]

lemma traceNorm_empty {a : Type} [Fintype a] {inst : DecidableEq a} [IsEmpty a] (M : Op a) :
    @QAlgorithms.traceNorm a _ inst M = 0 := by
  unfold traceNorm
  simp [Matrix.trace]

end W22

open W22 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : Op ι)
    (L : Fin m → Op ι) (αH αB : ℝ) (hαH : 0 < αH) (hαB : 0 < αB) (hH : H.IsHermitian)
    (hHn : spectral H ≤ αH) (hBn : spectral (stackB L) ≤ αB) :
    (∀ δ : ℝ, 0 ≤ δ → alphaTot αH αB * δ ≤ 1 / 2 →
      RandomDimReduction.Channel.diamond (fun X => Phi δ H L X - evolution H L δ X) ≤
        ENNReal.ofReal (10 * (alphaTot αH αB * δ) ^ 2)) ∧
    (∀ (t : ℝ) (J : ℕ), 0 ≤ t → 1 ≤ J → alphaTot αH αB * (t / J) ≤ 1 / 2 →
      RandomDimReduction.Channel.diamond
          (fun X => (Phi (t / J) H L)^[J] X - evolution H L t X) ≤
        ENNReal.ofReal (10 * (alphaTot αH αB * t) ^ 2 / J)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · constructor
    · intro δ _ _
      unfold RandomDimReduction.Channel.diamond
      refine iSup_le fun Y => iSup_le fun _ => ?_
      rw [traceNorm_empty]; simp
    · intro t J _ _ _
      unfold RandomDimReduction.Channel.diamond
      refine iSup_le fun Y => iSup_le fun _ => ?_
      rw [traceNorm_empty]; simp
  have hHn' : ‖H‖ ≤ αH := by rw [← spectral_eq2]; exact hHn
  have hcol : ‖W22.col L‖ ≤ αB := by rw [col_norm_stack, ← spectral_eq2]; exact hBn
  set H' := amplify (r := ι) H with hH'def
  set L' := fun j => amplify (r := ι) (L j) with hL'def
  have hH' : H'.IsHermitian := amp_herm H hH
  have hH'n : ‖H'‖ ≤ αH := by rw [hH'def, amplify_norm]; exact hHn'
  have hcol' : ‖W22.col L'‖ ≤ αB := by rw [hL'def, col_amp_norm]; exact hcol
  have hd : @instDecidableEqProd ι ι (Classical.decEq ι) (Classical.decEq ι) =
      (inferInstance : DecidableEq (ι × ι)) := Subsingleton.elim _ _
  constructor
  · intro δ hδ hαδ
    unfold RandomDimReduction.Channel.diamond
    refine iSup_le fun Y => iSup_le fun hY => ENNReal.ofReal_le_ofReal ?_
    have hstab : RandomDimReduction.Channel.stabilize (fun X => Phi δ H L X - evolution H L δ X) Y =
        Phi δ H' L' Y - exactStep H' L' δ Y := by
      change RandomDimReduction.Channel.stabilize (Phi δ H L) Y - RandomDimReduction.Channel.stabilize (exactStep H L δ) Y = _
      rw [stab_Phi δ hδ, stab_exact]
    rw [hstab]
    try rw [hd] at hY ⊢
    refine (step_error H' L' αH αB hH' hH'n hcol' hαH hαB.le δ hδ hαδ Y).trans ?_
    have hc : 0 ≤ 10 * (alphaTot αH αB * δ) ^ 2 := by positivity
    calc 10 * (alphaTot αH αB * δ) ^ 2 * traceNorm Y ≤ 10 * (alphaTot αH αB * δ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hY hc
      _ = _ := mul_one _
  · intro t J ht hJ hαδ
    unfold RandomDimReduction.Channel.diamond
    refine iSup_le fun Y => iSup_le fun hY => ENNReal.ofReal_le_ofReal ?_
    have hδ : 0 ≤ t / (J : ℝ) := by positivity
    have hstab : RandomDimReduction.Channel.stabilize (fun X => (Phi (t / J) H L)^[J] X - evolution H L t X) Y =
        (Phi (t / J) H' L')^[J] Y - exactStep H' L' t Y := by
      change RandomDimReduction.Channel.stabilize ((Phi (t / J) H L)^[J]) Y - RandomDimReduction.Channel.stabilize (exactStep H L t) Y = _
      rw [stabilize_iterate, stab_Phi (t / J) hδ, stab_exact]
    rw [hstab]
    try rw [hd] at hY ⊢
    refine (J_step H' L' αH αB hH' hH'n hcol' hαH hαB.le t J ht hJ hαδ Y).trans ?_
    have hc : 0 ≤ 10 * (alphaTot αH αB * t) ^ 2 / J := by positivity
    calc 10 * (alphaTot αH αB * t) ^ 2 / J * traceNorm Y ≤ 10 * (alphaTot αH αB * t) ^ 2 / J * 1 :=
          mul_le_mul_of_nonneg_left hY hc
      _ = _ := mul_one _
