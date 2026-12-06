-- Prove2me | solution 1 for GlobalTheory.WildUnipotent.eq_one_of_wild
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:57.939552+00:00
-- url     : https://prove2.me/submissions/9f05dbac-b0ed-4ba5-b739-1151737ca1f8

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModL
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstant
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
import Theorems.hex_f9.hex_87.Thm_GlobalTheory_WildKill_mem_of_wild
import Theorems.hex_3f.hex_dd.Thm_GlobalTheory_WildUnipotent_exists_pow_sub_one_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildUnipotent
theorem solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) {l : ℕ} (hl : l.Prime) (hA : ¬ A.valuation (l : Ω) < 1)
    {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O] [IsTopologicalRing O]
    (had : IsAdic (IsLocalRing.maximalIdeal O)) (hlO : (l : O) ∈ IsLocalRing.maximalIdeal O)
    {n : ℕ} (r : G E Ω →* GL (Fin n) O)
    (hr : Continuous (fun g => ((r g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O)))
    (σ : G E Ω) (hσ : ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1)
    (hc : ((r σ : GL (Fin n) O) : Matrix (Fin n) (Fin n) O).charpoly = (Polynomial.X - 1) ^ n) : r σ = 1 := by
  have key : ∀ M : ℕ, ∀ a b, (((r σ : GL (Fin n) O) : Matrix (Fin n) (Fin n) O) - 1) a b ∈
      IsLocalRing.maximalIdeal O ^ M := by
    intro M
    let q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ M)
    let H : Subgroup (G E Ω) := ((Matrix.GeneralLinearGroup.map q).comp r).ker
    have hH : ∀ g, g ∈ H ↔ ∀ a b, (((r g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O) - 1) a b ∈
        IsLocalRing.maximalIdeal O ^ M := by
      intro g
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall_congr' fun a => forall_congr' fun b => ?_
      rw [Matrix.sub_apply, ← Ideal.Quotient.eq]
      have e : Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ M) ((1 : Matrix (Fin n) (Fin n) O) a b) =
          (1 : Matrix (Fin n) (Fin n) (O ⧸ IsLocalRing.maximalIdeal O ^ M)) a b := by
        by_cases h : a = b <;> simp [Matrix.one_apply, h]
      rw [e]
      rfl
    have ho : IsOpen (H : Set (G E Ω)) := by
      have e : (H : Set (G E Ω)) = ⋂ a, ⋂ b,
          (fun g => (((r g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O) - 1) a b) ⁻¹'
            ((IsLocalRing.maximalIdeal O ^ M : Ideal O) : Set O) := by
        ext g
        simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
        exact hH g
      rw [e]
      refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
      exact ((isAdic_iff.1 had).1 M).preimage ((hr.sub continuous_const).matrix_elem a b)
    refine (hH σ).1 (GlobalTheory.WildKill.mem_of_wild A H ho σ (l ^ (n + M)) ?_ hσ ?_)
    · have h1 : A.valuation (l : Ω) = 1 :=
        le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A l)) (not_lt.mp hA)
      rw [Nat.cast_pow, map_pow, h1, one_pow]
      exact lt_irrefl _
    · rw [hH]
      intro a b
      obtain ⟨c, hc'⟩ := exists_pow_sub_one_eq hl _ hc M
      rw [map_pow, Units.val_pow_eq_pow_val, hc', Matrix.smul_apply, smul_eq_mul, pow_succ, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hlO M)
  rw [Units.ext_iff, Units.val_one, ← sub_eq_zero]
  ext a b
  have h2 := Ideal.mem_iInf.2 fun M => key M a b
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top] at h2
  simpa using h2
