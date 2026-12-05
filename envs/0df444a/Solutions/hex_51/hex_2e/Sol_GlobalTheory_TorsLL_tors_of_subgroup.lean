-- Prove2me | solution 1 for GlobalTheory.TorsLL.tors_of_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:35.428736+00:00
-- url     : https://prove2.me/submissions/df07dd7f-40ce-4eb4-a1e7-09a2cda577d9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_43.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSmulCocycleEqCoboundary
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationallyStatement
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentDevissageCommRing
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHyp
import Theorems.hex_b9.hex_8d.Thm_GlobalTheory_index_smul_cocycle_eq_coboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.TorsLL
theorem solution {R Γ X : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [AddCommGroup X]
    [Module R X] [TopologicalSpace X] (G H : Subgroup Γ) (hHG : H ≤ G) (ρ : Representation R G X)
    (ρ' : Representation R H X) (hρ : ∀ g : H, ρ' g = ρ (Subgroup.inclusion hHG g)) (l v c : ℕ)
    (hl : l ≠ 0) (hidx : H.relIndex G = l ^ v) (hT : TorsKilledBy ρ' (l : R) ((l : R) ^ c)) :
    TorsKilledBy ρ (l : R) ((l : R) ^ (v + c)) := by
  rintro f ⟨hfc, hf⟩ ⟨k, x, hx⟩
  have hcont : Continuous (Subgroup.inclusion hHG) :=
    Continuous.subtype_mk continuous_subtype_val _
  obtain ⟨y, hy⟩ := hT (fun g => f (Subgroup.inclusion hHG g))
    ⟨hfc.comp hcont, fun g g' => by simp only [map_mul, hf, hρ]⟩
    ⟨k, x, fun g => by rw [hρ, ← hx]; rfl⟩
  have : (H.subgroupOf G).FiniteIndex := ⟨by
    change H.relIndex G ≠ 0
    rw [hidx]; exact pow_ne_zero _ hl⟩
  obtain ⟨z, hz⟩ := GlobalTheory.index_smul_cocycle_eq_coboundary R G X ρ (H.subgroupOf G) ((l : R) ^ c • f)
    (fun g g' => by simp only [Pi.smul_apply, hf, smul_add, map_smul])
    ⟨y, fun g hg => by
      have := hy ⟨g.1, hg⟩
      rw [hρ] at this
      exact this⟩
  refine ⟨z, fun g => ?_⟩
  rw [← hz g]
  change _ = H.relIndex G • _
  rw [hidx, ← Nat.cast_smul_eq_nsmul R, Pi.smul_apply, Pi.smul_apply, smul_smul, pow_add, Nat.cast_pow]
