-- Prove2me | solution 1 for GlobalTheory.TorsLL.relIndex_Gj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:55.390017+00:00
-- url     : https://prove2.me/submissions/6e17ba61-5156-413a-83a5-b3373df6db7e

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
import Theorems.hex_98.hex_cd.Thm_GlobalTheory_TorsLL_Gj_anti
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_TorsLL_deg_Ks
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
variable {l : ℕ} [Fact l.Prime]
theorem solution (K : FinExt l) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (Gj K j).relIndex (Gj K i) = l ^ (j - i) := by
  have h := Subgroup.relIndex_mul_index (Gj_anti K hij)
  obtain ⟨h1, h2⟩ := deg_Ks K hi hij
  rw [Gj, Gj, ← IntermediateField.finrank_eq_fixingSubgroup_index,
    ← IntermediateField.finrank_eq_fixingSubgroup_index, h1] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h2) h
