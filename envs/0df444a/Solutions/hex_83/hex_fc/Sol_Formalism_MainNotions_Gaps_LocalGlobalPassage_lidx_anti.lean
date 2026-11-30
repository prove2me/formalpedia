-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.lidx_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:55.027419+00:00
-- url     : https://prove2.me/submissions/4b606832-1fc6-41db-92bb-65ee3370c801

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_78.hex_e6.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isLatIn_cut
import Theorems.hex_fd.hex_f1.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_sc_inv
import Theorems.hex_35.hex_06.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_anti_right
import Theorems.hex_3a.hex_a9.Thm_Formalism_EigenvalueLevelCeiling_idxRules_fin
import Theorems.hex_76.hex_bd.Thm_Formalism_EigenvalueLevelCeiling_idxRules_le_locS
import Theorems.hex_bc.hex_9f.Thm_Formalism_EigenvalueLevelCeiling_idxRules_lidx_of_le
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling Formalism.DivisionValues
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (mem_sc_inv isLatIn_cut qlen_anti_right)
variable {R K V : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (p : Ideal R) [p.IsPrime] (W : Submodule K V) {A B' B : Submodule R V} (hA : A.FG)
    (hAW : Submodule.span K (A : Set V) = W) (hB'W : Submodule.span K (B' : Set V) = W) (hB'A : B' ≤ A) (hB : B' ≤ B) :
    lidx p A B ≤ lidx p A B' := by
  rw [idxRules_lidx_of_le p hB'A]
  have h1 : lidx p A B ≤ (locLen p A (A ⊓ B) : ℤ) := by
    unfold lidx
    have : (0 : ℤ) ≤ (locLen p B (A ⊓ B) : ℤ) := Int.natCast_nonneg _
    linarith
  refine h1.trans ?_
  have hfin := idxRules_fin p A B' hA (idxRules_le_locS hAW hB'W)
  have hle : localization₂ p B' ≤ localization₂ p (A ⊓ B) := Formalism.HermitianLatticesTheory.locBasic_locS_mono _ (le_inf hB'A hB)
  have := qlen_anti_right (localization₂ p A) hle
  unfold locLen
  exact_mod_cast ENat.toNat_le_toNat this hfin
end Formalism.MainNotions.Gaps.LocalGlobalPassage
