-- Prove2me | solution 1 for GlobalTheory.CutAtGood.series_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:14:35.387618+00:00
-- url     : https://prove2.me/submissions/4e767bab-93f5-4589-8277-24015772e316

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePartitionsPermStatement
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeLocus
import Theorems.hex_91.hex_c8.Thm_GlobalTheory_CutAtGood_atPlace_sum
import Theorems.hex_50.hex_35.Thm_GlobalTheory_CutAtGood_atPlace_one
import Theorems.hex_29.hex_b7.Thm_GlobalTheory_CutAtGood_onMt_one
import Theorems.hex_f9.hex_5b.Thm_GlobalTheory_CutAtGood_onMt_sum
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open Polynomial
open GlobalTheory GlobalTheory.CutAtGood
variable {D : D7}
local notation "CZ" => Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))
namespace GlobalTheory.CutAtGood
theorem _root_.solution (hSer : GlobalTheory.TypeLeaf.SerLoc D) (i : D.nd.Loc) (σ' : D.ntypes.Par)
    (F : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) (hF : F ∈ D.ntypes.MtPar (D.nd.mu i) (D.nd.j i) σ')
    (k : Fin 2) (v : D.nd.PlG k) :
    D.ntypes.onMt (D.nd.mu i) (D.nd.j i)
      (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k (D.ntypes.labPar k σ' v))) F = F := by
  classical
  obtain ⟨S, -, hsum⟩ := D.ntypes.eSer_sum k
  have h1 : D.ntypes.onMt (D.nd.mu i) (D.nd.j i) (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v 1) F = F := by
    rw [atPlace_one, onMt_one]
    rfl
  rw [← hsum, atPlace_sum, onMt_sum D _ _ S _ (fun f _ => eSer_mem k v f), LinearMap.sum_apply] at h1
  have hz : ∀ f, f ≠ D.ntypes.labPar k σ' v →
      D.ntypes.onMt (D.nd.mu i) (D.nd.j i) (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F = 0 := by
    intro f hf
    by_contra hne
    exact hf (hSer i σ' k v f F hF hne)
  by_cases hm : D.ntypes.labPar k σ' v ∈ S
  · rw [Finset.sum_eq_single_of_mem _ hm (fun f _ hf => hz f hf)] at h1
    exact h1
  · rw [Finset.sum_eq_zero (fun f hf => hz f (fun h => hm (h ▸ hf)))] at h1
    rw [← h1, map_zero]
end GlobalTheory.CutAtGood
