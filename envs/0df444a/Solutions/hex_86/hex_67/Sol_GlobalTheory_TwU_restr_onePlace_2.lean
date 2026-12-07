-- Prove2me | solution 2 for GlobalTheory.TwU.restr_onePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:16:41.705861+00:00
-- url     : https://prove2.me/submissions/bd1daa35-2608-4fc0-92a2-e237f6b6f4bf

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_a3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstCoordZA
import Theorems.hex_ea.hex_12.Thm_GlobalTheory_TwU_inE_inj
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_TwU_resV_ThZA
import Theorems.hex_a5.hex_1c.Thm_GlobalTheory_TwU_resV_phAt
import Theorems.hex_8d.hex_16.Thm_Formalism_L2_KerInert_Loc_resV_expS
import Theorems.hex_d4.hex_61.Thm_Formalism_L2_KerInert_Loc_resV_inParam
import Theorems.hex_3f.hex_3f.Thm_Formalism_L2_KerInert_Loc_resV_map
import Theorems.hex_e9.hex_6d.Thm_Formalism_L2_KerInert_Loc_resV_mul
import Theorems.hex_49.hex_cb.Thm_Formalism_L2_KerInert_Loc_resV_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits Classical Formalism.L2.KerInert.Loc
namespace GlobalTheory.TwU
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p)) (j : ℕ) (v : X.Pl)
    (U : MvPowerSeries (X.EA j ⊕ X.EA j) (K0 p)), MvPowerSeries.constantCoeff be = 0 → IntS p (inParam p U) →
    IntS p (inParam p (resV (inE X j v) U)) ∧
      resV (fun z : Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) => (⟨v, z⟩ : X.ZA j))
        (X.ThZA (K0 p) j (expS p (-phAt X be j v) * U)) = thOne (X.om v) be (resV (inE X j v) U) := by
  intro p _ X be j v U _ hU
  have hE := inE_inj X j v
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := hU
    exact ⟨resV (inE X j v) g, by rw [← resV_inParam hE, hg, resV_map]⟩
  · rw [resV_ThZA, resV_mul hE, resV_expS hE, resV_neg, resV_phAt]
    rfl
end GlobalTheory.TwU
