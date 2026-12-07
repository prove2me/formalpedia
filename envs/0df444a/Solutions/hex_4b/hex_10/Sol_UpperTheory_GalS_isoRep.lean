-- Prove2me | solution 1 for UpperTheory.GalS.isoRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:17.650852+00:00
-- url     : https://prove2.me/submissions/65248fc9-1f46-4eaf-a664-e19e84696c48

import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_2e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepTwist
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
import Definitions.hex_34.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepMultisetJumps
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Theorems.hex_dd.hex_cc.Thm_UpperTheory_GalS_goodR_iso
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6b.hex_6a.Thm_UpperTheory_GalS_nc_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.GalIsoBC GlobalTheory.HalfTwist
namespace UpperTheory.GalS
theorem _root_.solution : ∀ D : D7, SumRepresentations.tie0 D → UpperTheory.GalS.AutomorphicGaloisAdmissible D.nd D.naut → UpperTheory.GalS.IsoRepB D := by
  intro D h0 h2 i P Pa hB
  obtain ⟨ρ, hc, hs, hw, hl⟩ := UpperTheory.GalS.goodR_iso D h0 h2 i P Pa hB
  refine ⟨ρ, hc, hs, hw, fun w hw' hn => ?_⟩
  obtain ⟨d, r, j⟩ := hl w hw' ((UpperTheory.GalS.nc_tw _ _).2 hn)
  refine ⟨d, r, fun τ hτ => ?_⟩
  apply Multiset.map_injective (f := fun n : ℤ => (n : ℂ)) Int.cast_injective
  rw [j τ hτ, D.naut.locAut_hodgeTateWeightsLevelZero_def i τ]
end UpperTheory.GalS
