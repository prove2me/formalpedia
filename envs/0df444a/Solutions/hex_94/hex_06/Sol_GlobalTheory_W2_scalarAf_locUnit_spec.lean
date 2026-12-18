-- Prove2me | solution 1 for GlobalTheory.W2.scalarAf_locUnit_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:45:17.167952+00:00
-- url     : https://prove2.me/submissions/f10f48e7-759c-44c3-98bb-415a3971c190

import Mathlib
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_EqOneOfHeckeEigNeBot
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InvMemLatMonoidOfMemAwaySupp
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_W2_mem_latMonoid_of_mem_KN
import Theorems.hex_e7.hex_7b.Thm_GlobalTheory_W2_scalarAf_mem_latMonoid
import Theorems.hex_52.hex_13.Thm_GlobalTheory_W2_scalarAf_mem_awayGrp
import Theorems.hex_2c.hex_ab.Thm_GlobalTheory_W2_eval_locUnit_same
import Theorems.hex_c8.hex_de.Thm_GlobalTheory_W2_eval_locUnit_of_ne
import Theorems.hex_65.hex_58.Thm_GlobalTheory_W2_isIntAf_of_scalarAf_mem
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_KSBijection_Comp_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.W2
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.HodgeCoh
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.HeckeCorr
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}
variable (L : Link D G)
namespace GlobalTheory.W2
theorem _root_.solution {S : Finset ℕ} {v : AwayP p} (hv : ∀ q ∈ S, q.Prime → (q : ℤ) ∉ v.1.asIdeal)
    {x : (v.1.adicCompletion ℚ)ˣ} (hx : (x : v.1.adicCompletion ℚ) ∈ v.1.adicCompletionIntegers ℚ)
    (hx' : ((x⁻¹ : (v.1.adicCompletion ℚ)ˣ) : v.1.adicCompletion ℚ) ∉ v.1.adicCompletionIntegers ℚ) (N : ℕ) :
    scalarAf G (locUnit v x) ∈ awayGrp G S ∧ scalarAf G (locUnit v x) ∈ latMonoid L ∧
      scalarAf G (locUnit v x) ∉ L.KN N := by
  refine ⟨scalarAf_mem_awayGrp fun w ⟨q, hq, hqp, hw⟩ => eval_locUnit_of_ne (fun (e : w = v) => hv q hq hqp (by rw [← e]; exact hw)) x,
    scalarAf_mem_latMonoid L fun w => ?_, fun hK => hx' ?_⟩
  · by_cases e : w = v
    · subst e; rwa [eval_locUnit_same]
    · rw [eval_locUnit_of_ne e]; exact one_mem _
  · have e : (scalarAf G (locUnit v x))⁻¹ = scalarAf G (locUnit v x⁻¹) :=
      Subtype.ext (Prod.ext (Units.ext rfl) (Units.ext rfl))
    have h := isIntAf_of_scalarAf_mem L (e ▸ mem_latMonoid_of_mem_KN L ((L.KN N).inv_mem hK)) v
    rwa [eval_locUnit_same] at h
end GlobalTheory.W2
