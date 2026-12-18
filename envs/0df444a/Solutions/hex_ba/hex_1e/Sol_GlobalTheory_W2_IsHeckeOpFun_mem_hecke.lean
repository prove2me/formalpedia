-- Prove2me | solution 1 for GlobalTheory.W2.IsHeckeOpFun.mem_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:38:13.49957+00:00
-- url     : https://prove2.me/submissions/53337263-92ec-471b-b198-118faf14f970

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_31.hex_8a.Thm_GlobalTheory_ConeSq_smul_mem
import Theorems.hex_ef.hex_3a.Thm_GlobalTheory_ConeSq_sum_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G) {gb : GBase D.toG ℂ} {N : ℕ}
variable {L}
namespace GlobalTheory.W2
namespace IsHeckeOpFun
theorem _root_.solution {X : GenModel gb N} {k : ℕ} {f : G.GAf → ℂ} {a b : ℕ}
    {T : Module.End ℂ (hodgeH (zs X k) a b)} (H : IsHeckeOpFun L X k f a b T) : f ∈ Formalism.UG.Hecke ℂ (L.KN N) := by
  obtain ⟨J, s, h, c, -, -, rfl, -⟩ := H
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Formalism.UG.Final.DosetIndMem _ _ _ _)
end IsHeckeOpFun
end GlobalTheory.W2
