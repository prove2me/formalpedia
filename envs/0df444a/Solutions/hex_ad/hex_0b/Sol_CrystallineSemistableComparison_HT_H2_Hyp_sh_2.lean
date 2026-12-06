-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.H2.Hyp.sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:12.364883+00:00
-- url     : https://prove2.me/submissions/38fbca77-9c99-47d2-92c3-886b818d2168

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Theorems.hex_44.hex_8c.Thm_CrystallineSemistableComparison_HT_H2_aCo
import Theorems.hex_63.hex_b4.Thm_CrystallineSemistableComparison_HT_H2_Hyp_gam_eq
import Theorems.hex_79.hex_be.Thm_CrystallineSemistableComparison_HT_H2_Hyp_rho
import Theorems.hex_c5.hex_13.Thm_CrystallineSemistableComparison_HT_H2_ACo_hom
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
variable (S : ∀ m, Lv Y (m + 1))
variable {S}
open CrystallineSemistableComparison.HT.H2.Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM
set_option maxHeartbeats 1600000
namespace CrystallineSemistableComparison.HT.H2.Hyp
theorem _root_.solution {r r' j : ℕ} (k : ℕ) (h : r + k = r') {x : Y.Fam M r j} (hx : CB.Comp x) (hs : CB.Comp (CB.shS k h x)) (a : ℕ) :
    gam S (CB.shS k h x) a = gam S x a := by
  have hr : r ≤ r' := by omega
  obtain ⟨w, hw⟩ := H.rho hM hr hx
  rw [H.gam_eq hM le_rfl hs (H.mul.sh _ _ k h _ _ hw), H.gam_eq hM hr hx hw]
  refine AddMonoidHom.ext fun φ => ?_
  have := (aCo H.co (S r') hM j (Nat.lt_succ_of_le hr)).hom (aCo H.co (S r') hM j r'.lt_succ_self) hr (sB := RingHom.id _)
    (RingHom.id _) (fun _ => rfl) (fun _ => rfl) (shG ((S r').QB M) (S r').tB_mem k h j) (fun _ => LinearMap.id) (fun _ => 1)
    (fun a ha y => (H.mul.sh_μ _ _ k h a ha y).trans (one_smul _ _).symm) w a φ
  rw [map_one, one_mul] at this
  exact this
end CrystallineSemistableComparison.HT.H2.Hyp
