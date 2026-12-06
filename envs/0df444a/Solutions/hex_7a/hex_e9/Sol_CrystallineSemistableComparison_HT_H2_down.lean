-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.H2.down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:46:53.016721+00:00
-- url     : https://prove2.me/submissions/b87b0e78-0844-412b-80fb-5fe46ff829ca

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Theorems.hex_02.hex_f3.Thm_CrystallineSemistableComparison_HT_H2_co_hom
import Theorems.hex_30.hex_71.Thm_CrystallineSemistableComparison_HT_H2_comp_id
import Theorems.hex_c5.hex_73.Thm_CrystallineSemistableComparison_HT_pd_id
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext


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
namespace CrystallineSemistableComparison.HT.H2
theorem _root_.solution (hC : CoEx l K) (hR : HomRho l K) (hμ : HomMu l K) (hF : KForm) {m m' : ℕ} {L : Lv Y m} {L' : Lv Y m'}
    (h : LHom L L' (RingHom.id _) (fun _ => RingHom.id _) (RingHom.id _) 1) {M : Model l K} (hM : M.Sm) {r j : ℕ} (hr : r < m')
    (x : Y.Fam M r j) (w : HG (L.QB M) r j) (hw : L.Rho x w) : ∃ w', L'.Rho x w' ∧ coL L' M r j w' = coL L M r j w := by
  have h1 := hR h (𝟙 M.X) (Category.id_comp _) (pullM Y (𝟙 M.X) (Category.id_comp _)) (fun _ _ _ => rfl) r j x w hw
  have e : (fun n => (pdOm (pullM Y (𝟙 M.X) (Category.id_comp _) n) (RingHom.id _) (h.cris n) r).pull j (x n)) = x :=
    funext fun n => pd_id (pullM Y (𝟙 M.X) (Category.id_comp _) n) (h.cris n) (fun _ => rfl)
      (fun B₀ y => Category.comp_id (show Spec B₀ ⟶ M.X from y.1.2)) r j (x n)
  rw [e] at h1
  refine ⟨_, h1, funext fun a => AddMonoidHom.ext fun φ => ?_⟩
  rw [co_hom hC hμ h hM hM _ _ j hr, comp_id hF, one_pow, one_mul]; rfl
end CrystallineSemistableComparison.HT.H2
