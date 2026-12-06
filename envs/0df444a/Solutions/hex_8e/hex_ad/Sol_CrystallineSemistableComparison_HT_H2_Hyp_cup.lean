-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.H2.Hyp.cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:32.134525+00:00
-- url     : https://prove2.me/submissions/c104d73b-3e9e-4527-b8b9-2792e4ddf5dc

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
import Theorems.hex_3a.hex_5e.Thm_CrystallineSemistableComparison_HT_H2_ACo_cup
import Theorems.hex_ab.hex_54.Thm_CrystallineSemistableComparison_P_cup_bilin
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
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
namespace CrystallineSemistableComparison.HT.H2.Hyp
theorem _root_.solution {r r' s i j : ℕ} (h : r + r' = s) {x : Y.Fam M r i} {y : Y.Fam M r' j} (hx : CB.Comp x) (hy : CB.Comp y)
    (hxy : CB.Comp (CB.cupS h x y)) {m m' : ℕ → ℕ} (b : ∀ a, Module.Basis (Fin (m a)) K (Hdg M.q a i))
    (b' : ∀ a, Module.Basis (Fin (m' a)) K (Hdg M.q a j)) (c : ℕ) (φ : Module.Dual K (Hdg M.q c (i + j))) :
    gam S (CB.cupS h x y) c φ = ∑ p : (Finset.HasAntidiagonal.antidiagonal c : Finset (ℕ × ℕ)), ∑ s, ∑ s',
      gam S x p.1.1 ((b p.1.1).coord s) * gam S y p.1.2 ((b' p.1.2).coord s') *
        kC K (φ (cupH M.q (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2) rfl (b p.1.1 s) (b' p.1.2 s'))) := by
  have h1 : r ≤ s := by omega
  have h2 : r' ≤ s := by omega
  obtain ⟨w, hw⟩ := H.rho hM h1 hx
  obtain ⟨w', hw'⟩ := H.rho hM h2 hy
  obtain ⟨β, hβ⟩ := CrystallineSemistableComparison.P.cup_bilin (grOkQ ((S s).QB M) h).pair (rfl : i + j = i + j)
  rw [H.gam_eq hM le_rfl hxy (H.mul.cup _ _ h _ _ _ _ hw hw'), H.gam_eq hM h1 hx hw, H.gam_eq hM h2 hy hw']
  have := (aCo H.co (S s) hM i (Nat.lt_succ_of_le h1)).cup (aCo H.co (S s) hM j (Nat.lt_succ_of_le h2))
    (aCo H.co (S s) hM (i + j) s.lt_succ_self) h (kC K) (S s).θ_K β (fun e y y' => cupH M.q e rfl y y')
    (fun e => H.form.bilin M.q e rfl) (fun e ha ha' y y' => (hβ _ _).trans (H.mul.cup_μ _ _ h e ha ha' y y')) b b' c φ w w'
  rw [hβ] at this
  exact this
end CrystallineSemistableComparison.HT.H2.Hyp
