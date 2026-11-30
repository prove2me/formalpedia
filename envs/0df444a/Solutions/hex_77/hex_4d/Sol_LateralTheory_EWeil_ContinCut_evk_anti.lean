-- Prove2me | solution 1 for LateralTheory.EWeil.ContinCut.evk_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:36.697988+00:00
-- url     : https://prove2.me/submissions/d3b34906-173b-492d-a2ff-2ad14daae36b

import Definitions.hex_5a.hex_0a.Def_Development_EtaleCohomology_WeilConjectures_CurveCut
import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
import Theorems.hex_2f.hex_c8.Thm_LateralTheory_EWeil_ContinCut_evk_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.ContinCut
universe u v
namespace LateralTheory.EWeil.ContinCut
theorem _root_.solution (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) : Antitone fun k => LinearMap.ker (evk l E n i k) := by
  intro a b hab x hx
  simp only [LinearMap.mem_ker, evk_apply] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact hx
  | succ d ih =>
    apply ih (Nat.le_add_right _ _)
    have h2 : red (l ^ (a + d + 1)) (l ^ (a + d)) E n i (x.1 (a + d + 1)) = x.1 (a + d) := x.2 (a + d)
    have h3 : (x.1 (a + d + 1) : Ht (l ^ (a + d + 1)) E n i) = 0 := hx
    rw [← h2, h3]; exact map_zero (red (l ^ (a + d + 1)) (l ^ (a + d)) E n i)
end LateralTheory.EWeil.ContinCut
