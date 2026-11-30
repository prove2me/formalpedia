-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:00.835026+00:00
-- url     : https://prove2.me/submissions/c9890fb6-df28-44c4-8193-d69db515c708

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Theorems.hex_96.hex_4f.Thm_LateralTheory_CohomologicalPurity_Cl_unit_B
import Theorems.hex_60.hex_fc.Thm_LateralTheory_CohomologicalPurity_Cl_pull_pull
import Theorems.hex_bd.hex_66.Thm_LateralTheory_CohomologicalPurity_Cl_agree
import Theorems.hex_f7.hex_e3.Thm_LateralTheory_CohomologicalPurity_Cl_frame_eq
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
variable {d q : ℕ}
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (hTh : LeafThom) (hD : LeafDesc) (hV : LeafVan) (hVF : LeafVanF) (hO : LeafOff) (hG : LeafGen)
    (hC : LeafCmp) : LeafCl := by
  intro H d
  have hT : IsThom d (thom d) := @pick_spec _ ⟨fun _ _ _ _ _ _ => 0⟩ _ (hTh H d)
  have ex : ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) → ∃ c, Fund q P c := by
    intro q _ P hq
    choose F hF hx using fun x : {x : P.X // x ∉ P.U} => hG d P x.1 x.2
    obtain ⟨c, hc⟩ := (hD q P.U _ _ (hV H d q P hq d)).2 _ (fun a => (F a).pc hO (hF a)) (fun a => (F a).th q)
      (fun x h => ⟨⟨x, h⟩, hx _⟩) (fun a b y _ hy => agree hT hC hq (F a) (F b) (hF b) y hy)
    exact ⟨c, fun x h => ⟨F ⟨x, h⟩, hF _, hx _, hc _⟩⟩
  have et : ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) → ∀ c, Fund q P c → ∀ F : Frame P, Etale F.w →
      F.pl q c = F.th q := fun q _ P hq c hc F hF =>
    frame_eq hT hC hO hq hc F (hD q _ _ _ (hVF H d q P hq F hF d)).1
  have un : ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) → ∀ c c', Fund q P c → Fund q P c' → c = c' := by
    intro q _ P hq c c' hc hc'
    refine sub_eq_zero.1 ((hD q P.U _ _ (hV H d q P hq d)).1 _ fun x hx => ?_)
    obtain ⟨F, hF, hxF, e⟩ := hc x hx
    refine ⟨F.pc hO hF, hxF, ?_⟩
    rw [map_sub, sub_eq_zero]
    exact e.trans (et q P hq c' hc' F inferInstance).symm
  refine ⟨fun q P => pick (Fund q P), fun q _ => ⟨?_, ?_, ?_⟩⟩
  · intro P hq B _ I x hx w z h hw hc
    exact et q P hq _ (pick_spec (ex q P hq)) ⟨B, I, x, hx, w, z, h, hc⟩ hw
  · intro P' P φ hq
    have hq' : IsUnit (q : Γ(P'.X, ⊤)) := by simpa using hq.map φ.f.appTop.hom
    refine un q P' hq' _ _ (fun x hx => ?_) (pick_spec (ex q P' hq'))
    obtain ⟨F, hF, hxF⟩ := hG d P' x hx
    have hle : off F.B F.I ≤ (F.w ≫ φ.f) ⁻¹ᵁ P.U := fun a ha => by simpa using φ.le (F.h ha)
    refine ⟨F, hF, hxF, (pull_pull _ _ rfl _ _ _ _ _ hle _ _ _).trans ?_⟩
    exact frame_eq hT hC hO hq (pick_spec (ex q P hq))
      ⟨F.B, F.I, F.x, F.hx, F.w ≫ φ.f, F.z ≫ φ.g, hle, (F.cart.flip.paste_horiz φ.cart.flip).flip⟩
      (hD q _ _ _ (hVF H d q P' hq' F inferInstance d)).1
  · intro r hr P hq
    have : NeZero r := ⟨fun h => NeZero.ne q (zero_dvd_iff.1 (h ▸ hr))⟩
    have hr' : IsUnit (r : Γ(P.X, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hr) hq
    let c := pick (Fund q P)
    have hc0 : pull _ (dbl.inr (opn P.U)) (tw q d) (2 * d) c.1 = 0 := c.2
    let c' : Hs r (opn P.U) (2 * d) d := ⟨red q r _ _ _ c.1, by
      change pull _ (dbl.inr _) _ _ _ = 0
      rw [pull_red, hc0, map_zero]⟩
    refine congrArg Subtype.val (un r P hr' _ c' (pick_spec (ex r P hr')) fun x hx => ?_)
    obtain ⟨F, hF, hxF, e⟩ := pick_spec (ex q P hq) x hx
    refine ⟨F, hF, hxF, Subtype.ext ?_⟩
    rw [(hT q).2.2.2 r hr F.B F.I F.x F.hx (unit_B hq F.w), ← show _ = thom d q F.B F.I F.x F.hx from e]
    exact pull_red q r _ _ _ _
end LateralTheory.CohomologicalPurity.Cl
