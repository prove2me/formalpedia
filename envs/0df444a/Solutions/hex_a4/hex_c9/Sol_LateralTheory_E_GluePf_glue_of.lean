-- Prove2me | solution 1 for LateralTheory.E.GluePf.glue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:28.516163+00:00
-- url     : https://prove2.me/submissions/93fd2937-2041-4702-b755-d773589fb06b

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
import Theorems.hex_66.hex_e4.Thm_LateralTheory_E_GluePf_vanish_of_range
import Theorems.hex_f9.hex_d2.Thm_LateralTheory_E_GluePf_inj_fin
import Theorems.hex_be.hex_3c.Thm_LateralTheory_E_GluePf_surj_fin
import Theorems.hex_77.hex_95.Thm_LateralTheory_E_GluePf_hit_opens
import Theorems.hex_56.hex_0d.Thm_LateralTheory_E_GluePf_fin_cover
import Theorems.hex_13.hex_c2.Thm_LateralTheory_E_GluePf_rg_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf
namespace LateralTheory.E.GluePf
theorem _root_.solution : Glue := by
  intro hM H q i A _ _ hq Y _ _ g n hI hS
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    choose U u hu using hI x hx
    obtain ⟨k, f, hf⟩ := fin_cover (fun y => rg (u y) (hu y).1) (fun y => (hu y).2.2.1)
    refine inj_fin hM H q i n k (fun j => rg (u (f j)) (hu (f j)).1) (fun j => rg_closed (u (f j)) (hu (f j)).1 (hu (f j)).2.1) hf x ?_
    intro j
    have := (hu (f j)).1
    exact vanish_of_range (u (f j)) _ (by rw [Scheme.Opens.range_ι]; exact fun _ h => h) n x (hu (f j)).2.2.2
  · intro z
    choose U u hu using hS z
    obtain ⟨k, f, hf⟩ := fin_cover (fun y => rg (u y) (hu y).1) (fun y => (hu y).2.2.1)
    obtain ⟨x, hx⟩ := surj_fin hM H q i n (pullback.fst g (cpt A)) z k (fun j => rg (u (f j)) (hu (f j)).1)
      (fun j => rg_closed (u (f j)) (hu (f j)).1 (hu (f j)).2.1)
      (fun j => by have := (hu (f j)).1; exact hit_opens q i n g z (u (f j)) _ rfl (hu (f j)).2.2.2)
    refine ⟨x, ?_⟩
    rw [← sub_eq_zero]
    refine inj_fin hM H q i n k (fun j => pullback.fst g (cpt A) ⁻¹ᵁ rg (u (f j)) (hu (f j)).1)
      (fun j => (rg_closed (u (f j)) (hu (f j)).1 (hu (f j)).2.1).preimage (pullback.fst g (cpt A)).continuous) (fun p => hf _) _ ?_
    intro j
    rw [map_sub, hx j, sub_self]
end LateralTheory.E.GluePf
