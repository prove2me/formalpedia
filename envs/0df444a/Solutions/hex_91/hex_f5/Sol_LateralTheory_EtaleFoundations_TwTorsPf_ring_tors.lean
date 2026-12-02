-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwTorsPf.ring_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:47.273532+00:00
-- url     : https://prove2.me/submissions/7ab50376-f2b1-4419-89be-ff0ed5caa549

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_c2.hex_0c.Def_Development_EtaleCohomology_TateTwists_TwTorsPfR
import Theorems.hex_68.hex_76.Thm_LateralTheory_EtaleFoundations_TwTorsPf_field_tors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwTorsPf
namespace LateralTheory.EtaleFoundations.TwTorsPf
theorem _root_.solution {q : ℕ} [NeZero q] (i : ℤ) {A : Type} [CommRing A] [Nontrivial A] (ζ : Prim q A) (c : ℕ)
    (h : c • (Submodule.Quotient.mk (Finsupp.single ζ 1) : (Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A) = 0) :
    q ∣ c := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  let f : A →+* A ⧸ m := Ideal.Quotient.mk m
  have h2 := congrArg (Submodule.mapQ _ _ (Finsupp.lmapDomain (ULift.{1} (ZMod q)) (ULift.{1} (ZMod q)) (Prim.map f))
    (twRel_le q i f)) h
  rw [map_nsmul, map_zero, Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h2
  exact field_tors i (ζ.map f) c h2
end LateralTheory.EtaleFoundations.TwTorsPf
