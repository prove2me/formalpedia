-- Prove2me | solution 1 for LateralTheory.E.LeafTwInjPf.LeafTwInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:44.673169+00:00
-- url     : https://prove2.me/submissions/19e6708a-0787-44a7-a06b-b27c5c47ee32

import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
import Theorems.hex_e9.hex_75.Thm_LateralTheory_E_LeafTwInjPf_aux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafTwSecPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwInjPf
namespace LateralTheory.E.LeafTwInjPf
theorem _root_.solution : LeafTwInj := by
  intro q _ B _ ζ k
  refine ⟨fun {X} x y h => ?_⟩
  by_cases hX : Nonempty X.unop.left
  · haveI : Nontrivial Γ(X.unop.left, ⊤) := by
      obtain ⟨p⟩ := hX
      exact RingHom.domain_nontrivial (X.unop.left.presheaf.germ ⊤ p trivial).hom
    have h0 : x • gen ζ k X.unop = y • gen ζ k X.unop := h
    have hxy : x = y := aux (A := Γ(X.unop.left, ⊤)) k _ x y h0
    subst hxy
    rw [Presheaf.equalizerSieve_self_eq_top]
    exact GrothendieckTopology.top_mem _ _
  · haveI : IsEmpty X.unop.left := not_nonempty_iff.1 hX
    rw [GrothendieckTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ bot_le ?_
    first
      | exact Scheme.bot_mem_grothendieckTopology _
      | exact bot_mem_grothendieckTopology _
      | exact AlgebraicGeometry.Scheme.bot_mem_grothendieckTopology (P := @Etale) _
end LateralTheory.E.LeafTwInjPf
