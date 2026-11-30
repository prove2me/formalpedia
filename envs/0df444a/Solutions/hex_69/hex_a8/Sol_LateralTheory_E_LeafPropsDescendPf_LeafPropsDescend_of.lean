-- Prove2me | solution 1 for LateralTheory.E.LeafPropsDescendPf.LeafPropsDescend_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:47.333773+00:00
-- url     : https://prove2.me/submissions/0fc0cf48-e1c5-4cea-8a93-ee7b9db9dff8

import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendChainPf
import Definitions.hex_42.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPropsDescendPf
namespace LateralTheory.E.LeafPropsDescendPf
theorem _root_.solution (hS : LeafSpreadOne) (hB : LeafBaseChangePre) : LeafPropsDescend := by
  intro k _ Ω _ _ R hR C0 C1 C2 c0 γ1 γ2 hc0 h1 h2 D0 D1 D2 q d1 d2 v0 v1 v2 hpre
  obtain ⟨f0, f1, f2, p0, p1, p2, -, -⟩ := id hpre
  obtain ⟨S0, hS0, fS0, H0⟩ := hS k Ω R hR c0 q v0 f0 hc0.2.1 hc0.2.2 p0
  obtain ⟨S1, hS1, quaternionDoubleCosetIndicator, H1⟩ := hS k Ω R hR (γ1 ≫ c0) (d1 ≫ q) v1 f1 h1.2.1 h1.2.2 p1
  obtain ⟨S2, hS2, fS2, H2⟩ := hS k Ω R hR (γ2 ≫ γ1 ≫ c0) (d2 ≫ d1 ≫ q) v2 f2 h2.2.1 h2.2.2 p2
  have l0 : S0 ≤ S0 ⊔ S1 ⊔ S2 := le_sup_left.trans le_sup_left
  have l1 : S1 ≤ S0 ⊔ S1 ⊔ S2 := le_sup_right.trans le_sup_left
  have l2 : S2 ≤ S0 ⊔ S1 ⊔ S2 := le_sup_right
  have hRR : R ≤ S0 ⊔ S1 ⊔ S2 := hS0.trans l0
  obtain ⟨E0, E1, E2, q', e1, e2, w0, w1, w2, r0, r1, r2, ⟨P0, P1, P2, c1, c2⟩, Q0, Q1, Q2⟩ :=
    hB k Ω R _ hRR c0 γ1 γ2 q d1 d2 v0 v1 v2 hpre
  obtain ⟨pr0, sm0⟩ := H0 _ l0 hRR E0 q' r0 Q0
  obtain ⟨pr1, sm1⟩ := H1 _ l1 hRR E1 (e1 ≫ q') r1 Q1
  obtain ⟨pr2, sm2⟩ := H2 _ l2 hRR E2 (e2 ≫ e1 ≫ q') r2 Q2
  exact ⟨_, (fS0.sup quaternionDoubleCosetIndicator).sup fS2, E0, E1, E2, q', e1, e2, w0, w1, w2,
    pr0, sm0, pr1, sm1, pr2, sm2, P0, P1, P2, c1, c2⟩
end LateralTheory.E.LeafPropsDescendPf
