-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LCycleCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:01.998634+00:00
-- url     : https://prove2.me/submissions/29bde053-c2db-4358-b0e2-b7407a417bc9

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_06.hex_00.Def_Development_EtaleCohomology_EtaleTrace_LCycleCut
import Theorems.hex_39.hex_d3.Thm_LateralTheory_EtaleTrace_LCycleCut_pb_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LCycleCut
namespace LateralTheory.EtaleTrace.LCycleCut
theorem _root_.solution (_h1 : LDbl) (_h2 : LExc) (_h3 : LDisj) (_h4 : LSemi) (_h5 : LSupp) (hT : LThom) (_h7 : LUnit) (hU : LUntwist)
    (hN : LNat) (hK : LKill) (_h11 : LPts) (hA : LAdd) (hS : LSpan) (hG : LGeom) : LCycle := by
  intro B l _ k _ _ hl
  obtain ⟨τ₀, h₀⟩ := hT B l k hl
  obtain ⟨τ, hτ⟩ := hU B l k hl τ₀ h₀
  let δ : Fam l k := fun d _ p => cyc τ d (pullback.fst p p ≫ p) (off (pullback.diagonal p))
  have hcl : ∀ (d : ℕ) {X : Scheme.{0}} (p : X ⟶ S k), SP d p → ∀ y : Pt p, δ.cl d y = cyc τ d p (off y.1) := by
    intro d X p hp y
    obtain ⟨hd, hy, -⟩ := hG k d p hp
    exact hN l k τ hτ d 0 d p y.1 _ _ (hy y).1 hd _ y.1 (by rw [pullback.lift_fst_assoc, Category.id_comp]) ((hy y).2 _)
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro d X p hp m β
    have h := hK B l k hl τ hτ d d _ _ (hG k d p hp).1 m (pb l (pullback.fst p p) m β - pb l (pullback.snd p p) m β)
      (by rw [map_sub, pb_comp, pb_comp, pullback.diagonal_fst, pullback.diagonal_snd, sub_self])
    rw [map_sub, sub_eq_zero] at h
    exact h
  · intro d Y X q p hq hp c a hc ha he s hs
    obtain ⟨hd, -, hE⟩ := hG k d p hp
    obtain ⟨hE1, hE2⟩ := hE q hq c a hc he (hc.trans ha.symm)
    have h1 : δ.corr d c a hc ha = cyc τ d q (off (equalizer.ι c a)) :=
      hN l k τ hτ d 0 d q _ _ _ hE1 hd _ _ (by rw [pullback.lift_fst_assoc, hc]) hE2
    rw [h1, hA B l k τ hτ d q _ hE1 s fun y => (hs y).trans
      ⟨fun h => ⟨equalizer.lift y.1 h, equalizer.lift_ι _ _⟩, fun ⟨t, ht⟩ => by
        rw [← ht, Category.assoc, Category.assoc, equalizer.condition]⟩]
    exact Finset.sum_congr rfl fun y _ => (hcl d q hq y).symm
  · intro d X p hp y U hU' z hz
    have hy := ((hG k d p hp).2.1 y).1
    have : U = off y.1 := by
      ext1
      change (U : Set X) = interior _
      rw [← hU', U.isOpen.interior_eq]
    subst this
    rw [hcl d p hp y]
    exact hS B l k τ hτ d p y hy z hz
end LateralTheory.EtaleTrace.LCycleCut
