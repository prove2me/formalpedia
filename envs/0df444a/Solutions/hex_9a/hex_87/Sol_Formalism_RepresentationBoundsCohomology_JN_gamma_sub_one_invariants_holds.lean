-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.gamma_sub_one_invariants_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:45:00.896405+00:00
-- url     : https://prove2.me/submissions/0e1c626a-ebfe-44dc-8fa5-b4af061d848f

import Definitions.hex_f2.hex_34.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneStatedForm
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Theorems.hex_6d.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_N1_gamma_sub_one_pi_invariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : GammaSubOneStatedForm := by
  intro O A A₀ _ _ _ _ _ S B Δ _ _ _ IB ι pr D _ _ _ _ W ρ κ _ b hs hP2 hρ hρN hb hγρ hcap x hxN hxinv
  have hX : S.X = S.π := by simp [HidaSetting.X, hs]
  have hγN : ∀ i, ∀ y ∈ W.N i, W.γ i y ∈ W.N i := by
    intro i y hy
    obtain ⟨y', hy', e⟩ := hP2 i y hy
    have : W.γ i y = y + S.X • y' := by rw [← e]; abel
    rw [this]
    exact (W.N i).add_mem hy ((W.N i).smul_mem _ hy')
  have key : ∀ i, ∃ x' : ↥(W.N i), (∀ d, ρ i d (x' : D) = x') ∧
      W.γ i (x i) - x i = IB.j B.X • (x' : D) := by
    intro i
    let ρN : Δ → ↥(W.N i) →+ ↥(W.N i) := fun d =>
      { toFun := fun y => ⟨ρ i d y, hρN i d y y.2⟩
        map_zero' := Subtype.ext (map_zero (ρ i d))
        map_add' := fun y z => Subtype.ext (map_add (ρ i d) _ _) }
    let γN : ↥(W.N i) →+ ↥(W.N i) :=
      { toFun := fun y => ⟨W.γ i y, hγN i y y.2⟩
        map_zero' := Subtype.ext (map_zero (W.γ i))
        map_add' := fun y z => Subtype.ext (map_add (W.γ i) _ _) }
    obtain ⟨x', hx'inv, hx'⟩ := gamma_sub_one_pi_invariants A Δ ↥(W.N i) κ (b i) ρN γN S.π (IB.j B.X)
      (fun d a y => Subtype.ext (hρ i d a y)) (fun d k => Subtype.ext (hb i d k))
      (fun d y => Subtype.ext (hγρ i d y))
      (fun y => by
        obtain ⟨y', hy', e⟩ := hP2 i y y.2
        exact ⟨⟨y', hy'⟩, Subtype.ext (by rw [← hX]; exact e)⟩)
      hcap ⟨x i, hxN i⟩ (fun d => Subtype.ext (hxinv i d))
    exact ⟨x', fun d => congrArg Subtype.val (hx'inv d), congrArg Subtype.val hx'⟩
  choose x' h1 h2 using key
  exact ⟨fun i => x' i, fun i => (x' i).2, h1, h2⟩
end Formalism.RepresentationBoundsCohomology.JN
