-- Prove2me | solution 1 for GlobalTheory.ShFam.Horiz.mem_comp_of_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:39:50.340754+00:00
-- url     : https://prove2.me/submissions/f4cd1b71-c913-4a22-8dd1-2c0ab7ece0f8

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_18.hex_1b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NoBase
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosed
import Theorems.hex_04.hex_a2.Thm_GlobalTheory_ShFam_Horiz_y0_specializes
import Theorems.hex_af.hex_4a.Thm_Formalism_L2_Pj_CompSplitPfD_cspD_comp_disj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
namespace GlobalTheory.ShFam.Horiz
theorem _root_.solution (C : FlagCpt Z e) {w w' : C.Y.X} {ξ ξ' : Xo.XF c} (h : C.π w = Z.jQ ξ) (h' : C.π w' = Z.jQ ξ')
    (W : Comp Xo c) (hξ : ξ ∈ W.1) : ξ' ∈ W.1 := by
  letI := (constF e C.Y).toAlgebra
  let s₀ : Sp C.Y.Fn := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C.Y.Fn)
  let w₀ := GlobalTheory.AllWt.ptF C.y0 s₀
  let W₀ : Comp Xo c := ⟨irreducibleComponent w₀, irreducibleComponent_mem_irreducibleComponents w₀⟩
  have hc : IsClosed W₀.1 := isClosed_of_mem_irreducibleComponents _ W₀.2
  have h0 : w₀ ∈ W₀.1 := mem_irreducibleComponent
  have h1 : ξ ∈ W₀.1 := (y0_specializes C s₀ h).mem_closed hc h0
  have h2 : ξ' ∈ W₀.1 := (y0_specializes C s₀ h').mem_closed hc h0
  by_cases hne : W₀ = W
  · rw [← hne]; exact h2
  · exact absurd hξ (Set.disjoint_left.1 (CompSplitPfD.cspD_comp_disj Xo c W₀ W hne) h1)
end GlobalTheory.ShFam.Horiz
