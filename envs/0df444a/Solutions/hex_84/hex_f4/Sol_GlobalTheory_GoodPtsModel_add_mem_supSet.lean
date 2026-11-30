-- Prove2me | solution 1 for GlobalTheory.GoodPtsModel.add_mem_supSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:00:36.065582+00:00
-- url     : https://prove2.me/submissions/c5f00365-18d1-428a-9969-756844c137c6

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_GoodPtsModel_bddAll_add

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
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}
namespace GlobalTheory.GoodPtsModel
theorem _root_.solution {W : Submodule c.F (Rul Xo c)} {f g : Rul Xo c}
    (hf : f ∈ supSet Xo c la W) (hg : g ∈ supSet Xo c la W) : f + g ∈ supSet Xo c la W := by
  obtain ⟨hfW, hfb⟩ := hf
  obtain ⟨hgW, hgb⟩ := hg
  show f + g ∈ W ∧ BddAll Xo c la 1 (f + g)
  exact ⟨W.add_mem hfW hgW, bddAll_add hfb hgb⟩
end GlobalTheory.GoodPtsModel
