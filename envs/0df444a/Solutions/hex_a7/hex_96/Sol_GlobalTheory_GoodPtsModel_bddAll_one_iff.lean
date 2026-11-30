-- Prove2me | solution 1 for GlobalTheory.GoodPtsModel.bddAll_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:09:33.023834+00:00
-- url     : https://prove2.me/submissions/085ada68-47aa-4371-9934-b3e34d3c39fe

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Theorems.hex_f8.hex_bd.Thm_GlobalTheory_GoodPtsModel_evI_one
import Theorems.hex_c2.hex_f1.Thm_GlobalTheory_GoodPtsModel_inV_io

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
theorem _root_.solution (hne : IntFrNe Xo c (fun _ _ y => y.IsAlg)) {κ : c.F} (hκ : κ ≠ 0) :
    BddAll Xo c la κ 1 ↔ 0 ≤ vLa la κ := by
  constructor
  · intro h
    obtain ⟨T, io, e, ho, y, hy⟩ := hne la
    have h1 := h T io e ho y hy
    rw [evI_one, mul_one] at h1
    exact (inV_io ho hκ).mp h1
  · intro h T io e ho y _
    rw [evI_one, mul_one]
    exact (inV_io ho hκ).mpr h
end GlobalTheory.GoodPtsModel
