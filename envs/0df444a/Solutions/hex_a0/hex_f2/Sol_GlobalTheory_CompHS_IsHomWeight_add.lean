-- Prove2me | solution 1 for GlobalTheory.CompHS.IsHomWeight.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:25:41.403213+00:00
-- url     : https://prove2.me/submissions/b1ce28de-cc47-4850-b962-8f72a5c978a9

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_3b.hex_45.Thm_GlobalTheory_CompHS_mem_flagIdx
import Theorems.hex_d1.hex_58.Thm_GlobalTheory_CompHS_exists_frameAt
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_CompHS_genNorm_add
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts
open GlobalTheory.AllWt (secZ exOf wtOf lieFacZ modelWt homN)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag kap)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {r : ℕ}
variable {X : FlagCover Y} {Z : Comp Xo c} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))
  (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
variable {U} {σ : c.F →+* ℂ} {la a b : AllWt.Weight Dw}
variable {M x} {y : CxPts M.str σ}
open GlobalTheory.CompHS.IsHomWeight
variable {φ φ' : Weight M.str σ (Lmod M la)}
namespace GlobalTheory.CompHS.IsHomWeight
theorem _root_.solution (hU : IsUnf (U (goodOf c σ))) {s : AllWt.Weight Dw} (e : a + b = s) {φa : Weight M.str σ (Lmod M a)}
    {φb : Weight M.str σ (Lmod M b)} {φs : Weight M.str σ (Lmod M s)} (ha : IsHomWeight M U x a φa)
    (hb : IsHomWeight M U x b φb) (hs : IsHomWeight M U x s φs) (hy : y ∈ ptsIn M.str σ M.off) {j : X.F.J}
    (hj : ⊤ ≤ (y.1 ≫ toFlag M) ⁻¹ᵁ X.F.U j) :
    φs.φ (flagIdx M s j) y = φa.φ (flagIdx M a j) y + φb.φ (flagIdx M b j) y := by
  subst e
  obtain ⟨k, w, t, ht⟩ := exists_frameAt (la := a) hU hy (mem_flagIdx.2 hj)
  refine neg_injective (Real.exp_injective ?_)
  rw [neg_add, Real.exp_add, ha y hy j k w t ht, hb y hy j k w t ht, hs y hy j k w t ht, genNorm_add, mul_pow]
end GlobalTheory.CompHS.IsHomWeight
