-- Prove2me | solution 1 for GlobalTheory.SW.DblPoint.neg_of_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:43:42.859936+00:00
-- url     : https://prove2.me/submissions/1a5490ba-ab66-4fb3-840f-d15a751e7e3e

import Mathlib
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Theorems.hex_50.hex_24.Thm_GlobalTheory_SW_DblPoint_aLin_mulVec_of_lt
import Theorems.hex_12.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_neg_of_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
variable {X}
namespace GlobalTheory.SW.DblPoint
theorem _root_.solution (x₁ : Frame X.Ψ r) {x₂ : Frame X.Ψ r} (h₂ : x₂ ∈ X.dom) (τ : X.Ψ)
    {w : Fin r → ℂ} (hw : w ≠ 0)
    (h : ∀ a : Fin r, (a : ℕ) < X.p0 → (aLin X x₁ x₂ τ *ᵥ w) a = 0) :
    (hermC τ.1 X.Gm w w).re < 0 :=
  X.neg_of_perp h₂ τ hw fun b => by
    have hb : ((Fin.castLE X.p0_le b : Fin r) : ℕ) < X.p0 := b.2
    rw [Data.colP, ← aLin_mulVec_of_lt X x₁ x₂ τ w hb, h _ hb]
end GlobalTheory.SW.DblPoint
