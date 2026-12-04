-- Prove2me | solution 1 for PositivityTheory.Xgf.DPer.herm_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:19:55.524501+00:00
-- url     : https://prove2.me/submissions/9f6da36d-6113-4bd6-bbf3-48faaf19401c

import Definitions.hex_af.hex_2d.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_HermSplit
import Definitions.hex_6b.hex_12.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ImIMulDivSq
import Theorems.hex_79.hex_0a.Thm_PositivityTheory_Xgf_DPer_trace_re
import Theorems.hex_69.hex_04.Thm_PositivityTheory_Xgf_DPer_Q_per_inl
import Theorems.hex_24.hex_e7.Thm_PositivityTheory_Xgf_DPer_Q_per_inr
import Theorems.hex_65.hex_fc.Thm_PositivityTheory_Xgf_DPer_im_I_mul_div_sq
import Theorems.hex_d3.hex_63.Thm_PositivityTheory_Xgf_DPer_conjugate_rt
import Theorems.hex_1a.hex_38.Thm_PositivityTheory_Xgf_DPer_herm_split
import Theorems.hex_f4.hex_5b.Thm_PositivityTheory_Xgf_DPer_sum_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.DPer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {g : ℕ} {ty : Fin g → (E →+* ℂ)} {p q : ℕ} (hty : IsTypeFn H p q ty)
variable (G : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) E)
variable {D : Datum H} (c : D.La →ₗ[𝓞 E] (Fin p ⊕ Fin q →₀ 𝓞 E)) (n : ℕ)
namespace PositivityTheory.Xgf.DPer
theorem _root_.solution (y y' : D.La) :
    (hermForm (Hm hty G) (per hty c n y) (per hty c n y')).im =
      ((Algebra.trace ℚ E (blkA G c y y' + blkB G c y y') : ℚ) : ℝ) / ((n : ℝ) * n) := by
  rw [herm_split, Complex.im_sum, sum_split (H := H), ← Finset.sum_add_distrib, trace_re (H := H),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have h : σ (H.rt : E) = H.rt0 := (Finset.mem_filter.mp hσ).2
  have h' : ComplexEmbedding.conjugate σ (H.rt : E) ≠ H.rt0 := fun hc => (conjugate_rt σ).mp hc h
  rw [Q_per_inl hty G c n σ h, Q_per_inr hty G c n _ h', im_I_mul_div_sq, im_I_mul_div_sq,
    ComplexEmbedding.conjugate_coe_eq, Complex.conj_re, map_add, Complex.add_re]
  ring
end PositivityTheory.Xgf.DPer
