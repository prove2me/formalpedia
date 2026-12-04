-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.even_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:47:02.804645+00:00
-- url     : https://prove2.me/submissions/e04c2f3f-b28e-4044-b8fa-fb0f3a31f9c0

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_0c.hex_df.Thm_GlobalTheory_Diag_PG_Wit_card_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution (D : D7) (A B : HCParam D.R) (hT : ∀ τ, Top D τ → D.hc τ = A) (hO : ∀ τ, ¬ Top D τ → D.hc τ = B)
    (hev : Even D.host.TT.card) : EvenCentres D := by
  classical
  intro j
  obtain ⟨a, ha⟩ := A.e_int j
  obtain ⟨b, hb⟩ := B.e_int j
  obtain ⟨c, hc⟩ := hev
  have h1 := card_top D
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.what₂.Tau)) (fun τ => Top D τ)
  rw [Finset.card_univ, D.what₂.card_Tau, h1, hc] at h2
  have h3 : ((Finset.univ.filter (fun τ => ¬ Top D τ)).card : ℚ) = 2 * D.R.n - 2 * c := by
    have : ((c + c + (Finset.univ.filter (fun τ => ¬ Top D τ)).card : ℕ) : ℚ) = ((2 * D.R.n : ℕ) : ℚ) := by
      rw [h2]; rfl
    push_cast at this; linarith
  refine ⟨c * a + (D.R.n - c) * b, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ => Top D τ),
    Finset.sum_congr rfl (fun τ hτ => show (D.hc τ).e j = (a : ℚ) by rw [hT τ (Finset.mem_filter.1 hτ).2, ha]),
    Finset.sum_congr rfl (fun τ hτ => show (D.hc τ).e j = (b : ℚ) by rw [hO τ (Finset.mem_filter.1 hτ).2, hb]),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h3, h1, hc]
  push_cast; ring
end GlobalTheory.Diag.PG.Wit
