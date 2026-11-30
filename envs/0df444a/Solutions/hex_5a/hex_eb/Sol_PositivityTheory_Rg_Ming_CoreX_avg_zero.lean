-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.avg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:16.781308+00:00
-- url     : https://prove2.me/submissions/9f5743be-93dc-41ce-a4d8-044384f444bb

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_T_hermitian_norm_sq_le_re_mul_re_of_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (hσ : IsUnitarisable σ) {ι : Type} [Fintype ι] (g : ι → G) (s : ℂ)
    (hs : (Fintype.card ι : ℝ) < ‖s‖) (v : V) (hv : v = ∑ i, s⁻¹ • σ (g i) v) : v = 0 := by
  obtain ⟨Bf, hsym, hpos, hinv⟩ := hσ
  by_contra hv0
  have hR : 0 < (Bf v v).re := hpos v hv0
  have hs0 : 0 < ‖s‖ := lt_of_le_of_lt (Nat.cast_nonneg _) hs
  have hterm : ∀ i, ‖Bf (σ (g i) v) v‖ ≤ (Bf v v).re := by
    intro i
    have h := GlobalTheory.T.hermitian_norm_sq_le_re_mul_re_of_posDef V Bf hsym hpos (σ (g i) v) v
    rw [hinv] at h
    have h' : ‖Bf (σ (g i) v) v‖ ^ 2 ≤ (Bf v v).re ^ 2 := by rw [sq ((Bf v v).re)]; exact h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h'
  have hexp : Bf v v = ∑ i, s⁻¹ * Bf (σ (g i) v) v := by
    have : Bf v v = Bf (∑ i, s⁻¹ • σ (g i) v) v := by rw [← hv]
    rw [this, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hle : (Bf v v).re ≤ (Fintype.card ι : ℝ) * ‖s‖⁻¹ * (Bf v v).re :=
    calc (Bf v v).re ≤ ‖Bf v v‖ := by first | exact Complex.re_le_norm _ | exact Complex.re_le_abs _
      _ = ‖∑ i, s⁻¹ * Bf (σ (g i) v) v‖ := by rw [← hexp]
      _ ≤ ∑ i, ‖s⁻¹ * Bf (σ (g i) v) v‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖s‖⁻¹ * (Bf v v).re := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_inv]; exact mul_le_mul_of_nonneg_left (hterm i) (inv_nonneg.2 (norm_nonneg _))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hlt : (Fintype.card ι : ℝ) * ‖s‖⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hs0]; exact hs
  have := mul_lt_mul_of_pos_right hlt hR
  linarith
end PositivityTheory.Rg.Ming.CoreX
