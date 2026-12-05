-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.top_identity_of_domination_limits
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:56:27.832712+00:00
-- url     : https://prove2.me/submissions/29f98dcd-5ea3-4277-aebf-1ab2243fe876

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
import Theorems.hex_dc.hex_12.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_fpm
import Theorems.hex_f6.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHyp_mono
import Theorems.hex_41.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_pointwise_all_levels_holds
import Theorems.hex_db.hex_30.Thm_Formalism_FourierDecayAlt_P_CutBP_pairing_truncation_locality
import Theorems.hex_39.hex_54.Thm_Formalism_FourierDecayAlt_P_CutBP_residual_pairing_eq_self_pairing
import Theorems.hex_f8.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutBP_topPD_cs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem nfTopIdAll_of (hA : P5.ThmPActual) (h3 : NFTopDomAll) (s1 : NFPolFormAll) (s2 : NFPairPtwAll)
    (s4 : NFBetaLimAll) : NFTopIdAll := by
  intro Cb
  obtain ⟨C1, H1⟩ := s1 hA Cb
  obtain ⟨C2, H2⟩ := s2 Cb
  obtain ⟨C3, H3⟩ := h3 Cb
  obtain ⟨C4, H4⟩ := s4 Cb
  refine ⟨max (max C1 C2) (max C3 C4), ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH w hw hN
  have hχ : C6.IsCut0 χ := hH.1
  obtain ⟨δ, hδ, hχ0⟩ := hχ.2.1
  set κ : ℝ := min δ 1 / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have : min δ 1 ≤ 1 := min_le_right _ _
    linarith
  have hκδ : κ < δ := by
    have : min δ 1 ≤ δ := min_le_left _ _
    linarith
  set χκ : ℝ → ℝ := fun x => χ (x / κ) with hχκdef
  have hχκ : C6.IsCut0 χκ := by
    refine ⟨hχ.1.comp (contDiff_id.div_const κ), ⟨κ * δ, mul_pos hκ hδ, fun x hx => hχ0 _ ?_⟩, fun x hx => hχ.2.2 _ ?_⟩
    · rw [div_lt_iff₀ hκ]
      linarith
    · rw [le_div_iff₀ hκ]
      linarith
  have hχκ1 : ∀ x, κ ≤ x → χκ x = 1 := fun x hx => hχ.2.2 _ ((le_div_iff₀ hκ).2 (by linarith))
  have hid : B.CkOn ⊤ (B.GV P.k P.r) (fun _ : B.Mat P.k P.r => ContinuousLinearMap.id ℂ Wq) := fun g₀ _ =>
    ⟨Set.univ, fun _ => ContinuousLinearMap.id ℂ Wq, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
  have hF := ckOn_fpm p p₀ hH.2.2.1 hid
  set F' := TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀ with hF'
  have m1 : C1 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_left (le_max_left _ _)
  have m2 : C2 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_left (le_max_right _ _)
  have m3 : C3 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_right (le_max_left _ _)
  have m4 : C4 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_right (le_max_right _ _)

  have hβ : Tendsto (fun ε : ℝ => (pair0 p (D.cutF p.T.base χκ F' ε) (D.cutF p.T.base χ F' ε) w).re) (𝓝[>] 0)
      (𝓝 (pair0 p F' F' w).re) := by
    refine (H4 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH m4 hχ) w hw hN).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [pairing_truncation_locality p hF hχκ hκδ hχ0 hχκ1 w hε]

  obtain ⟨-, hA, hAi, hAb⟩ := H3 Wp Wq P p f A₀ p₀ χκ Y N (nfHyp_mono hH m3 hχκ) w hw hN
  obtain ⟨-, hB, hBi, hBb⟩ := H3 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH m3 hχ) w hw hN
  have hT : Tendsto (fun ε : ℝ => ∫ c, topPD p (D.cutF p.T.base χκ F' ε) (D.cutF p.T.base χ F' ε) w c) (𝓝[>] 0)
      (𝓝 (∫ c, topD p F' w c)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun c => (hA c + hB c) / 2) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (H1 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH m1 hχ) χκ hχκ w hw hN ε hε).1.aestronglyMeasurable
    · filter_upwards [hAb, hBb] with ε ha hb
      filter_upwards [ha, hb] with c hac hbc
      rw [Real.norm_eq_abs]
      refine (topPD_cs p _ _ w c).trans ?_
      have e1 := (le_abs_self (topD p (D.cutF p.T.base χκ F' ε) w c)).trans (le_of_eq (Real.norm_eq_abs _).symm)
      have e2 := (le_abs_self (topD p (D.cutF p.T.base χ F' ε) w c)).trans (le_of_eq (Real.norm_eq_abs _).symm)
      linarith
    · exact (hAi.add hBi).div_const 2
    · filter_upwards [H2 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH m2 hχ) χκ hχκ w hw hN] with c hc
      exact tendsto_const_nhds.congr' (hc.mono fun ε h => h.symm)
  have hE : (fun ε : ℝ => (pair0 p (D.cutF p.T.base χκ F' ε) (D.cutF p.T.base χ F' ε) w).re) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ∫ c, topPD p (D.cutF p.T.base χκ F' ε) (D.cutF p.T.base χ F' ε) w c := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (H1 Wp Wq P p f A₀ p₀ χ Y N (nfHyp_mono hH m1 hχ) χκ hχκ w hw hN ε hε).2
  have huniq := tendsto_nhds_unique (hβ.congr' hE) hT
  show ∫ c, topD p F' w c = (p.RR F' 0 w [] []).re
  rw [← huniq, residual_pairing_eq_self_pairing p hF hw.1]
end
end Formalism.FourierDecayAlt.P.CutBP
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (hA : P5.ThmPActual) (h3 : NFTopDomAll) (s1 : NFPolFormAll) (s4 : NFBetaLimAll) :
    NFTopIdAll := by
  exact nfTopIdAll_of hA h3 s1 pairing_pointwise_all_levels_holds s4
