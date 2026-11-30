-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.second_estimate_and_mean_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:28.671155+00:00
-- url     : https://prove2.me/submissions/407c0987-d76d-48bd-93fa-152efd5e71bd

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_d4.hex_0b.Thm_Formalism_MainNotions_AuxBlock8_Pf_numMean_ev
import Theorems.hex_86.hex_35.Thm_Formalism_MainNotions_AuxBlock8_Pf_restHypI_ev
import Theorems.hex_16.hex_dd.Thm_Formalism_MainNotions_AuxBlock8_Pf_meanEx_of
import Theorems.hex_a6.hex_d0.Thm_Formalism_MainNotions_AuxBlock8_Pf_slopeEstimate_of_lemmaB_slopeLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (K : Consts) (hK : K.Nonneg) (C31 Ce Cm : ℝ) (hCm : 0 ≤ Cm)
    (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i)) (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i))
    (hA : AdmFam Fm K X Y C31 Ce Cm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Conclusion2 (Fm.D x i) (Fm.L x i) (X x i) K ∧ MeanEx (X x i) K := by
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    have := (Fm.L 0 i).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨x1, _, H1⟩ := hA (eps / 48) (by positivity)
  obtain ⟨x2, H2⟩ := Filter.eventually_atTop.1 (numMean_ev eps K hK Cm hCm)
  obtain ⟨x3, H3⟩ := Filter.eventually_atTop.1 (restHypI_ev eps K hK Cm C31)
  refine ⟨max (Fm.x1 + 1) (max x1 (max x2 x3)), fun x hx i => ?_⟩
  have h0 : Fm.x1 < x := by have := le_trans (le_max_left _ _) hx; linarith
  have h1 : x ≥ x1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h2 : x ≥ x2 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h3 : x ≥ x3 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  obtain ⟨a1, _, _, a4, a5, _, _, a8, _, _, _, aSz⟩ := H1 x h1 i
  have NM := H2 x h2 (Fm.D x i) (Fm.L x i) (Fm.L_x x i h0) (Fm.L_eps x i) aSz.1 a5
  have HI := H3 x h3 (Fm.D x i) (Fm.L x i) (X x i) (Fm.L_x x i h0) (Fm.L_eps x i) aSz a5 a4 a1 NM
  have p2 := slopeEstimate_of_lemmaB_slopeLine (X x i) K hK Cm a8 NM HI a4.2.2.1
  exact ⟨p2, meanEx_of (X x i) K hK Cm a8 NM HI a4.2.2.1 p2⟩
end Formalism.MainNotions.AuxBlock8.Pf
