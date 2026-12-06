-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.theorem_II_of_split_cloud_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:41:04.543788+00:00
-- url     : https://prove2.me/submissions/2f651078-b07f-42ca-b79c-61320e010068

import Definitions.hex_9f.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_TheoremIIOfEdgeBoundConstants
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
import Definitions.hex_e7.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GoodRankOfPrim
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_87.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_InitialLevelMonoWeights
import Definitions.hex_9a.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableIffGeneralRank
import Definitions.hex_c9.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SourcePrimitiveIntegrality
import Definitions.hex_d9.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges
import Theorems.hex_52.hex_62.Thm_Formalism_MainNotions_Pf14_theorem_II_of_cloud_bound_Y
import Theorems.hex_5f.hex_90.Thm_Formalism_MainNotions_Pf14_theta_exists
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det)
open Formalism.L2.G.Model (thF)
private lemma isFlat_flW_lemma {n' m : ℕ} (d : Fin n' → ℕ) : IsFlat (m := m) (vecE n') d (flW d) := by
  intro s
  by_cases hs : Even s.val
  · simp [lamAt, vecE, flW, hs]
  · funext i
    by_cases hi : i = Fin.last m
    · subst hi
      simp [lamAt, vecE, flW, hs, Pi.single_apply]
    · have hr : i.rev ≠ 0 := by
        intro h0
        apply hi
        rw [← Fin.rev_rev i, h0, Fin.rev_zero]
      simp [lamAt, vecE, flW, hs, Pi.single_apply, hi, hr]
end Formalism.MainNotions.Pf14
end
end
section
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det)
open Formalism.L2.G.Model (thF)
theorem restCloudY_of (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (h6a : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg) (h6b : RemainingInputsAfter D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RestCloudY D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by
  unfold RestCloudY
  intro hA h14a h14b
  obtain ⟨C₁a, hC₁a, hPa⟩ := h6a hA
  obtain ⟨Ct0, CD1, C₁b, hCt0, hCD1, hC₁b, hPb⟩ := h6b hA h14a h14b
  refine ⟨Ct0, CD1, max C₁a C₁b, hCt0, hCD1, lt_max_of_lt_left hC₁a, fun C hC => ?_⟩
  have hPrim := hPa C (le_trans (le_max_left _ _) hC)
  have hTest := hPb C (le_trans (le_max_right _ _) hC)
  unfold CloudStepY
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar
    hSet hHyps φ hφ K _ _ hk hrk F hF E' hE' nb B hB hLI hT e he het hm g hmdet hg heb
  intro FsB hFsB
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have hr2 : r < m + 1 := by
    have := NeZero.ne K
    omega
  obtain ⟨Θ, hΘ1, hΘ2⟩ := theta_exists p n' W Qq O Kf ι σ j w hSet.1 φ hφ m r (vecE n') (dT TT lam0)
    (flW (dT TT lam0)) hr1 hr2 (isFlat_flW_lemma (dT TT lam0)) hm hmdet
  obtain ⟨n2, sh, hsh, hn2, hprim⟩ := hPrim p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y
    cpp c0 Dp cStar hSet hHyps φ hφ K hk hrk F hF E' hE' nb B hB hLI hT e he het hm g hmdet hg heb
    FsB hFsB Θ hΘ2
  obtain ⟨tT, D1, htT, hD1, htest⟩ := hTest p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y
    cpp c0 Dp cStar hSet hHyps φ hφ K hk hrk F hF E' hE' nb B hB hLI hT e he het hm g hmdet hg heb
    FsB hFsB Θ hΘ2
  unfold CloudAtY
  exact ⟨Θ, hΘ1, n2, tT, D1, sh, htT, hD1, hsh, hn2,
    fun S hS c hc => htest n2 sh hsh S hS c (hprim S hS c hc)⟩
end Formalism.MainNotions.Pf14
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
theorem solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg) (h14a : SourceCleaning.aux₃ D CLa' CD Csz) (h14b : PlaneGramData.aux₃ D CH CE C6 C18)
    (h6a : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg) (h6b : RemainingInputsAfter D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) : tableLineDegreeFive.ConclusionE D := by
  exact theorem_II_of_cloud_bound_Y D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 hA h14a h14b
    (restCloudY_of D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 h6a h6b)
