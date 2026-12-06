-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Down7.inclusion_w_seven_real_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:21.745947+00:00
-- url     : https://prove2.me/submissions/66d7280c-1b67-48cf-9e88-d41c4c331c5f

import Definitions.hex_68.hex_89.Def_Formalism_PieriBlockIdeals_HidaLatticeInclusionAtCoarseWeightBound
import Definitions.hex_0a.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsLinkage
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Theorems.hex_d7.hex_32.Thm_Formalism_CohomologicalDescent_Down_inclusion_w_real_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace Formalism.CohomologicalDescent.Down7
private lemma pow_smul_mem_mono' {T M S : Type*} [Monoid T] [MulAction T M] [Membership M S]
    (a : T) (s : S) {J J' : ℕ} (hJ : J ≤ J') (h : ∀ y : M, a ^ J • y ∈ s) :
    ∀ y : M, a ^ J' • y ∈ s := by
  intro y
  have hy := h (a ^ (J' - J) • y)
  rwa [smul_smul, ← pow_add, Nat.add_sub_cancel' hJ] at hy
end Formalism.CohomologicalDescent.Down7
end
section
namespace Formalism.CohomologicalDescent.Down7
private lemma Incl_mono {ι : Type} [DecidableEq ι] {N : ℕ} {lam : ι → ℕ → ℕ}
    (X : Formalism.CohomologicalDescent.ShortWeightBounds.HidaSetting ι N lam) (l J J' : ℕ) (h : X.Incl l J) (hJ : J ≤ J') :
    X.Incl l J' := by
  unfold Formalism.CohomologicalDescent.ShortWeightBounds.HidaSetting.Incl Formalism.CohomologicalDescent.DepthNonnegative.TopIncl at h ⊢
  exact pow_smul_mem_mono' _ _ hJ h
end Formalism.CohomologicalDescent.Down7
end
section
namespace Formalism.CohomologicalDescent.Down7
private lemma cShort6_le_cCoarse (l k j t q h N' ecl : ℕ) (xm xp mB : ℤ) (I : ℝ) :
    Formalism.CohomologicalDescent.ShortWeightBounds.cShort6 l k j t q h N' ecl xm xp mB I ≤
      Formalism.CohomologicalDescent.UnitNormBounds.cCoarse l k j t q h N' ecl xm xp mB I := by
  unfold Formalism.CohomologicalDescent.ShortWeightBounds.cShort6 Formalism.CohomologicalDescent.UnitNormBounds.cCoarse
  have e : ((q : ℝ) + 2 * (j : ℝ)) * (((h : ℝ) + (N' : ℝ)) / ((l : ℝ) - 1) + 6) =
      ((q : ℝ) + 2 * (j : ℝ)) * (((h : ℝ) + (N' : ℝ)) / ((l : ℝ) - 1)) +
        ((q : ℝ) + 2 * (j : ℝ)) * 6 := by ring
  have hq : (0 : ℝ) ≤ ((q : ℝ) + 2 * (j : ℝ)) * 6 := by positivity
  linarith
end Formalism.CohomologicalDescent.Down7
end
section
namespace Formalism.CohomologicalDescent.Down7
private lemma JW_le_coarseWeightBound {ι : Type} [Fintype ι] [DecidableEq ι] (W : Formalism.CohomologicalDescent.ShortWeightBounds.Wts ι)
    (P : Formalism.CohomologicalDescent.LogSmallConstantBounds.Par) (l : ℕ) : W.JW P l ≤ W.coarseWeightBound P l := by
  unfold Formalism.CohomologicalDescent.ShortWeightBounds.Wts.JW Formalism.CohomologicalDescent.ShortWeightBounds.Wts.coarseWeightBound
  apply Finset.sum_le_sum
  intro τ _
  unfold Formalism.CohomologicalDescent.DepthNonnegative.cTau Formalism.CohomologicalDescent.ShortWeightBounds.cFloorShort6 Formalism.CohomologicalDescent.DepthNonnegative.cFloorCoarse
  split_ifs
  · exact min_le_min_left _ (Nat.floor_mono (cShort6_le_cCoarse _ _ _ _ _ _ _ _ _ _ _ _))
  · exact le_rfl
end Formalism.CohomologicalDescent.Down7
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Down7
theorem solution : HidaLatticeInclusionAtCoarseWeightBound := by
  intro P hP hL ι _ _ W hW l X hl hu hlJ hin
  obtain ⟨h1, h2⟩ := Formalism.CohomologicalDescent.Down.inclusion_w_real_holds P hP hL ι W hW l X hl hu hlJ hin
  exact ⟨Incl_mono X l _ _ h1 (JW_le_coarseWeightBound W P l), le_trans h2 (JW_le_coarseWeightBound W P l)⟩
