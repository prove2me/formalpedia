-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.segment_mean_kappa_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:00.243542+00:00
-- url     : https://prove2.me/submissions/939318e0-4ea9-49a8-9b24-4ec9d5e79675

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Theorems.hex_79.hex_b0.Thm_Formalism_MainNotions_flipOneThree_Pf_local_hypothesis_of_global
import Theorems.hex_85.hex_1b.Thm_Formalism_MainNotions_flipOneThree_Pf_instance_window_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (K : Cst) (hK : K.Pos) (hA : K.admitted D) (X : Dat) (hF : MeanKappaNumericalFacts K X) (R : RS X.p X.n')
    (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ) (hB : ∀ s, B s ∈ X.WbP K) :
    (∑ aTop ∈ Fintype.piFinset (fun _ : Fin (segS X.TT jj) => X.WaP K), ∑ aPlus ∈ X.WaP K,
        kapSeg K X R jj B aTop aPlus) /
      ((X.WaP K).card : ℝ) ^ (segS X.TT jj + 1) ≤ K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y := by
  have hHI : HI K.C₀ K.CH K.CH K.CH K.CH K.CH 4 (instOf K X R jj B) := by
    refine ⟨local_hypothesis_of_global K X _ _ hF.hyp', hF.cb, ?_, ?_, ?_, le_rfl, ?_, hF.logl, hF.m0nn, hF.m0le⟩
    · show 0 ≤ ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) - ((X.a : ℝ) + X.a / (((X.m : ℝ) + 1) * X.Y))
      linarith [hF.windowLowerBound]
    · show ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) - ((X.a : ℝ) + X.a / (((X.m : ℝ) + 1) * X.Y)) ≤ 2 * X.J0 K
      linarith [hF.winA]
    · show 0 ≤ 2 * X.J0 K
      linarith [hF.j0nn]
    · intro s hs
      have hs' : s ∈ X.TT := hs
      have h1 := Finset.mem_Icc.1 (hB ⟨s, hs'⟩)
      have h2 : ex B s = B ⟨s, hs'⟩ := dif_pos hs'
      show X.bl ≤ (ex B s : ℝ) ∧ (ex B s : ℝ) ≤ X.bu + 2 * X.J0 K
      rw [h2]
      refine ⟨?_, ?_⟩
      · have h3 : (X.lb : ℝ) ≤ B ⟨s, hs'⟩ := by exact_mod_cast h1.1
        exact le_trans (Nat.le_ceil _) h3
      · have h3 : (B ⟨s, hs'⟩ : ℝ) ≤ ((X.ub + X.Jn K + X.ccl : ℕ) : ℝ) := by exact_mod_cast h1.2
        exact le_trans h3 hF.winB
  have h2 := hA.1 (instOf K X R jj B) hHI
  unfold meanKapT at h2
  rw [instance_window_eq] at h2
  have hY : 0 < X.Y := lt_of_lt_of_le one_pos hF.hyp'.1
  have ht : (((instOf K X R jj B).S K.C₀ K.CE1 K.CE2).t : ℝ) ≤ (segS X.TT jj : ℝ) := by
    have : ((instOf K X R jj B).S K.C₀ K.CE1 K.CE2).t ≤ segS X.TT jj := Nat.sub_le _ _
    exact_mod_cast this
  refine le_trans h2 ?_
  show K.CA * ((((instOf K X R jj B).S K.C₀ K.CE1 K.CE2).t : ℝ) + 1) * (X.N₁ : ℝ) / X.Y ≤ _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hK.2.2.1.le) (Nat.cast_nonneg _)) hY.le
end Formalism.MainNotions.flipOneThree.Pf
