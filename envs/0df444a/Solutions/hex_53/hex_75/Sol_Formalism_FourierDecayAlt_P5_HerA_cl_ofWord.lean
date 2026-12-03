-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.cl_ofWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:59:54.540256+00:00
-- url     : https://prove2.me/submissions/67d72533-c6be-4ee6-9c83-0e3632d1f1df

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_38.hex_e6.Thm_Formalism_FourierDecayAlt_P5_HerA_cl_start
import Theorems.hex_b6.hex_0a.Thm_Formalism_FourierDecayAlt_P5_HerA_cl_plus
import Theorems.hex_b2.hex_62.Thm_Formalism_FourierDecayAlt_P5_HerA_cl_minus
import Theorems.hex_14.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr2_mem_inv
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (L : LevelData A r) (st : Start A) (hL : IsStarLevel L) (hst : IsLevelStart L st)
    (hg : Gens 𝒜 L st) (w : List (Letter ℂ S)) (hA : admitted st w) : Cl 𝒜 st (ofWord L st w) := by
  induction w with
  | nil => exact cl_start L st hg
  | cons l w ih =>
    obtain ⟨hnd, hst', hinv, hpw⟩ := hA
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpw' := List.pairwise_cons.mp hpw
    have hA' : admitted st w :=
      ⟨hnd.2, fun l' hl' => hst' l' (by simp [hl']), fun l' hl' => hinv l' (by simp [hl']), hpw'.2⟩
    have hC := ih hA'
    have hf := Formalism.FourierDecayAlt.P.frame_of_admissible_word A S r L st w hL hst hA'
    obtain ⟨hp0, hp1, hpm1, -, -⟩ := hinv l (by simp)
    have hreal := hst' l (by simp)
    have hd : ∀ l' ∈ w, ∀ n : ℤ, |n| ≤ 2 → l.pt - l'.pt ≠ (n : ℂ) := hpw'.1
    have hz : ∀ g ∈ zfns L, g ∈ 𝒜 := hg.1
    have i0 : l.pt ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ hp0 fun l' hl' =>
      ⟨fun h => hd l' hl' (0) (by norm_num) (by push_cast; linear_combination h), fun h => hd l' hl' (1) (by norm_num) (by push_cast; linear_combination h), fun h => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination h)⟩
    have i1 : l.pt + 1 ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ hp1 fun l' hl' =>
      ⟨fun h => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination h), fun h => hd l' hl' (0) (by norm_num) (by push_cast; linear_combination h), fun h => hd l' hl' (-2) (by norm_num) (by push_cast; linear_combination h)⟩
    have im : l.pt - 1 ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ hpm1 fun l' hl' =>
      ⟨fun h => hd l' hl' (1) (by norm_num) (by push_cast; linear_combination h), fun h => hd l' hl' (2) (by norm_num) (by push_cast; linear_combination h), fun h => hd l' hl' (0) (by norm_num) (by push_cast; linear_combination h)⟩
    simp only [ofWord]
    split_ifs
    · exact cl_plus L st _ hf hC hz l.intersection_update_fsHerm_neg_one hreal hp0 hp1 i0 i1
    · exact cl_minus L st _ hf hC hz l.intersection_update_fsHerm_neg_one hreal hp0 hpm1 i0 im
end Formalism.FourierDecayAlt.P5.HerA
