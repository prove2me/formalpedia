-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TCls.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:45:03.512681+00:00
-- url     : https://prove2.me/submissions/cb54a654-f372-47f7-a45d-e147253b4fa8

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Theorems.hex_1e.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndM_add
import Theorems.hex_11.hex_dc.Thm_Formalism_MainNotions_ColumnSystems_Pf_multideg_add
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace TCls
theorem _root_.solution {w : O} {d d' : X.TT × Bool → ℕ} {o o' c c' : ℕ} {P Q : RHH O X} (hP : TCls w d o c P)
    (hQ : TCls w d' o' c' Q) : TCls w (fun l => d l + d' l) (o + o') (c + c') (P * Q) := by
  intro M
  constructor
  · intro h l
    rw [MvPolynomial.coeff_mul] at h
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : P.coeff x.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : Q.coeff x.2 ≠ 0 := right_ne_zero_of_mul hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, multideg_add, (hP x.1).1 h1 l, (hQ x.2).1 h2 l]
  · rw [MvPolynomial.coeff_mul]
    have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal M, ∃ c0 : O, P.coeff x.1 * Q.coeff x.2 =
        algebraMap O (KK O) (w ^ (max (c + c') (ndM X M - (o + o'))) * c0) := by
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨a, ha⟩ := (hP x.1).2
      obtain ⟨b, hb⟩ := (hQ x.2).2
      have hle : max (c + c') (ndM X M - (o + o')) ≤
          max c (ndM X x.1 - o) + max c' (ndM X x.2 - o') := by
        rw [← hx, ndM_add]
        apply max_le
        · exact Nat.add_le_add (le_max_left _ _) (le_max_left _ _)
        · have := le_max_right c (ndM X x.1 - o)
          have := le_max_right c' (ndM X x.2 - o')
          omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨w ^ k * (a * b), ?_⟩
      rw [ha, hb, ← map_mul]
      congr 1
      rw [show w ^ max c (ndM X x.1 - o) * a * (w ^ max c' (ndM X x.2 - o') * b) =
        w ^ (max c (ndM X x.1 - o) + max c' (ndM X x.2 - o')) * (a * b) by ring, hk, pow_add]
      ring
    choose! f hf using key
    rw [Finset.sum_congr rfl hf, ← map_sum, ← Finset.mul_sum]
    exact ⟨_, rfl⟩
end TCls
end Formalism.MainNotions.ColumnSystems.Pf
