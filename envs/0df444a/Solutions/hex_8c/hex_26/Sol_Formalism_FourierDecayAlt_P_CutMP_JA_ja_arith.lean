-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.ja_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:37:51.857782+00:00
-- url     : https://prove2.me/submissions/e3658197-abd1-4879-a6b6-77711ace6631

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (Cj Cl Cgr Sg R n N A AB : ℝ) (hCj : 0 ≤ Cj) (hSg : 0 ≤ Sg) (hR : 0 ≤ R) (hn : 1 ≤ n) (hN : 0 ≤ N)
    (hAB : AB ≤ 2 * n * (R + 1) + 1)
    (hA : 200 * (1 + |Cl| + |Cgr|) * (1 + Cj) * (1 + Sg) * ((R + 1) ^ 4 * (N * n ^ 2 + n ^ 3)) ≤ A) :
    Cl * (R + 1) * n ^ 2 + 6 * R * (Cj * n) + Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n + 1) ≤
        A - (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) ∧
      AB + Cgr * (R + 1) * n ^ 2 + 6 * R * (Cj * n + 5) + Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n + 5) ≤
        A - (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) ∧
      Cl * (R + 1) ^ 2 * n + 5 * (Sg * (R + 1)) ≤
        A - (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) := by
  set W : ℝ := (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) with hW
  have hX : 1 ≤ R + 1 := by linarith
  have hX0 : 0 ≤ R + 1 := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hX4 : R + 1 ≤ (R + 1) ^ 4 := le_self_pow₀ hX (by norm_num)
  have hX24 : (R + 1) ^ 2 ≤ (R + 1) ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn (by norm_num)
  have hn3 : n ≤ n ^ 3 := le_self_pow₀ hn (by norm_num)
  have hn23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by norm_num)
  have h1n3 : 1 ≤ n ^ 3 := one_le_pow₀ hn
  have hNn : 0 ≤ N * n ^ 2 := by positivity
  have hY : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ (R + 1) ^ 4 → b ≤ n ^ 3 → a * b ≤ W := by
    intro a b ha hb h1 h2
    calc a * b ≤ (R + 1) ^ 4 * n ^ 3 := mul_le_mul h1 h2 hb (by positivity)
      _ ≤ W := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have f1 : (R + 1) * n ^ 2 ≤ W := hY _ _ hX0 (by positivity) hX4 hn23
  have f2 : (R + 1) ^ 2 * n ≤ W := hY _ _ (by positivity) hn0 hX24 hn3
  have f3 : (R + 1) * n ≤ W := hY _ _ hX0 hn0 hX4 hn3
  have f4 : R * n ≤ W := hY _ _ hR hn0 (by linarith) hn3
  have f5 : R + 1 ≤ W := by have := hY _ _ hX0 (by norm_num : (0:ℝ) ≤ 1) hX4 h1n3; linarith
  have f6 : 1 ≤ W := le_trans hX f5
  have f8 : R ≤ W := by linarith
  have f7 : (N + 1) * ((R + 1) * n) ≤ W := by
    have h1' : N * n ≤ N * n ^ 2 := mul_le_mul_of_nonneg_left hn2 hN
    have h2' : (R + 1) * (N * n + n) ≤ (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) :=
      mul_le_mul hX4 (by linarith) (by positivity) (by positivity)
    have e : (N + 1) * ((R + 1) * n) = (R + 1) * (N * n + n) := by ring
    rw [e, hW]; exact h2'
  have hW0 : 0 ≤ W := by linarith
  have hM : (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) ≤ (2 * Cj + 4 * Cj * Sg) * W := by
    have e : (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) =
        (2 * Cj + 4 * Cj * Sg) * ((N + 1) * ((R + 1) * n)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left f7 (by positivity)
  have g1 : Cl * ((R + 1) * n ^ 2) ≤ |Cl| * W :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)) (mul_le_mul_of_nonneg_left f1 (abs_nonneg _))
  have g1' : Cgr * ((R + 1) * n ^ 2) ≤ |Cgr| * W :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self Cgr) (by positivity)) (mul_le_mul_of_nonneg_left f1 (abs_nonneg _))
  have g2 : Cl * ((R + 1) ^ 2 * n) ≤ |Cl| * W :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)) (mul_le_mul_of_nonneg_left f2 (abs_nonneg _))
  have g3 : Cj * (R * n) ≤ Cj * W := mul_le_mul_of_nonneg_left f4 hCj
  have g4 : Cj * ((R + 1) * n) ≤ Cj * W := mul_le_mul_of_nonneg_left f3 hCj
  have g5 : Sg * Cj * ((R + 1) * n) ≤ Sg * Cj * W := mul_le_mul_of_nonneg_left f3 (by positivity)
  have g6 : Sg * (R + 1) ≤ Sg * W := mul_le_mul_of_nonneg_left f5 hSg
  have g7 : n * (R + 1) ≤ W := by linarith
  have hAbs : 0 ≤ |Cl| + |Cgr| := by positivity
  have hK : (40 + |Cl| + |Cgr| + 10 * Cj + 10 * Sg + 10 * Cj * Sg) * W ≤
      200 * (1 + |Cl| + |Cgr|) * (1 + Cj) * (1 + Sg) * W := by
    apply mul_le_mul_of_nonneg_right _ hW0
    have h1 : 0 ≤ (|Cl| + |Cgr|) * Cj := by positivity
    have h2 : 0 ≤ (|Cl| + |Cgr|) * Sg := by positivity
    have h3 : 0 ≤ Cj * Sg := by positivity
    have h4 : 0 ≤ (|Cl| + |Cgr|) * Cj * Sg := by positivity
    have e : 200 * (1 + |Cl| + |Cgr|) * (1 + Cj) * (1 + Sg) = 200 + 200 * (|Cl| + |Cgr|) + 200 * Cj + 200 * Sg +
        200 * ((|Cl| + |Cgr|) * Cj) + 200 * ((|Cl| + |Cgr|) * Sg) + 200 * (Cj * Sg) + 200 * ((|Cl| + |Cgr|) * Cj * Sg) := by
      ring
    rw [e]
    have : 0 ≤ |Cl| + |Cgr| := hAbs
    linarith
  have hA' : (40 + |Cl| + |Cgr| + 10 * Cj + 10 * Sg + 10 * Cj * Sg) * W ≤ A := le_trans hK (by rw [hW] at hA ⊢; linarith)
  have hAbs1 : 0 ≤ |Cl| := abs_nonneg _
  have hAbs2 : 0 ≤ |Cgr| := abs_nonneg _
  have hCjW : 0 ≤ Cj * W := by positivity
  have hSgW : 0 ≤ Sg * W := by positivity
  have hCSW : 0 ≤ Cj * Sg * W := by positivity
  have hClW : 0 ≤ |Cl| * W := by positivity
  have hCgW : 0 ≤ |Cgr| * W := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : Cl * (R + 1) * n ^ 2 + 6 * R * (Cj * n) + Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n + 1) =
        Cl * ((R + 1) * n ^ 2) + 6 * (Cj * (R * n)) + Cj * ((R + 1) * n) + 2 * (Sg * Cj * ((R + 1) * n)) +
          2 * (Sg * (R + 1)) := by ring
    rw [e]; linarith
  · have e : AB + Cgr * (R + 1) * n ^ 2 + 6 * R * (Cj * n + 5) + Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n + 5) =
        AB + Cgr * ((R + 1) * n ^ 2) + 6 * (Cj * (R * n)) + 30 * R + Cj * ((R + 1) * n) +
          2 * (Sg * Cj * ((R + 1) * n)) + 10 * (Sg * (R + 1)) := by ring
    rw [e]
    have hABW : AB ≤ 3 * W := by linarith
    have h30 : 30 * R ≤ 30 * W := by linarith
    linarith
  · have e : Cl * (R + 1) ^ 2 * n + 5 * (Sg * (R + 1)) = Cl * ((R + 1) ^ 2 * n) + 5 * (Sg * (R + 1)) := by ring
    rw [e]; linarith
end Formalism.FourierDecayAlt.P.CutMP.JA
