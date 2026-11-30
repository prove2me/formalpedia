-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.A2_6_8Law_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T05:58:19.933206+00:00
-- url     : https://prove2.me/submissions/33bde26c-9269-48e5-beeb-3f382974a4bb

import Mathlib
import Definitions.hex_ff.hex_1c.Def_OAIQ254M003
import Definitions.hex_a9.hex_6d.Def_OAIQ254M005
import Definitions.hex_9f.hex_76.Def_OAIQ254M006

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_CertificatesReplay
attribute [-simp] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryIncomingMasks.append_singletons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
namespace MatrixMultiplication.AllFieldCertificates

open MatrixMultiplication.Foundation.RationalLogCertificate

namespace Ball

theorem nonnegative_radius {b : Ball} {x : ℝ} (h : b.Encloses x) : 0 ≤ b.radius := by
  have : (0 : ℝ) ≤ b.radius := (abs_nonneg _).trans h
  exact_mod_cast this

theorem bounds {b : Ball} {x : ℝ} (h : b.Encloses x) :
    (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp only [lower, upper, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

theorem ofBounds_sound {lo hi : ℚ} {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (ofBounds lo hi).Encloses x := by
  simp only [Encloses, ofBounds, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_sub]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exact_sound (q : ℚ) : (exact q).Encloses (q : ℝ) := by
  simp [Encloses, exact]

theorem add_sound {a b : Ball} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  unfold Encloses add
  simp only [Rat.cast_add]
  calc
    _ = |(x - (a.center : ℝ)) + (y - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |x - (a.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

theorem mul_sound {a b : Ball} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (mul a b).Encloses (x * y) := by
  have ha : (0 : ℝ) ≤ a.radius := by exact_mod_cast nonnegative_radius hx
  have hb : (0 : ℝ) ≤ b.radius := by exact_mod_cast nonnegative_radius hy
  unfold Encloses mul
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_abs]
  calc
    _ = |(a.center : ℝ) * (y - (b.center : ℝ)) +
          (b.center : ℝ) * (x - (a.center : ℝ)) +
          (x - (a.center : ℝ)) * (y - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |(a.center : ℝ) * (y - (b.center : ℝ))| +
          |(b.center : ℝ) * (x - (a.center : ℝ))| +
          |(x - (a.center : ℝ)) * (y - (b.center : ℝ))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ = |(a.center : ℝ)| * |y - (b.center : ℝ)| +
          |(b.center : ℝ)| * |x - (a.center : ℝ)| +
          |x - (a.center : ℝ)| * |y - (b.center : ℝ)| := by simp only [abs_mul]
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
      (mul_le_mul hx hy (abs_nonneg _) ha)

theorem widen_sound {a b : Ball} {x : ℝ} (hx : a.Encloses x)
    (h : |a.center - b.center| + a.radius ≤ b.radius) : b.Encloses x := by
  have hc : |(a.center : ℝ) - (b.center : ℝ)| + (a.radius : ℝ) ≤ (b.radius : ℝ) := by
    exact_mod_cast h
  unfold Encloses
  calc
    _ = |(x - (a.center : ℝ)) + ((a.center : ℝ) - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |x - (a.center : ℝ)| + |(a.center : ℝ) - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ (a.radius : ℝ) + |(a.center : ℝ) - (b.center : ℝ)| := add_le_add hx (le_refl _)
    _ ≤ _ := by linarith

theorem inv_sound {a : Ball} {x : ℝ} (hx : a.Encloses x)
    (hpos : 0 < a.lower) : (inv a).Encloses x⁻¹ := by
  have hlo : (0 : ℝ) < a.lower := by exact_mod_cast hpos
  obtain ⟨hl, hu⟩ := bounds hx
  have hxp : 0 < x := lt_of_lt_of_le hlo hl
  apply ofBounds_sound
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_inv, one_div] using
      one_div_le_one_div_of_le hxp hu
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_inv, one_div] using
      one_div_le_one_div_of_le hlo hl

end Ball

end MatrixMultiplication.AllFieldCertificates

end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
namespace MatrixMultiplication.AllFieldCertificates.Replay

open MatrixMultiplication.Foundation.RationalLogCertificate

theorem contains_sound {a b : Ball} {x : ℝ}
    (ha : a.Encloses x) (hab : contains a b = true) : b.Encloses x :=
  Ball.widen_sound ha (of_decide_eq_true hab)

theorem checkPolynomial_sound {t : Ball} {x : ℝ} (hx : t.Encloses x)
    (as : List ℚ) (trace : List Ball)
    (h : checkPolynomial t as trace = true) :
    (traceHead trace).Encloses (polynomial x as) := by
  induction as generalizing trace with
  | nil =>
      cases trace with
      | nil => simpa [traceHead, polynomial] using Ball.exact_sound 0
      | cons b bs => simp [checkPolynomial] at h
  | cons a as ih =>
      cases trace with
      | nil => simp [checkPolynomial] at h
      | cons b bs =>
          simp only [checkPolynomial, Bool.and_eq_true] at h
          exact contains_sound
            (Ball.add_sound (Ball.exact_sound a) (Ball.mul_sound hx (ih bs h.2))) h.1

end MatrixMultiplication.AllFieldCertificates.Replay

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SparseContraction
attribute [-simp] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistory.shapeValue_relot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section

namespace MatrixMultiplication.AllFieldInitialEntropyCertificate
open AllFieldParameters AllFieldCertificates AllFieldCertificates.Replay
open scoped BigOperators

lemma exponential_polynomial_cast (n : ℤ) :
    (((∑ j ∈ Finset.range 17, ((n : ℚ) / 640000) ^ j /
      Nat.factorial j : ℚ) : ℝ)) =
    polynomial (((n : ℚ) / 640000 : ℚ) : ℝ) exponentialCoefficients := by
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  norm_num [Finset.sum_range_succ, exponentialCoefficients, List.range_succ,
    polynomial, List.map_append]
  ring

lemma weight_enclosed_of_trace (n : ℤ) (trace : List Ball)
    (b₁ b₂ b₃ b₄ b₅ b₆ : Ball)
    (hp : checkPolynomial (.exact ((n : ℚ) / 640000))
      exponentialCoefficients trace = true)
    (h₁ : contains (.mul (traceHead trace) (traceHead trace)) b₁ = true)
    (h₂ : contains (.mul b₁ b₁) b₂ = true)
    (h₃ : contains (.mul b₂ b₂) b₃ = true)
    (h₄ : contains (.mul b₃ b₃) b₄ = true)
    (h₅ : contains (.mul b₄ b₄) b₅ = true)
    (h₆ : contains (.mul b₅ b₅) b₆ = true) :
    b₆.Encloses (weight n : ℝ) := by
  have p := checkPolynomial_sound (Ball.exact_sound ((n : ℚ) / 640000))
    exponentialCoefficients trace hp
  rw [← exponential_polynomial_cast] at p
  have p₁ := contains_sound (Ball.mul_sound p p) h₁
  have p₂ := contains_sound (Ball.mul_sound p₁ p₁) h₂
  have p₃ := contains_sound (Ball.mul_sound p₂ p₂) h₃
  have p₄ := contains_sound (Ball.mul_sound p₃ p₃) h₄
  have p₅ := contains_sound (Ball.mul_sound p₄ p₄) h₅
  have p₆ := contains_sound (Ball.mul_sound p₅ p₅) h₆
  convert p₆ using 1
  all_goals try with_reducible_and_instances rfl
  simp only [weight, Rat.cast_pow]
  ring

lemma listSumBall_sound {α : Type*} (xs : List α) (b : α → Ball) (v : α → ℝ)
    (h : ∀ x ∈ xs, (b x).Encloses (v x)) :
    (listSumBall xs b).Encloses ((xs.map v).sum) := by
  induction xs with
  | nil => simpa [listSumBall] using Ball.exact_sound 0
  | cons x xs ih =>
    simpa only [listSumBall, List.foldr_cons, List.map_cons, List.sum_cons] using
      Ball.add_sound (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

end MatrixMultiplication.AllFieldInitialEntropyCertificate

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators

lemma splitWeight_three_enclosed (parents : List Shape) (data : List ℤ)
    (s u : Shape) (n₀ n₁ n₂ : ℤ) (b₀ b₁ b₂ : Ball)
    (hsig : splitSignature parents data s u = (Matrix.vecCons (n₀) (Matrix.vecCons (n₁) (Matrix.vecCons (n₂) Matrix.vecEmpty))))
    (h₀ : b₀.Encloses (weight n₀ : ℝ))
    (h₁ : b₁.Encloses (weight n₁ : ℝ))
    (h₂ : b₂.Encloses (weight n₂ : ℝ)) :
    (Ball.mul b₀ (Ball.mul b₁ b₂)).Encloses (splitWeight parents data s u : ℝ) := by
  convert Ball.mul_sound h₀ (Ball.mul_sound h₁ h₂) using 1
  all_goals try with_reducible_and_instances rfl
  simp [splitWeight, hsig, Fin.prod_univ_succ]

lemma list_cast_enclosed {A : Type*} (xs : List A) (b : A → Ball) (v : A → ℚ)
    (h : ∀ a ∈ xs, (b a).Encloses (v a : ℝ)) :
    (listSumBall xs b).Encloses ((xs.map v).sum : ℝ) := by
  simpa only [Rat.cast_list_sum, List.map_map, Function.comp_def] using
    listSumBall_sound xs b (fun a => (v a : ℝ)) h

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_Weights2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w67_sound : w67.Encloses (weight (-31013) : ℝ) := by
  exact weight_enclosed_of_trace (-31013) w67Trace w67S0 w67S1 w67S2 w67S3 w67S4 w67S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_Zero0_1_7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w182_sound : w182.Encloses (weight (-3517) : ℝ) := by
  exact weight_enclosed_of_trace (-3517) w182Trace w182S0 w182S1 w182S2 w182S3 w182S4 w182S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w195_sound : w195.Encloses (weight 0 : ℝ) := by
  have he : weight 0 = 1 := by decide +kernel
  rw [he, Rat.cast_one]
  simpa only [w195, Rat.cast_one] using Ball.exact_sound 1

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitB5_1_2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w171_sound : w171.Encloses (weight (-5132) : ℝ) := by
  exact weight_enclosed_of_trace (-5132) w171Trace w171S0 w171S1 w171S2 w171S3 w171S4 w171S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitB1_1_6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w41_sound : w41.Encloses (weight (-42976) : ℝ) := by
  exact weight_enclosed_of_trace (-42976) w41Trace w41S0 w41S1 w41S2 w41S3 w41S4 w41S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitA1_3_12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w133_sound : w133.Encloses (weight (-9730) : ℝ) := by
  exact weight_enclosed_of_trace (-9730) w133Trace w133S0 w133S1 w133S2 w133S3 w133S4 w133S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitB2_3_3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w86_sound : w86.Encloses (weight (-20283) : ℝ) := by
  exact weight_enclosed_of_trace (-20283) w86Trace w86S0 w86S1 w86S2 w86S3 w86S4 w86S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitB1_3_4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma w2_sound : w2.Encloses (weight (-107049) : ℝ) := by
  exact weight_enclosed_of_trace (-107049) w2Trace w2S0 w2S1 w2S2 w2S3 w2S4 w2S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma w17_sound : w17.Encloses (weight (-63201) : ℝ) := by
  exact weight_enclosed_of_trace (-63201) w17Trace w17S0 w17S1 w17S2 w17S3 w17S4 w17S5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitA2_6_8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators
lemma A2_6_8_below : below (shape 2 6 8) = [
  (shape 0 0 8),
  (shape 0 1 7),
  (shape 0 2 6),
  (shape 0 3 5),
  (shape 0 4 4),
  (shape 0 5 3),
  (shape 0 6 2),
  (shape 1 0 7),
  (shape 1 1 6),
  (shape 1 2 5),
  (shape 1 3 4),
  (shape 1 4 3),
  (shape 1 5 2),
  (shape 1 6 1),
  (shape 2 0 6),
  (shape 2 1 5),
  (shape 2 2 4),
  (shape 2 3 3),
  (shape 2 4 2),
  (shape 2 5 1),
  (shape 2 6 0)] := by decide +kernel
lemma A2_6_8Raw_0_0_8 : (A2_6_8Raw (shape 0 0 8)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 0 8) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 0 8)
    (-3517) (-42976) (-107049) w182 w41 w2
    (by decide +kernel) w182_sound w41_sound w2_sound) (by decide +kernel)
lemma A2_6_8Raw_0_1_7 : (A2_6_8Raw (shape 0 1 7)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 1 7) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 1 7)
    (-3517) (-20283) (-63201) w182 w86 w17
    (by decide +kernel) w182_sound w86_sound w17_sound) (by decide +kernel)
lemma A2_6_8Raw_0_2_6 : (A2_6_8Raw (shape 0 2 6)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 2 6) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 2 6)
    (-3517) (-5132) (-31013) w182 w171 w67
    (by decide +kernel) w182_sound w171_sound w67_sound) (by decide +kernel)
lemma A2_6_8Raw_0_3_5 : (A2_6_8Raw (shape 0 3 5)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 3 5) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 3 5)
    (-3517) (0) (-9730) w182 w195 w133
    (by decide +kernel) w182_sound w195_sound w133_sound) (by decide +kernel)
lemma A2_6_8Raw_0_4_4 : (A2_6_8Raw (shape 0 4 4)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 4 4) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 4 4)
    (-3517) (-5132) (0) w182 w171 w195
    (by decide +kernel) w182_sound w171_sound w195_sound) (by decide +kernel)
lemma A2_6_8Raw_0_5_3 : (A2_6_8Raw (shape 0 5 3)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 5 3) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 5 3)
    (-3517) (-20283) (-9730) w182 w86 w133
    (by decide +kernel) w182_sound w86_sound w133_sound) (by decide +kernel)
lemma A2_6_8Raw_0_6_2 : (A2_6_8Raw (shape 0 6 2)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 0 6 2) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 0 6 2)
    (-3517) (-42976) (-31013) w182 w41 w67
    (by decide +kernel) w182_sound w41_sound w67_sound) (by decide +kernel)
lemma A2_6_8Raw_1_0_7 : (A2_6_8Raw (shape 1 0 7)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 0 7) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 0 7)
    (0) (-42976) (-63201) w195 w41 w17
    (by decide +kernel) w195_sound w41_sound w17_sound) (by decide +kernel)
lemma A2_6_8Raw_1_1_6 : (A2_6_8Raw (shape 1 1 6)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 1 6) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 1 6)
    (0) (-20283) (-31013) w195 w86 w67
    (by decide +kernel) w195_sound w86_sound w67_sound) (by decide +kernel)
lemma A2_6_8Raw_1_2_5 : (A2_6_8Raw (shape 1 2 5)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 2 5) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 2 5)
    (0) (-5132) (-9730) w195 w171 w133
    (by decide +kernel) w195_sound w171_sound w133_sound) (by decide +kernel)
lemma A2_6_8Raw_1_3_4 : (A2_6_8Raw (shape 1 3 4)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 3 4) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 3 4)
    (0) (0) (0) w195 w195 w195
    (by decide +kernel) w195_sound w195_sound w195_sound) (by decide +kernel)
lemma A2_6_8Raw_1_4_3 : (A2_6_8Raw (shape 1 4 3)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 4 3) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 4 3)
    (0) (-5132) (-9730) w195 w171 w133
    (by decide +kernel) w195_sound w171_sound w133_sound) (by decide +kernel)
lemma A2_6_8Raw_1_5_2 : (A2_6_8Raw (shape 1 5 2)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 5 2) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 5 2)
    (0) (-20283) (-31013) w195 w86 w67
    (by decide +kernel) w195_sound w86_sound w67_sound) (by decide +kernel)
lemma A2_6_8Raw_1_6_1 : (A2_6_8Raw (shape 1 6 1)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 1 6 1) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 1 6 1)
    (0) (-42976) (-63201) w195 w41 w17
    (by decide +kernel) w195_sound w41_sound w17_sound) (by decide +kernel)
lemma A2_6_8Raw_2_0_6 : (A2_6_8Raw (shape 2 0 6)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 0 6) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 0 6)
    (-3517) (-42976) (-31013) w182 w41 w67
    (by decide +kernel) w182_sound w41_sound w67_sound) (by decide +kernel)
lemma A2_6_8Raw_2_1_5 : (A2_6_8Raw (shape 2 1 5)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 1 5) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 1 5)
    (-3517) (-20283) (-9730) w182 w86 w133
    (by decide +kernel) w182_sound w86_sound w133_sound) (by decide +kernel)
lemma A2_6_8Raw_2_2_4 : (A2_6_8Raw (shape 2 2 4)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 2 4) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 2 4)
    (-3517) (-5132) (0) w182 w171 w195
    (by decide +kernel) w182_sound w171_sound w195_sound) (by decide +kernel)
lemma A2_6_8Raw_2_3_3 : (A2_6_8Raw (shape 2 3 3)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 3 3) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 3 3)
    (-3517) (0) (-9730) w182 w195 w133
    (by decide +kernel) w182_sound w195_sound w133_sound) (by decide +kernel)
lemma A2_6_8Raw_2_4_2 : (A2_6_8Raw (shape 2 4 2)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 4 2) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 4 2)
    (-3517) (-5132) (-31013) w182 w171 w67
    (by decide +kernel) w182_sound w171_sound w67_sound) (by decide +kernel)
lemma A2_6_8Raw_2_5_1 : (A2_6_8Raw (shape 2 5 1)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 5 1) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 5 1)
    (-3517) (-20283) (-63201) w182 w86 w17
    (by decide +kernel) w182_sound w86_sound w17_sound) (by decide +kernel)
lemma A2_6_8Raw_2_6_0 : (A2_6_8Raw (shape 2 6 0)).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) (shape 2 6 0) : ℝ) := by
  exact contains_sound (splitWeight_three_enclosed positiveInitial tableP (shape 2 6 8) (shape 2 6 0)
    (-3517) (-42976) (-107049) w182 w41 w2
    (by decide +kernel) w182_sound w41_sound w2_sound) (by decide +kernel)
lemma A2_6_8Raw_sound (u : Shape) (hu : u ∈ below (shape 2 6 8)) :
    (A2_6_8Raw u).Encloses (splitWeight positiveInitial tableP (shape 2 6 8) u : ℝ) := by
  rw [A2_6_8_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A2_6_8Raw_0_0_8
  · exact A2_6_8Raw_0_1_7
  · exact A2_6_8Raw_0_2_6
  · exact A2_6_8Raw_0_3_5
  · exact A2_6_8Raw_0_4_4
  · exact A2_6_8Raw_0_5_3
  · exact A2_6_8Raw_0_6_2
  · exact A2_6_8Raw_1_0_7
  · exact A2_6_8Raw_1_1_6
  · exact A2_6_8Raw_1_2_5
  · exact A2_6_8Raw_1_3_4
  · exact A2_6_8Raw_1_4_3
  · exact A2_6_8Raw_1_5_2
  · exact A2_6_8Raw_1_6_1
  · exact A2_6_8Raw_2_0_6
  · exact A2_6_8Raw_2_1_5
  · exact A2_6_8Raw_2_2_4
  · exact A2_6_8Raw_2_3_3
  · exact A2_6_8Raw_2_4_2
  · exact A2_6_8Raw_2_5_1
  · exact A2_6_8Raw_2_6_0
lemma A2_6_8Den_sound : A2_6_8Den.Encloses (((below (shape 2 6 8)).map (splitWeight positiveInitial tableP (shape 2 6 8))).sum : ℝ) := by
  exact contains_sound (list_cast_enclosed (below (shape 2 6 8)) A2_6_8Raw (splitWeight positiveInitial tableP (shape 2 6 8)) A2_6_8Raw_sound) (by decide +kernel)
lemma A2_6_8Den_positive : 0 < A2_6_8Den.lower := by decide +kernel
lemma A2_6_8Law_check_0_0_8 : contains (.mul (A2_6_8Raw (shape 0 0 8)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 0 8)) = true := by decide +kernel
lemma A2_6_8Law_check_0_1_7 : contains (.mul (A2_6_8Raw (shape 0 1 7)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 1 7)) = true := by decide +kernel
lemma A2_6_8Law_check_0_2_6 : contains (.mul (A2_6_8Raw (shape 0 2 6)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 2 6)) = true := by decide +kernel
lemma A2_6_8Law_check_0_3_5 : contains (.mul (A2_6_8Raw (shape 0 3 5)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 3 5)) = true := by decide +kernel
lemma A2_6_8Law_check_0_4_4 : contains (.mul (A2_6_8Raw (shape 0 4 4)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 4 4)) = true := by decide +kernel
lemma A2_6_8Law_check_0_5_3 : contains (.mul (A2_6_8Raw (shape 0 5 3)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 5 3)) = true := by decide +kernel
lemma A2_6_8Law_check_0_6_2 : contains (.mul (A2_6_8Raw (shape 0 6 2)) (.inv A2_6_8Den)) (A2_6_8Table (shape 0 6 2)) = true := by decide +kernel
lemma A2_6_8Law_check_1_0_7 : contains (.mul (A2_6_8Raw (shape 1 0 7)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 0 7)) = true := by decide +kernel
lemma A2_6_8Law_check_1_1_6 : contains (.mul (A2_6_8Raw (shape 1 1 6)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 1 6)) = true := by decide +kernel
lemma A2_6_8Law_check_1_2_5 : contains (.mul (A2_6_8Raw (shape 1 2 5)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 2 5)) = true := by decide +kernel
lemma A2_6_8Law_check_1_3_4 : contains (.mul (A2_6_8Raw (shape 1 3 4)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 3 4)) = true := by decide +kernel
lemma A2_6_8Law_check_1_4_3 : contains (.mul (A2_6_8Raw (shape 1 4 3)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 4 3)) = true := by decide +kernel
lemma A2_6_8Law_check_1_5_2 : contains (.mul (A2_6_8Raw (shape 1 5 2)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 5 2)) = true := by decide +kernel
lemma A2_6_8Law_check_1_6_1 : contains (.mul (A2_6_8Raw (shape 1 6 1)) (.inv A2_6_8Den)) (A2_6_8Table (shape 1 6 1)) = true := by decide +kernel
lemma A2_6_8Law_check_2_0_6 : contains (.mul (A2_6_8Raw (shape 2 0 6)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 0 6)) = true := by decide +kernel
lemma A2_6_8Law_check_2_1_5 : contains (.mul (A2_6_8Raw (shape 2 1 5)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 1 5)) = true := by decide +kernel
lemma A2_6_8Law_check_2_2_4 : contains (.mul (A2_6_8Raw (shape 2 2 4)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 2 4)) = true := by decide +kernel
lemma A2_6_8Law_check_2_3_3 : contains (.mul (A2_6_8Raw (shape 2 3 3)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 3 3)) = true := by decide +kernel
lemma A2_6_8Law_check_2_4_2 : contains (.mul (A2_6_8Raw (shape 2 4 2)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 4 2)) = true := by decide +kernel
lemma A2_6_8Law_check_2_5_1 : contains (.mul (A2_6_8Raw (shape 2 5 1)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 5 1)) = true := by decide +kernel
lemma A2_6_8Law_check_2_6_0 : contains (.mul (A2_6_8Raw (shape 2 6 0)) (.inv A2_6_8Den)) (A2_6_8Table (shape 2 6 0)) = true := by decide +kernel
lemma A2_6_8Law_check (u : Shape) (hu : u ∈ below (shape 2 6 8)) :
    contains (.mul (A2_6_8Raw u) (.inv A2_6_8Den)) (A2_6_8Table u) = true := by
  rw [A2_6_8_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A2_6_8Law_check_0_0_8
  · exact A2_6_8Law_check_0_1_7
  · exact A2_6_8Law_check_0_2_6
  · exact A2_6_8Law_check_0_3_5
  · exact A2_6_8Law_check_0_4_4
  · exact A2_6_8Law_check_0_5_3
  · exact A2_6_8Law_check_0_6_2
  · exact A2_6_8Law_check_1_0_7
  · exact A2_6_8Law_check_1_1_6
  · exact A2_6_8Law_check_1_2_5
  · exact A2_6_8Law_check_1_3_4
  · exact A2_6_8Law_check_1_4_3
  · exact A2_6_8Law_check_1_5_2
  · exact A2_6_8Law_check_1_6_1
  · exact A2_6_8Law_check_2_0_6
  · exact A2_6_8Law_check_2_1_5
  · exact A2_6_8Law_check_2_2_4
  · exact A2_6_8Law_check_2_3_3
  · exact A2_6_8Law_check_2_4_2
  · exact A2_6_8Law_check_2_5_1
  · exact A2_6_8Law_check_2_6_0
lemma A2_6_8Law_sound_oai (u : Shape) :
    (A2_6_8Law u).Encloses (stageALaw (shape 2 6 8) u : ℝ) := by
  by_cases hu : u ∈ below (shape 2 6 8)
  · have h := contains_sound (Ball.mul_sound (A2_6_8Raw_sound u hu)
      (Ball.inv_sound A2_6_8Den_sound A2_6_8Den_positive)) (A2_6_8Law_check u hu)
    simpa only [A2_6_8Law, hu, ite_true, if_true, stageALaw, splitLaw,
      Rat.cast_div, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv] using h
  · simp only [A2_6_8Law, hu, ite_false, if_false, stageALaw, splitLaw, Rat.cast_zero]
    simpa only [Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.A2_6_8Law_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.A2_6_8Law_sound_oai
