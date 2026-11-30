-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB4_1_3I2Singleton_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T07:37:06.095165+00:00
-- url     : https://prove2.me/submissions/6a7fef9a-4f53-4062-ae84-a4fe8b1801a4

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_fa.hex_52.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_B4_1_3Den_sound
import Theorems.hex_2c.hex_72.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_B4_1_3Raw_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_CertificatesReplay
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

theorem add_sound {a b : Ball} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  unfold Encloses add
  simp only [Rat.cast_add]
  calc
    _ = |(x - (a.center : ℝ)) + (y - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |x - (a.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

theorem neg_sound {a : Ball} {x : ℝ} (hx : a.Encloses x) :
    (neg a).Encloses (-x) := by
  simpa only [Encloses, neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm] using hx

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

end MatrixMultiplication.AllFieldCertificates.Replay

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SparseContraction
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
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

lemma listSumBall_sound {α : Type*} (xs : List α) (b : α → Ball) (v : α → ℝ)
    (h : ∀ x ∈ xs, (b x).Encloses (v x)) :
    (listSumBall xs b).Encloses ((xs.map v).sum) := by
  induction xs with
  | nil => simpa [listSumBall] using Ball.exact_sound 0
  | cons x xs ih =>
    simpa only [listSumBall, List.foldr_cons, List.map_cons, List.sum_cons] using
      Ball.add_sound (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma finSumBall_sound (n : ℕ) (b : Fin n → Ball) (v : Fin n → ℝ)
    (h : ∀ i, (b i).Encloses (v i)) :
    (finSumBall n b).Encloses (∑ i, v i) := by
  induction n with
  | zero => simpa [finSumBall] using Ball.exact_sound 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact Ball.add_sound (h 0) (ih _ _ (fun i => h i.succ))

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

lemma entropyTerm_zero_ball {p : ℝ} (hp : (Ball.exact 0).Encloses p) :
    (Ball.exact 0).Encloses (Foundation.entropyTerm p) := by
  have hb := Ball.bounds hp
  have h : p = 0 := by norm_num [Ball.lower, Ball.upper, Ball.exact] at hb <;> linarith
  simp only [h, Foundation.entropyTerm, neg_zero, zero_mul]
  simpa only [Rat.cast_zero] using Ball.exact_sound 0

lemma log_exact_one_ball {p : ℝ} (hp : (Ball.exact 1).Encloses p) :
    (Ball.exact 0).Encloses (Real.log p) := by
  have hb := Ball.bounds hp
  have h : p = 1 := by norm_num [Ball.lower, Ball.upper, Ball.exact] at hb <;> linarith
  rw [h, Real.log_one]
  simpa only [Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators

lemma exact_rat_enclosed {q r : ℚ} (h : q = r) : (Ball.exact q).Encloses (r : ℝ) := by
  rw [h]
  exact Ball.exact_sound r

lemma entropyFin_enclosed (n : ℕ) (p : Fin n → ℝ) (bs : Fin n → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (finSumBall n bs).Encloses (Foundation.finiteEntropy p) :=
  finSumBall_sound n _ _ h

lemma homogeneous_enclosed {A : Type*} [Fintype A] (p : A → ℝ)
    {b e : Ball} (hb : b.Encloses (Foundation.entropyTerm (∑ a, p a)))
    (he : e.Encloses (Foundation.finiteEntropy p)) :
    (Ball.add (Ball.neg b) e).Encloses (homogeneousEntropy p) := by
  convert Ball.add_sound (Ball.neg_sound hb) he using 1
  all_goals try with_reducible_and_instances rfl
  simp only [homogeneousEntropy, Foundation.entropyTerm, neg_mul, neg_neg]

lemma singletonBall_sound {A : Type*} [Fintype A] (support : List Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (priority : Placement) (position : Fin 3)
    (be : Shape → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (he : ∀ u ∈ support, designated priority position u →
      (be u).Encloses (homogeneousEntropy (q u))) :
    (singletonBall support bs priority position be).Encloses
      (singletonEntropy support p priority position q) := by
  apply listSumBall_sound
  intro u hu
  by_cases hk : designated priority position u
  · simpa only [hk, ite_true, if_true] using Ball.mul_sound (hp u hu) (he u hu hk)
  · simpa only [hk, ite_false, if_false, Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_LittleB1_3_4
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
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma shapes4_list : shapes 4 = [
  (shape 0 0 4),
  (shape 0 1 3),
  (shape 0 2 2),
  (shape 0 3 1),
  (shape 0 4 0),
  (shape 1 0 3),
  (shape 1 1 2),
  (shape 1 2 1),
  (shape 1 3 0),
  (shape 2 0 2),
  (shape 2 1 1),
  (shape 2 2 0),
  (shape 3 0 1),
  (shape 3 1 0),
  (shape 4 0 0)] := by decide +kernel

end MatrixMultiplication.NativeNumerics

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_Terminal4_1_3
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
lemma B4_1_3_below : below (shape 4 1 3) = [
  (shape 0 1 3),
  (shape 1 0 3),
  (shape 1 1 2),
  (shape 2 0 2),
  (shape 2 1 1),
  (shape 3 0 1),
  (shape 3 1 0),
  (shape 4 0 0)] := by decide +kernel
lemma B4_1_3Den_positive : 0 < B4_1_3Den.lower := by decide +kernel
lemma B4_1_3Law_check_0_1_3 : contains (.mul (B4_1_3Raw (shape 0 1 3)) (.inv B4_1_3Den)) (B4_1_3Table (shape 0 1 3)) = true := by decide +kernel
lemma B4_1_3Law_check_1_0_3 : contains (.mul (B4_1_3Raw (shape 1 0 3)) (.inv B4_1_3Den)) (B4_1_3Table (shape 1 0 3)) = true := by decide +kernel
lemma B4_1_3Law_check_1_1_2 : contains (.mul (B4_1_3Raw (shape 1 1 2)) (.inv B4_1_3Den)) (B4_1_3Table (shape 1 1 2)) = true := by decide +kernel
lemma B4_1_3Law_check_2_0_2 : contains (.mul (B4_1_3Raw (shape 2 0 2)) (.inv B4_1_3Den)) (B4_1_3Table (shape 2 0 2)) = true := by decide +kernel
lemma B4_1_3Law_check_2_1_1 : contains (.mul (B4_1_3Raw (shape 2 1 1)) (.inv B4_1_3Den)) (B4_1_3Table (shape 2 1 1)) = true := by decide +kernel
lemma B4_1_3Law_check_3_0_1 : contains (.mul (B4_1_3Raw (shape 3 0 1)) (.inv B4_1_3Den)) (B4_1_3Table (shape 3 0 1)) = true := by decide +kernel
lemma B4_1_3Law_check_3_1_0 : contains (.mul (B4_1_3Raw (shape 3 1 0)) (.inv B4_1_3Den)) (B4_1_3Table (shape 3 1 0)) = true := by decide +kernel
lemma B4_1_3Law_check_4_0_0 : contains (.mul (B4_1_3Raw (shape 4 0 0)) (.inv B4_1_3Den)) (B4_1_3Table (shape 4 0 0)) = true := by decide +kernel
lemma B4_1_3Law_check (u : Shape) (hu : u ∈ below (shape 4 1 3)) :
    contains (.mul (B4_1_3Raw u) (.inv B4_1_3Den)) (B4_1_3Table u) = true := by
  rw [B4_1_3_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact B4_1_3Law_check_0_1_3
  · exact B4_1_3Law_check_1_0_3
  · exact B4_1_3Law_check_1_1_2
  · exact B4_1_3Law_check_2_0_2
  · exact B4_1_3Law_check_2_1_1
  · exact B4_1_3Law_check_3_0_1
  · exact B4_1_3Law_check_3_1_0
  · exact B4_1_3Law_check_4_0_0
lemma B4_1_3Law_sound (u : Shape) :
    (B4_1_3Law u).Encloses (stageBLaw (shape 4 1 3) u : ℝ) := by
  by_cases hu : u ∈ below (shape 4 1 3)
  · have h := contains_sound (Ball.mul_sound (B4_1_3Raw_sound u hu)
      (Ball.inv_sound B4_1_3Den_sound B4_1_3Den_positive)) (B4_1_3Law_check u hu)
    simpa only [B4_1_3Law, hu, ite_true, if_true, stageBLaw, splitLaw,
      Rat.cast_div, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv] using h
  · simp only [B4_1_3Law, hu, ite_false, if_false, stageBLaw, splitLaw, Rat.cast_zero]
    simpa only [Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma B4_1_3Binary_eq (u : Shape) (hu : u ∈ shapes 4) :
    binaryParameter (shape 4 1 3) u = B4_1_3Binary u := by
  rw [shapes4_list] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma B4_1_3Little_sound (u : Shape) (w : Fin 3) (i : Fin 6) :
    (B4_1_3Little u w i).Encloses (littleLaw (shape 4 1 3) u w i : ℝ) := by
  by_cases hu : u ∈ shapes 4
  · simp only [B4_1_3Little, hu, ite_true, if_true]
    apply exact_rat_enclosed
    simp only [B4_1_3LittleRat, littleLaw, B4_1_3Binary_eq u hu]
  · simp only [B4_1_3Little, hu, ite_false, if_false]
    exact Ball.exact_sound _

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityB_CapB4_1_3I2
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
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
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma CB4_1_3I2S1_0_3E_1Log_sound : CB4_1_3I2S1_0_3E_1Log.Encloses (Real.log (CB4_1_3I2S1_0_3Value (1 : Fin 6))) := by
  exact log_exact_one_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (1 : Fin 6))
lemma CB4_1_3I2S1_0_3E_1_sound : CB4_1_3I2S1_0_3E_1.Encloses (Foundation.entropyTerm (CB4_1_3I2S1_0_3Value (1 : Fin 6))) := by
  exact contains_sound (entropyTerm_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (1 : Fin 6)) CB4_1_3I2S1_0_3E_1Log_sound) (by decide +kernel)
lemma CB4_1_3I2S1_0_3Terms_sound (a : Fin 6) :
    (CB4_1_3I2S1_0_3Terms a).Encloses (Foundation.entropyTerm (CB4_1_3I2S1_0_3Value a)) := by
  fin_cases a
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (0 : Fin 6)))
  · exact CB4_1_3I2S1_0_3E_1_sound
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (2 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (3 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) (5 : Fin 6)))
lemma CB4_1_3I2S1_0_3Entropy_sound : CB4_1_3I2S1_0_3Entropy.Encloses (Foundation.finiteEntropy CB4_1_3I2S1_0_3Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB4_1_3I2S1_0_3Value CB4_1_3I2S1_0_3Terms CB4_1_3I2S1_0_3Terms_sound) (by decide +kernel)
lemma CB4_1_3I2S1_0_3Mass_sound : CB4_1_3I2S1_0_3Mass.Encloses (∑ a, CB4_1_3I2S1_0_3Value a) := by
  exact contains_sound (finSumBall_sound 6 (B4_1_3Little (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2)) CB4_1_3I2S1_0_3Value (B4_1_3Little_sound (shape 1 0 3) ((stageBPriority (shape 4 1 3)) 2))) (by decide +kernel)
lemma CB4_1_3I2S1_0_3MassTermLog_sound : CB4_1_3I2S1_0_3MassTermLog.Encloses (Real.log ((∑ a, CB4_1_3I2S1_0_3Value a))) := by
  exact log_exact_one_ball (CB4_1_3I2S1_0_3Mass_sound)
lemma CB4_1_3I2S1_0_3MassTerm_sound : CB4_1_3I2S1_0_3MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB4_1_3I2S1_0_3Value a))) := by
  exact contains_sound (entropyTerm_ball (CB4_1_3I2S1_0_3Mass_sound) CB4_1_3I2S1_0_3MassTermLog_sound) (by decide +kernel)
lemma CB4_1_3I2S1_0_3H_sound : CB4_1_3I2S1_0_3H.Encloses (homogeneousEntropy CB4_1_3I2S1_0_3Value) := by
  exact contains_sound (homogeneous_enclosed CB4_1_3I2S1_0_3Value CB4_1_3I2S1_0_3MassTerm_sound CB4_1_3I2S1_0_3Entropy_sound) (by decide +kernel)
lemma CB4_1_3I2S2_0_2E_2Log_sound : CB4_1_3I2S2_0_2E_2Log.Encloses (Real.log (CB4_1_3I2S2_0_2Value (2 : Fin 6))) := by
  exact checkLog_sound logTwoBall_sound ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (2 : Fin 6)) (w := CB4_1_3I2S2_0_2E_2LogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CB4_1_3I2S2_0_2E_2_sound : CB4_1_3I2S2_0_2E_2.Encloses (Foundation.entropyTerm (CB4_1_3I2S2_0_2Value (2 : Fin 6))) := by
  exact contains_sound (entropyTerm_ball ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (2 : Fin 6)) CB4_1_3I2S2_0_2E_2Log_sound) (by decide +kernel)
lemma CB4_1_3I2S2_0_2E_3Log_sound : CB4_1_3I2S2_0_2E_3Log.Encloses (Real.log (CB4_1_3I2S2_0_2Value (3 : Fin 6))) := by
  exact checkLog_sound logTwoBall_sound ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (3 : Fin 6)) (w := CB4_1_3I2S2_0_2E_3LogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CB4_1_3I2S2_0_2E_3_sound : CB4_1_3I2S2_0_2E_3.Encloses (Foundation.entropyTerm (CB4_1_3I2S2_0_2Value (3 : Fin 6))) := by
  exact contains_sound (entropyTerm_ball ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (3 : Fin 6)) CB4_1_3I2S2_0_2E_3Log_sound) (by decide +kernel)
lemma CB4_1_3I2S2_0_2Terms_sound (a : Fin 6) :
    (CB4_1_3I2S2_0_2Terms a).Encloses (Foundation.entropyTerm (CB4_1_3I2S2_0_2Value a)) := by
  fin_cases a
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (0 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (1 : Fin 6)))
  · exact CB4_1_3I2S2_0_2E_2_sound
  · exact CB4_1_3I2S2_0_2E_3_sound
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) (5 : Fin 6)))
lemma CB4_1_3I2S2_0_2Entropy_sound : CB4_1_3I2S2_0_2Entropy.Encloses (Foundation.finiteEntropy CB4_1_3I2S2_0_2Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB4_1_3I2S2_0_2Value CB4_1_3I2S2_0_2Terms CB4_1_3I2S2_0_2Terms_sound) (by decide +kernel)
lemma CB4_1_3I2S2_0_2Mass_sound : CB4_1_3I2S2_0_2Mass.Encloses (∑ a, CB4_1_3I2S2_0_2Value a) := by
  exact contains_sound (finSumBall_sound 6 (B4_1_3Little (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2)) CB4_1_3I2S2_0_2Value (B4_1_3Little_sound (shape 2 0 2) ((stageBPriority (shape 4 1 3)) 2))) (by decide +kernel)
lemma CB4_1_3I2S2_0_2MassTermLog_sound : CB4_1_3I2S2_0_2MassTermLog.Encloses (Real.log ((∑ a, CB4_1_3I2S2_0_2Value a))) := by
  exact log_exact_one_ball (CB4_1_3I2S2_0_2Mass_sound)
lemma CB4_1_3I2S2_0_2MassTerm_sound : CB4_1_3I2S2_0_2MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB4_1_3I2S2_0_2Value a))) := by
  exact contains_sound (entropyTerm_ball (CB4_1_3I2S2_0_2Mass_sound) CB4_1_3I2S2_0_2MassTermLog_sound) (by decide +kernel)
lemma CB4_1_3I2S2_0_2H_sound : CB4_1_3I2S2_0_2H.Encloses (homogeneousEntropy CB4_1_3I2S2_0_2Value) := by
  exact contains_sound (homogeneous_enclosed CB4_1_3I2S2_0_2Value CB4_1_3I2S2_0_2MassTerm_sound CB4_1_3I2S2_0_2Entropy_sound) (by decide +kernel)
lemma CB4_1_3I2S3_0_1E_4Log_sound : CB4_1_3I2S3_0_1E_4Log.Encloses (Real.log (CB4_1_3I2S3_0_1Value (4 : Fin 6))) := by
  exact log_exact_one_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6))
lemma CB4_1_3I2S3_0_1E_4_sound : CB4_1_3I2S3_0_1E_4.Encloses (Foundation.entropyTerm (CB4_1_3I2S3_0_1Value (4 : Fin 6))) := by
  exact contains_sound (entropyTerm_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6)) CB4_1_3I2S3_0_1E_4Log_sound) (by decide +kernel)
lemma CB4_1_3I2S3_0_1Terms_sound (a : Fin 6) :
    (CB4_1_3I2S3_0_1Terms a).Encloses (Foundation.entropyTerm (CB4_1_3I2S3_0_1Value a)) := by
  fin_cases a
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (0 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (1 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (2 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (3 : Fin 6)))
  · exact CB4_1_3I2S3_0_1E_4_sound
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) (5 : Fin 6)))
lemma CB4_1_3I2S3_0_1Entropy_sound : CB4_1_3I2S3_0_1Entropy.Encloses (Foundation.finiteEntropy CB4_1_3I2S3_0_1Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB4_1_3I2S3_0_1Value CB4_1_3I2S3_0_1Terms CB4_1_3I2S3_0_1Terms_sound) (by decide +kernel)
lemma CB4_1_3I2S3_0_1Mass_sound : CB4_1_3I2S3_0_1Mass.Encloses (∑ a, CB4_1_3I2S3_0_1Value a) := by
  exact contains_sound (finSumBall_sound 6 (B4_1_3Little (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2)) CB4_1_3I2S3_0_1Value (B4_1_3Little_sound (shape 3 0 1) ((stageBPriority (shape 4 1 3)) 2))) (by decide +kernel)
lemma CB4_1_3I2S3_0_1MassTermLog_sound : CB4_1_3I2S3_0_1MassTermLog.Encloses (Real.log ((∑ a, CB4_1_3I2S3_0_1Value a))) := by
  exact log_exact_one_ball (CB4_1_3I2S3_0_1Mass_sound)
lemma CB4_1_3I2S3_0_1MassTerm_sound : CB4_1_3I2S3_0_1MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB4_1_3I2S3_0_1Value a))) := by
  exact contains_sound (entropyTerm_ball (CB4_1_3I2S3_0_1Mass_sound) CB4_1_3I2S3_0_1MassTermLog_sound) (by decide +kernel)
lemma CB4_1_3I2S3_0_1H_sound : CB4_1_3I2S3_0_1H.Encloses (homogeneousEntropy CB4_1_3I2S3_0_1Value) := by
  exact contains_sound (homogeneous_enclosed CB4_1_3I2S3_0_1Value CB4_1_3I2S3_0_1MassTerm_sound CB4_1_3I2S3_0_1Entropy_sound) (by decide +kernel)
lemma CB4_1_3I2S3_1_0E_4Log_sound : CB4_1_3I2S3_1_0E_4Log.Encloses (Real.log (CB4_1_3I2S3_1_0Value (4 : Fin 6))) := by
  exact log_exact_one_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6))
lemma CB4_1_3I2S3_1_0E_4_sound : CB4_1_3I2S3_1_0E_4.Encloses (Foundation.entropyTerm (CB4_1_3I2S3_1_0Value (4 : Fin 6))) := by
  exact contains_sound (entropyTerm_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6)) CB4_1_3I2S3_1_0E_4Log_sound) (by decide +kernel)
lemma CB4_1_3I2S3_1_0Terms_sound (a : Fin 6) :
    (CB4_1_3I2S3_1_0Terms a).Encloses (Foundation.entropyTerm (CB4_1_3I2S3_1_0Value a)) := by
  fin_cases a
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (0 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (1 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (2 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (3 : Fin 6)))
  · exact CB4_1_3I2S3_1_0E_4_sound
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) (5 : Fin 6)))
lemma CB4_1_3I2S3_1_0Entropy_sound : CB4_1_3I2S3_1_0Entropy.Encloses (Foundation.finiteEntropy CB4_1_3I2S3_1_0Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB4_1_3I2S3_1_0Value CB4_1_3I2S3_1_0Terms CB4_1_3I2S3_1_0Terms_sound) (by decide +kernel)
lemma CB4_1_3I2S3_1_0Mass_sound : CB4_1_3I2S3_1_0Mass.Encloses (∑ a, CB4_1_3I2S3_1_0Value a) := by
  exact contains_sound (finSumBall_sound 6 (B4_1_3Little (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2)) CB4_1_3I2S3_1_0Value (B4_1_3Little_sound (shape 3 1 0) ((stageBPriority (shape 4 1 3)) 2))) (by decide +kernel)
lemma CB4_1_3I2S3_1_0MassTermLog_sound : CB4_1_3I2S3_1_0MassTermLog.Encloses (Real.log ((∑ a, CB4_1_3I2S3_1_0Value a))) := by
  exact log_exact_one_ball (CB4_1_3I2S3_1_0Mass_sound)
lemma CB4_1_3I2S3_1_0MassTerm_sound : CB4_1_3I2S3_1_0MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB4_1_3I2S3_1_0Value a))) := by
  exact contains_sound (entropyTerm_ball (CB4_1_3I2S3_1_0Mass_sound) CB4_1_3I2S3_1_0MassTermLog_sound) (by decide +kernel)
lemma CB4_1_3I2S3_1_0H_sound : CB4_1_3I2S3_1_0H.Encloses (homogeneousEntropy CB4_1_3I2S3_1_0Value) := by
  exact contains_sound (homogeneous_enclosed CB4_1_3I2S3_1_0Value CB4_1_3I2S3_1_0MassTerm_sound CB4_1_3I2S3_1_0Entropy_sound) (by decide +kernel)
lemma CB4_1_3I2S4_0_0E_5Log_sound : CB4_1_3I2S4_0_0E_5Log.Encloses (Real.log (CB4_1_3I2S4_0_0Value (5 : Fin 6))) := by
  exact log_exact_one_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (5 : Fin 6))
lemma CB4_1_3I2S4_0_0E_5_sound : CB4_1_3I2S4_0_0E_5.Encloses (Foundation.entropyTerm (CB4_1_3I2S4_0_0Value (5 : Fin 6))) := by
  exact contains_sound (entropyTerm_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (5 : Fin 6)) CB4_1_3I2S4_0_0E_5Log_sound) (by decide +kernel)
lemma CB4_1_3I2S4_0_0Terms_sound (a : Fin 6) :
    (CB4_1_3I2S4_0_0Terms a).Encloses (Foundation.entropyTerm (CB4_1_3I2S4_0_0Value a)) := by
  fin_cases a
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (0 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (1 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (2 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (3 : Fin 6)))
  · exact (entropyTerm_zero_ball ((B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) (4 : Fin 6)))
  · exact CB4_1_3I2S4_0_0E_5_sound
lemma CB4_1_3I2S4_0_0Entropy_sound : CB4_1_3I2S4_0_0Entropy.Encloses (Foundation.finiteEntropy CB4_1_3I2S4_0_0Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB4_1_3I2S4_0_0Value CB4_1_3I2S4_0_0Terms CB4_1_3I2S4_0_0Terms_sound) (by decide +kernel)
lemma CB4_1_3I2S4_0_0Mass_sound : CB4_1_3I2S4_0_0Mass.Encloses (∑ a, CB4_1_3I2S4_0_0Value a) := by
  exact contains_sound (finSumBall_sound 6 (B4_1_3Little (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2)) CB4_1_3I2S4_0_0Value (B4_1_3Little_sound (shape 4 0 0) ((stageBPriority (shape 4 1 3)) 2))) (by decide +kernel)
lemma CB4_1_3I2S4_0_0MassTermLog_sound : CB4_1_3I2S4_0_0MassTermLog.Encloses (Real.log ((∑ a, CB4_1_3I2S4_0_0Value a))) := by
  exact log_exact_one_ball (CB4_1_3I2S4_0_0Mass_sound)
lemma CB4_1_3I2S4_0_0MassTerm_sound : CB4_1_3I2S4_0_0MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB4_1_3I2S4_0_0Value a))) := by
  exact contains_sound (entropyTerm_ball (CB4_1_3I2S4_0_0Mass_sound) CB4_1_3I2S4_0_0MassTermLog_sound) (by decide +kernel)
lemma CB4_1_3I2S4_0_0H_sound : CB4_1_3I2S4_0_0H.Encloses (homogeneousEntropy CB4_1_3I2S4_0_0Value) := by
  exact contains_sound (homogeneous_enclosed CB4_1_3I2S4_0_0Value CB4_1_3I2S4_0_0MassTerm_sound CB4_1_3I2S4_0_0Entropy_sound) (by decide +kernel)
lemma CB4_1_3I2Singles_sound (u : Shape) (hu : u ∈ below (shape 4 1 3))
    (hd : designated (stageBPriority (shape 4 1 3)) 2 u) :
    (CB4_1_3I2Singles u).Encloses (homogeneousEntropy ((fun u a => (littleLaw (shape 4 1 3) u ((stageBPriority (shape 4 1 3)) 2) a : ℝ)) u)) := by
  rw [B4_1_3_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show ¬ designated (stageBPriority (shape 4 1 3)) 2 (shape 0 1 3) by decide +kernel) hd |>.elim
  · exact CB4_1_3I2S1_0_3H_sound
  · exact (show ¬ designated (stageBPriority (shape 4 1 3)) 2 (shape 1 1 2) by decide +kernel) hd |>.elim
  · exact CB4_1_3I2S2_0_2H_sound
  · exact (show ¬ designated (stageBPriority (shape 4 1 3)) 2 (shape 2 1 1) by decide +kernel) hd |>.elim
  · exact CB4_1_3I2S3_0_1H_sound
  · exact CB4_1_3I2S3_1_0H_sound
  · exact CB4_1_3I2S4_0_0H_sound
lemma CB4_1_3I2Singleton_sound_oai : CB4_1_3I2Singleton.Encloses
    (singletonEntropy (below (shape 4 1 3)) (fun u => (stageBLaw (shape 4 1 3) u : ℝ)) (stageBPriority (shape 4 1 3)) 2 (fun u a => (littleLaw (shape 4 1 3) u ((stageBPriority (shape 4 1 3)) 2) a : ℝ))) := by
  exact contains_sound (singletonBall_sound (below (shape 4 1 3)) B4_1_3Law (fun u => (stageBLaw (shape 4 1 3) u : ℝ)) (stageBPriority (shape 4 1 3)) 2
    CB4_1_3I2Singles (fun u a => (littleLaw (shape 4 1 3) u ((stageBPriority (shape 4 1 3)) 2) a : ℝ)) (fun u _ => B4_1_3Law_sound u) CB4_1_3I2Singles_sound) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB4_1_3I2Singleton_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB4_1_3I2Singleton_sound_oai
