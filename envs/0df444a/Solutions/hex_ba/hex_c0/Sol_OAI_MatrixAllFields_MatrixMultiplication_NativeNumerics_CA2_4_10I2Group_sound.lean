-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_4_10I2Group_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T12:18:48.38898+00:00
-- url     : https://prove2.me/submissions/b3116e7d-3a84-4741-bf61-15bbdce5543c

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Definitions.hex_41.hex_ce.Def_OAIQ254M012
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_1b.hex_ff.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A2_4_10Law_sound
import Theorems.hex_72.hex_0f.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_4_10I2Singleton_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball
import Theorems.hex_6a.hex_dd.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_halfTable_sound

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
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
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

lemma product_fin6_enclosed (bs : Fin 6 → Fin 6 → Ball) (v : PairSlot → ℝ)
    (h : ∀ i j, (bs i j).Encloses (v (i,j))) :
    (finSumBall 6 (fun i => finSumBall 6 (bs i))).Encloses (∑ s : PairSlot, v s) := by
  rw [Fintype.sum_prod_type]
  exact finSumBall_sound 6 _ _ (fun i => finSumBall_sound 6 _ _ (h i))

lemma entropyTerm_zero_ball {p : ℝ} (hp : (Ball.exact 0).Encloses p) :
    (Ball.exact 0).Encloses (Foundation.entropyTerm p) := by
  have hb := Ball.bounds hp
  have h : p = 0 := by norm_num [Ball.lower, Ball.upper, Ball.exact] at hb <;> linarith
  simp only [h, Foundation.entropyTerm, neg_zero, zero_mul]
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

lemma pairSumBall_sound (bs : PairSlot → Ball) (v : PairSlot → ℝ)
    (h : ∀ a, (bs a).Encloses (v a)) :
    (pairSumBall bs).Encloses (∑ a, v a) := by
  exact product_fin6_enclosed _ _ (fun i j => h (i,j))

lemma entropyPair_enclosed (p : PairSlot → ℝ) (bs : PairSlot → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (pairSumBall bs).Encloses (Foundation.finiteEntropy p) :=
  pairSumBall_sound _ _ h

lemma homogeneous_enclosed {A : Type*} [Fintype A] (p : A → ℝ)
    {b e : Ball} (hb : b.Encloses (Foundation.entropyTerm (∑ a, p a)))
    (he : e.Encloses (Foundation.finiteEntropy p)) :
    (Ball.add (Ball.neg b) e).Encloses (homogeneousEntropy p) := by
  convert Ball.add_sound (Ball.neg_sound hb) he using 1
  all_goals try with_reducible_and_instances rfl
  simp only [homogeneousEntropy, Foundation.entropyTerm, neg_mul, neg_neg]

lemma residualBall_sound_on {A : Type*} [Fintype A] (support : List Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (priority : Placement) (position : Fin 3)
    (bq : Shape → A → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (hq : ∀ u ∈ support, ∀ a, (bq u a).Encloses (q u a)) (k : Fin 17) (a : A) :
    (residualBall support bs priority position bq k a).Encloses
      (residualLaw support p priority position q k a) := by
  apply listSumBall_sound
  intro u hu
  by_cases hk : ¬ designated priority position u ∧ u (priority position) = k.val
  · simpa only [ite_eq_left hk] using Ball.mul_sound (hp u hu) (hq u hu a)
  · simpa only [hk, ite_false, if_false, Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA2_4_10I2
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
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
lemma CA2_4_10I2R0Raw_sound (a : PairSlot) :
    (CA2_4_10I2R0Raw a).Encloses (CA2_4_10I2R0Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 0 a
lemma CA2_4_10I2R0Certificates_valid :
    CA2_4_10I2R0Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R0P_check : ∀ a : PairSlot, contains (CA2_4_10I2R0Raw a) (CA2_4_10I2R0P a) = true := by
  decide +kernel
lemma CA2_4_10I2R0P_sound (a : PairSlot) :
    (CA2_4_10I2R0P a).Encloses (CA2_4_10I2R0Value a) :=
  contains_sound (CA2_4_10I2R0Raw_sound a) (CA2_4_10I2R0P_check a)
lemma CA2_4_10I2R0Terms_sound (a : PairSlot) :
    (CA2_4_10I2R0Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R0Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R0Certificates_valid
    (CA2_4_10I2R0CertificateIndex a) (CA2_4_10I2R0P_sound a)
lemma CA2_4_10I2R0Entropy_sound : CA2_4_10I2R0Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R0Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R0Value CA2_4_10I2R0Terms CA2_4_10I2R0Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R0Mass_sound : CA2_4_10I2R0Mass.Encloses (∑ a, CA2_4_10I2R0Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R0P CA2_4_10I2R0Value CA2_4_10I2R0P_sound) (by decide +kernel)
lemma CA2_4_10I2R0MassTerm_sound : CA2_4_10I2R0MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R0Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R0Mass_sound)
lemma CA2_4_10I2R0H_sound : CA2_4_10I2R0H.Encloses (homogeneousEntropy CA2_4_10I2R0Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R0Value CA2_4_10I2R0MassTerm_sound CA2_4_10I2R0Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R1Raw_sound (a : PairSlot) :
    (CA2_4_10I2R1Raw a).Encloses (CA2_4_10I2R1Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 1 a
lemma CA2_4_10I2R1Certificates_valid :
    CA2_4_10I2R1Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R1P_check : ∀ a : PairSlot, contains (CA2_4_10I2R1Raw a) (CA2_4_10I2R1P a) = true := by
  decide +kernel
lemma CA2_4_10I2R1P_sound (a : PairSlot) :
    (CA2_4_10I2R1P a).Encloses (CA2_4_10I2R1Value a) :=
  contains_sound (CA2_4_10I2R1Raw_sound a) (CA2_4_10I2R1P_check a)
lemma CA2_4_10I2R1Terms_sound (a : PairSlot) :
    (CA2_4_10I2R1Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R1Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R1Certificates_valid
    (CA2_4_10I2R1CertificateIndex a) (CA2_4_10I2R1P_sound a)
lemma CA2_4_10I2R1Entropy_sound : CA2_4_10I2R1Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R1Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R1Value CA2_4_10I2R1Terms CA2_4_10I2R1Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R1Mass_sound : CA2_4_10I2R1Mass.Encloses (∑ a, CA2_4_10I2R1Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R1P CA2_4_10I2R1Value CA2_4_10I2R1P_sound) (by decide +kernel)
lemma CA2_4_10I2R1MassTerm_sound : CA2_4_10I2R1MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R1Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R1Mass_sound)
lemma CA2_4_10I2R1H_sound : CA2_4_10I2R1H.Encloses (homogeneousEntropy CA2_4_10I2R1Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R1Value CA2_4_10I2R1MassTerm_sound CA2_4_10I2R1Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R2Raw_sound (a : PairSlot) :
    (CA2_4_10I2R2Raw a).Encloses (CA2_4_10I2R2Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 2 a
lemma CA2_4_10I2R2Certificates_valid :
    CA2_4_10I2R2Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R2P_check : ∀ a : PairSlot, contains (CA2_4_10I2R2Raw a) (CA2_4_10I2R2P a) = true := by
  decide +kernel
lemma CA2_4_10I2R2P_sound (a : PairSlot) :
    (CA2_4_10I2R2P a).Encloses (CA2_4_10I2R2Value a) :=
  contains_sound (CA2_4_10I2R2Raw_sound a) (CA2_4_10I2R2P_check a)
lemma CA2_4_10I2R2Terms_sound (a : PairSlot) :
    (CA2_4_10I2R2Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R2Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R2Certificates_valid
    (CA2_4_10I2R2CertificateIndex a) (CA2_4_10I2R2P_sound a)
lemma CA2_4_10I2R2Entropy_sound : CA2_4_10I2R2Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R2Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R2Value CA2_4_10I2R2Terms CA2_4_10I2R2Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R2Mass_sound : CA2_4_10I2R2Mass.Encloses (∑ a, CA2_4_10I2R2Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R2P CA2_4_10I2R2Value CA2_4_10I2R2P_sound) (by decide +kernel)
lemma CA2_4_10I2R2MassTermLog_sound : CA2_4_10I2R2MassTermLog.Encloses (Real.log ((∑ a, CA2_4_10I2R2Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_4_10I2R2Mass_sound) (w := CA2_4_10I2R2MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_4_10I2R2MassTerm_sound : CA2_4_10I2R2MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R2Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_4_10I2R2Mass_sound) CA2_4_10I2R2MassTermLog_sound) (by decide +kernel)
lemma CA2_4_10I2R2H_sound : CA2_4_10I2R2H.Encloses (homogeneousEntropy CA2_4_10I2R2Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R2Value CA2_4_10I2R2MassTerm_sound CA2_4_10I2R2Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R3Raw_sound (a : PairSlot) :
    (CA2_4_10I2R3Raw a).Encloses (CA2_4_10I2R3Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 3 a
lemma CA2_4_10I2R3Certificates_valid :
    CA2_4_10I2R3Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R3P_check : ∀ a : PairSlot, contains (CA2_4_10I2R3Raw a) (CA2_4_10I2R3P a) = true := by
  decide +kernel
lemma CA2_4_10I2R3P_sound (a : PairSlot) :
    (CA2_4_10I2R3P a).Encloses (CA2_4_10I2R3Value a) :=
  contains_sound (CA2_4_10I2R3Raw_sound a) (CA2_4_10I2R3P_check a)
lemma CA2_4_10I2R3Terms_sound (a : PairSlot) :
    (CA2_4_10I2R3Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R3Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R3Certificates_valid
    (CA2_4_10I2R3CertificateIndex a) (CA2_4_10I2R3P_sound a)
lemma CA2_4_10I2R3Entropy_sound : CA2_4_10I2R3Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R3Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R3Value CA2_4_10I2R3Terms CA2_4_10I2R3Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R3Mass_sound : CA2_4_10I2R3Mass.Encloses (∑ a, CA2_4_10I2R3Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R3P CA2_4_10I2R3Value CA2_4_10I2R3P_sound) (by decide +kernel)
lemma CA2_4_10I2R3MassTermLog_sound : CA2_4_10I2R3MassTermLog.Encloses (Real.log ((∑ a, CA2_4_10I2R3Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_4_10I2R3Mass_sound) (w := CA2_4_10I2R3MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_4_10I2R3MassTerm_sound : CA2_4_10I2R3MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R3Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_4_10I2R3Mass_sound) CA2_4_10I2R3MassTermLog_sound) (by decide +kernel)
lemma CA2_4_10I2R3H_sound : CA2_4_10I2R3H.Encloses (homogeneousEntropy CA2_4_10I2R3Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R3Value CA2_4_10I2R3MassTerm_sound CA2_4_10I2R3Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R4Raw_sound (a : PairSlot) :
    (CA2_4_10I2R4Raw a).Encloses (CA2_4_10I2R4Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 4 a
lemma CA2_4_10I2R4Certificates_valid :
    CA2_4_10I2R4Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R4P_check : ∀ a : PairSlot, contains (CA2_4_10I2R4Raw a) (CA2_4_10I2R4P a) = true := by
  decide +kernel
lemma CA2_4_10I2R4P_sound (a : PairSlot) :
    (CA2_4_10I2R4P a).Encloses (CA2_4_10I2R4Value a) :=
  contains_sound (CA2_4_10I2R4Raw_sound a) (CA2_4_10I2R4P_check a)
lemma CA2_4_10I2R4Terms_sound (a : PairSlot) :
    (CA2_4_10I2R4Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R4Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R4Certificates_valid
    (CA2_4_10I2R4CertificateIndex a) (CA2_4_10I2R4P_sound a)
lemma CA2_4_10I2R4Entropy_sound : CA2_4_10I2R4Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R4Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R4Value CA2_4_10I2R4Terms CA2_4_10I2R4Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R4Mass_sound : CA2_4_10I2R4Mass.Encloses (∑ a, CA2_4_10I2R4Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R4P CA2_4_10I2R4Value CA2_4_10I2R4P_sound) (by decide +kernel)
lemma CA2_4_10I2R4MassTermLog_sound : CA2_4_10I2R4MassTermLog.Encloses (Real.log ((∑ a, CA2_4_10I2R4Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_4_10I2R4Mass_sound) (w := CA2_4_10I2R4MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_4_10I2R4MassTerm_sound : CA2_4_10I2R4MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R4Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_4_10I2R4Mass_sound) CA2_4_10I2R4MassTermLog_sound) (by decide +kernel)
lemma CA2_4_10I2R4H_sound : CA2_4_10I2R4H.Encloses (homogeneousEntropy CA2_4_10I2R4Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R4Value CA2_4_10I2R4MassTerm_sound CA2_4_10I2R4Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R5Raw_sound (a : PairSlot) :
    (CA2_4_10I2R5Raw a).Encloses (CA2_4_10I2R5Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 5 a
lemma CA2_4_10I2R5Certificates_valid :
    CA2_4_10I2R5Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R5P_check : ∀ a : PairSlot, contains (CA2_4_10I2R5Raw a) (CA2_4_10I2R5P a) = true := by
  decide +kernel
lemma CA2_4_10I2R5P_sound (a : PairSlot) :
    (CA2_4_10I2R5P a).Encloses (CA2_4_10I2R5Value a) :=
  contains_sound (CA2_4_10I2R5Raw_sound a) (CA2_4_10I2R5P_check a)
lemma CA2_4_10I2R5Terms_sound (a : PairSlot) :
    (CA2_4_10I2R5Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R5Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R5Certificates_valid
    (CA2_4_10I2R5CertificateIndex a) (CA2_4_10I2R5P_sound a)
lemma CA2_4_10I2R5Entropy_sound : CA2_4_10I2R5Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R5Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R5Value CA2_4_10I2R5Terms CA2_4_10I2R5Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R5Mass_sound : CA2_4_10I2R5Mass.Encloses (∑ a, CA2_4_10I2R5Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R5P CA2_4_10I2R5Value CA2_4_10I2R5P_sound) (by decide +kernel)
lemma CA2_4_10I2R5MassTermLog_sound : CA2_4_10I2R5MassTermLog.Encloses (Real.log ((∑ a, CA2_4_10I2R5Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_4_10I2R5Mass_sound) (w := CA2_4_10I2R5MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_4_10I2R5MassTerm_sound : CA2_4_10I2R5MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R5Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_4_10I2R5Mass_sound) CA2_4_10I2R5MassTermLog_sound) (by decide +kernel)
lemma CA2_4_10I2R5H_sound : CA2_4_10I2R5H.Encloses (homogeneousEntropy CA2_4_10I2R5Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R5Value CA2_4_10I2R5MassTerm_sound CA2_4_10I2R5Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R6Raw_sound (a : PairSlot) :
    (CA2_4_10I2R6Raw a).Encloses (CA2_4_10I2R6Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 6 a
lemma CA2_4_10I2R6Certificates_valid :
    CA2_4_10I2R6Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R6P_check : ∀ a : PairSlot, contains (CA2_4_10I2R6Raw a) (CA2_4_10I2R6P a) = true := by
  decide +kernel
lemma CA2_4_10I2R6P_sound (a : PairSlot) :
    (CA2_4_10I2R6P a).Encloses (CA2_4_10I2R6Value a) :=
  contains_sound (CA2_4_10I2R6Raw_sound a) (CA2_4_10I2R6P_check a)
lemma CA2_4_10I2R6Terms_sound (a : PairSlot) :
    (CA2_4_10I2R6Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R6Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R6Certificates_valid
    (CA2_4_10I2R6CertificateIndex a) (CA2_4_10I2R6P_sound a)
lemma CA2_4_10I2R6Entropy_sound : CA2_4_10I2R6Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R6Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R6Value CA2_4_10I2R6Terms CA2_4_10I2R6Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R6Mass_sound : CA2_4_10I2R6Mass.Encloses (∑ a, CA2_4_10I2R6Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R6P CA2_4_10I2R6Value CA2_4_10I2R6P_sound) (by decide +kernel)
lemma CA2_4_10I2R6MassTermLog_sound : CA2_4_10I2R6MassTermLog.Encloses (Real.log ((∑ a, CA2_4_10I2R6Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_4_10I2R6Mass_sound) (w := CA2_4_10I2R6MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_4_10I2R6MassTerm_sound : CA2_4_10I2R6MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R6Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_4_10I2R6Mass_sound) CA2_4_10I2R6MassTermLog_sound) (by decide +kernel)
lemma CA2_4_10I2R6H_sound : CA2_4_10I2R6H.Encloses (homogeneousEntropy CA2_4_10I2R6Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R6Value CA2_4_10I2R6MassTerm_sound CA2_4_10I2R6Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R7Raw_sound (a : PairSlot) :
    (CA2_4_10I2R7Raw a).Encloses (CA2_4_10I2R7Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 7 a
lemma CA2_4_10I2R7Certificates_valid :
    CA2_4_10I2R7Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R7P_check : ∀ a : PairSlot, contains (CA2_4_10I2R7Raw a) (CA2_4_10I2R7P a) = true := by
  decide +kernel
lemma CA2_4_10I2R7P_sound (a : PairSlot) :
    (CA2_4_10I2R7P a).Encloses (CA2_4_10I2R7Value a) :=
  contains_sound (CA2_4_10I2R7Raw_sound a) (CA2_4_10I2R7P_check a)
lemma CA2_4_10I2R7Terms_sound (a : PairSlot) :
    (CA2_4_10I2R7Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R7Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R7Certificates_valid
    (CA2_4_10I2R7CertificateIndex a) (CA2_4_10I2R7P_sound a)
lemma CA2_4_10I2R7Entropy_sound : CA2_4_10I2R7Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R7Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R7Value CA2_4_10I2R7Terms CA2_4_10I2R7Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R7Mass_sound : CA2_4_10I2R7Mass.Encloses (∑ a, CA2_4_10I2R7Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R7P CA2_4_10I2R7Value CA2_4_10I2R7P_sound) (by decide +kernel)
lemma CA2_4_10I2R7MassTerm_sound : CA2_4_10I2R7MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R7Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R7Mass_sound)
lemma CA2_4_10I2R7H_sound : CA2_4_10I2R7H.Encloses (homogeneousEntropy CA2_4_10I2R7Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R7Value CA2_4_10I2R7MassTerm_sound CA2_4_10I2R7Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R8Raw_sound (a : PairSlot) :
    (CA2_4_10I2R8Raw a).Encloses (CA2_4_10I2R8Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 8 a
lemma CA2_4_10I2R8Certificates_valid :
    CA2_4_10I2R8Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R8P_check : ∀ a : PairSlot, contains (CA2_4_10I2R8Raw a) (CA2_4_10I2R8P a) = true := by
  decide +kernel
lemma CA2_4_10I2R8P_sound (a : PairSlot) :
    (CA2_4_10I2R8P a).Encloses (CA2_4_10I2R8Value a) :=
  contains_sound (CA2_4_10I2R8Raw_sound a) (CA2_4_10I2R8P_check a)
lemma CA2_4_10I2R8Terms_sound (a : PairSlot) :
    (CA2_4_10I2R8Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R8Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R8Certificates_valid
    (CA2_4_10I2R8CertificateIndex a) (CA2_4_10I2R8P_sound a)
lemma CA2_4_10I2R8Entropy_sound : CA2_4_10I2R8Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R8Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R8Value CA2_4_10I2R8Terms CA2_4_10I2R8Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R8Mass_sound : CA2_4_10I2R8Mass.Encloses (∑ a, CA2_4_10I2R8Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R8P CA2_4_10I2R8Value CA2_4_10I2R8P_sound) (by decide +kernel)
lemma CA2_4_10I2R8MassTerm_sound : CA2_4_10I2R8MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R8Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R8Mass_sound)
lemma CA2_4_10I2R8H_sound : CA2_4_10I2R8H.Encloses (homogeneousEntropy CA2_4_10I2R8Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R8Value CA2_4_10I2R8MassTerm_sound CA2_4_10I2R8Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R9Raw_sound (a : PairSlot) :
    (CA2_4_10I2R9Raw a).Encloses (CA2_4_10I2R9Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 9 a
lemma CA2_4_10I2R9Certificates_valid :
    CA2_4_10I2R9Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R9P_check : ∀ a : PairSlot, contains (CA2_4_10I2R9Raw a) (CA2_4_10I2R9P a) = true := by
  decide +kernel
lemma CA2_4_10I2R9P_sound (a : PairSlot) :
    (CA2_4_10I2R9P a).Encloses (CA2_4_10I2R9Value a) :=
  contains_sound (CA2_4_10I2R9Raw_sound a) (CA2_4_10I2R9P_check a)
lemma CA2_4_10I2R9Terms_sound (a : PairSlot) :
    (CA2_4_10I2R9Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R9Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R9Certificates_valid
    (CA2_4_10I2R9CertificateIndex a) (CA2_4_10I2R9P_sound a)
lemma CA2_4_10I2R9Entropy_sound : CA2_4_10I2R9Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R9Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R9Value CA2_4_10I2R9Terms CA2_4_10I2R9Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R9Mass_sound : CA2_4_10I2R9Mass.Encloses (∑ a, CA2_4_10I2R9Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R9P CA2_4_10I2R9Value CA2_4_10I2R9P_sound) (by decide +kernel)
lemma CA2_4_10I2R9MassTerm_sound : CA2_4_10I2R9MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R9Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R9Mass_sound)
lemma CA2_4_10I2R9H_sound : CA2_4_10I2R9H.Encloses (homogeneousEntropy CA2_4_10I2R9Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R9Value CA2_4_10I2R9MassTerm_sound CA2_4_10I2R9Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R10Raw_sound (a : PairSlot) :
    (CA2_4_10I2R10Raw a).Encloses (CA2_4_10I2R10Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 10 a
lemma CA2_4_10I2R10Certificates_valid :
    CA2_4_10I2R10Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R10P_check : ∀ a : PairSlot, contains (CA2_4_10I2R10Raw a) (CA2_4_10I2R10P a) = true := by
  decide +kernel
lemma CA2_4_10I2R10P_sound (a : PairSlot) :
    (CA2_4_10I2R10P a).Encloses (CA2_4_10I2R10Value a) :=
  contains_sound (CA2_4_10I2R10Raw_sound a) (CA2_4_10I2R10P_check a)
lemma CA2_4_10I2R10Terms_sound (a : PairSlot) :
    (CA2_4_10I2R10Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R10Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R10Certificates_valid
    (CA2_4_10I2R10CertificateIndex a) (CA2_4_10I2R10P_sound a)
lemma CA2_4_10I2R10Entropy_sound : CA2_4_10I2R10Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R10Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R10Value CA2_4_10I2R10Terms CA2_4_10I2R10Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R10Mass_sound : CA2_4_10I2R10Mass.Encloses (∑ a, CA2_4_10I2R10Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R10P CA2_4_10I2R10Value CA2_4_10I2R10P_sound) (by decide +kernel)
lemma CA2_4_10I2R10MassTerm_sound : CA2_4_10I2R10MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R10Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R10Mass_sound)
lemma CA2_4_10I2R10H_sound : CA2_4_10I2R10H.Encloses (homogeneousEntropy CA2_4_10I2R10Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R10Value CA2_4_10I2R10MassTerm_sound CA2_4_10I2R10Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R11Raw_sound (a : PairSlot) :
    (CA2_4_10I2R11Raw a).Encloses (CA2_4_10I2R11Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 11 a
lemma CA2_4_10I2R11Certificates_valid :
    CA2_4_10I2R11Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R11P_check : ∀ a : PairSlot, contains (CA2_4_10I2R11Raw a) (CA2_4_10I2R11P a) = true := by
  decide +kernel
lemma CA2_4_10I2R11P_sound (a : PairSlot) :
    (CA2_4_10I2R11P a).Encloses (CA2_4_10I2R11Value a) :=
  contains_sound (CA2_4_10I2R11Raw_sound a) (CA2_4_10I2R11P_check a)
lemma CA2_4_10I2R11Terms_sound (a : PairSlot) :
    (CA2_4_10I2R11Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R11Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R11Certificates_valid
    (CA2_4_10I2R11CertificateIndex a) (CA2_4_10I2R11P_sound a)
lemma CA2_4_10I2R11Entropy_sound : CA2_4_10I2R11Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R11Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R11Value CA2_4_10I2R11Terms CA2_4_10I2R11Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R11Mass_sound : CA2_4_10I2R11Mass.Encloses (∑ a, CA2_4_10I2R11Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R11P CA2_4_10I2R11Value CA2_4_10I2R11P_sound) (by decide +kernel)
lemma CA2_4_10I2R11MassTerm_sound : CA2_4_10I2R11MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R11Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R11Mass_sound)
lemma CA2_4_10I2R11H_sound : CA2_4_10I2R11H.Encloses (homogeneousEntropy CA2_4_10I2R11Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R11Value CA2_4_10I2R11MassTerm_sound CA2_4_10I2R11Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R12Raw_sound (a : PairSlot) :
    (CA2_4_10I2R12Raw a).Encloses (CA2_4_10I2R12Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 12 a
lemma CA2_4_10I2R12Certificates_valid :
    CA2_4_10I2R12Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R12P_check : ∀ a : PairSlot, contains (CA2_4_10I2R12Raw a) (CA2_4_10I2R12P a) = true := by
  decide +kernel
lemma CA2_4_10I2R12P_sound (a : PairSlot) :
    (CA2_4_10I2R12P a).Encloses (CA2_4_10I2R12Value a) :=
  contains_sound (CA2_4_10I2R12Raw_sound a) (CA2_4_10I2R12P_check a)
lemma CA2_4_10I2R12Terms_sound (a : PairSlot) :
    (CA2_4_10I2R12Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R12Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R12Certificates_valid
    (CA2_4_10I2R12CertificateIndex a) (CA2_4_10I2R12P_sound a)
lemma CA2_4_10I2R12Entropy_sound : CA2_4_10I2R12Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R12Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R12Value CA2_4_10I2R12Terms CA2_4_10I2R12Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R12Mass_sound : CA2_4_10I2R12Mass.Encloses (∑ a, CA2_4_10I2R12Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R12P CA2_4_10I2R12Value CA2_4_10I2R12P_sound) (by decide +kernel)
lemma CA2_4_10I2R12MassTerm_sound : CA2_4_10I2R12MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R12Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R12Mass_sound)
lemma CA2_4_10I2R12H_sound : CA2_4_10I2R12H.Encloses (homogeneousEntropy CA2_4_10I2R12Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R12Value CA2_4_10I2R12MassTerm_sound CA2_4_10I2R12Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R13Raw_sound (a : PairSlot) :
    (CA2_4_10I2R13Raw a).Encloses (CA2_4_10I2R13Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 13 a
lemma CA2_4_10I2R13Certificates_valid :
    CA2_4_10I2R13Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R13P_check : ∀ a : PairSlot, contains (CA2_4_10I2R13Raw a) (CA2_4_10I2R13P a) = true := by
  decide +kernel
lemma CA2_4_10I2R13P_sound (a : PairSlot) :
    (CA2_4_10I2R13P a).Encloses (CA2_4_10I2R13Value a) :=
  contains_sound (CA2_4_10I2R13Raw_sound a) (CA2_4_10I2R13P_check a)
lemma CA2_4_10I2R13Terms_sound (a : PairSlot) :
    (CA2_4_10I2R13Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R13Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R13Certificates_valid
    (CA2_4_10I2R13CertificateIndex a) (CA2_4_10I2R13P_sound a)
lemma CA2_4_10I2R13Entropy_sound : CA2_4_10I2R13Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R13Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R13Value CA2_4_10I2R13Terms CA2_4_10I2R13Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R13Mass_sound : CA2_4_10I2R13Mass.Encloses (∑ a, CA2_4_10I2R13Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R13P CA2_4_10I2R13Value CA2_4_10I2R13P_sound) (by decide +kernel)
lemma CA2_4_10I2R13MassTerm_sound : CA2_4_10I2R13MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R13Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R13Mass_sound)
lemma CA2_4_10I2R13H_sound : CA2_4_10I2R13H.Encloses (homogeneousEntropy CA2_4_10I2R13Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R13Value CA2_4_10I2R13MassTerm_sound CA2_4_10I2R13Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R14Raw_sound (a : PairSlot) :
    (CA2_4_10I2R14Raw a).Encloses (CA2_4_10I2R14Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 14 a
lemma CA2_4_10I2R14Certificates_valid :
    CA2_4_10I2R14Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R14P_check : ∀ a : PairSlot, contains (CA2_4_10I2R14Raw a) (CA2_4_10I2R14P a) = true := by
  decide +kernel
lemma CA2_4_10I2R14P_sound (a : PairSlot) :
    (CA2_4_10I2R14P a).Encloses (CA2_4_10I2R14Value a) :=
  contains_sound (CA2_4_10I2R14Raw_sound a) (CA2_4_10I2R14P_check a)
lemma CA2_4_10I2R14Terms_sound (a : PairSlot) :
    (CA2_4_10I2R14Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R14Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R14Certificates_valid
    (CA2_4_10I2R14CertificateIndex a) (CA2_4_10I2R14P_sound a)
lemma CA2_4_10I2R14Entropy_sound : CA2_4_10I2R14Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R14Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R14Value CA2_4_10I2R14Terms CA2_4_10I2R14Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R14Mass_sound : CA2_4_10I2R14Mass.Encloses (∑ a, CA2_4_10I2R14Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R14P CA2_4_10I2R14Value CA2_4_10I2R14P_sound) (by decide +kernel)
lemma CA2_4_10I2R14MassTerm_sound : CA2_4_10I2R14MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R14Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R14Mass_sound)
lemma CA2_4_10I2R14H_sound : CA2_4_10I2R14H.Encloses (homogeneousEntropy CA2_4_10I2R14Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R14Value CA2_4_10I2R14MassTerm_sound CA2_4_10I2R14Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R15Raw_sound (a : PairSlot) :
    (CA2_4_10I2R15Raw a).Encloses (CA2_4_10I2R15Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 15 a
lemma CA2_4_10I2R15Certificates_valid :
    CA2_4_10I2R15Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R15P_check : ∀ a : PairSlot, contains (CA2_4_10I2R15Raw a) (CA2_4_10I2R15P a) = true := by
  decide +kernel
lemma CA2_4_10I2R15P_sound (a : PairSlot) :
    (CA2_4_10I2R15P a).Encloses (CA2_4_10I2R15Value a) :=
  contains_sound (CA2_4_10I2R15Raw_sound a) (CA2_4_10I2R15P_check a)
lemma CA2_4_10I2R15Terms_sound (a : PairSlot) :
    (CA2_4_10I2R15Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R15Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R15Certificates_valid
    (CA2_4_10I2R15CertificateIndex a) (CA2_4_10I2R15P_sound a)
lemma CA2_4_10I2R15Entropy_sound : CA2_4_10I2R15Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R15Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R15Value CA2_4_10I2R15Terms CA2_4_10I2R15Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R15Mass_sound : CA2_4_10I2R15Mass.Encloses (∑ a, CA2_4_10I2R15Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R15P CA2_4_10I2R15Value CA2_4_10I2R15P_sound) (by decide +kernel)
lemma CA2_4_10I2R15MassTerm_sound : CA2_4_10I2R15MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R15Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R15Mass_sound)
lemma CA2_4_10I2R15H_sound : CA2_4_10I2R15H.Encloses (homogeneousEntropy CA2_4_10I2R15Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R15Value CA2_4_10I2R15MassTerm_sound CA2_4_10I2R15Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2R16Raw_sound (a : PairSlot) :
    (CA2_4_10I2R16Raw a).Encloses (CA2_4_10I2R16Value a) := by
  exact residualBall_sound_on (below (shape 2 4 10)) A2_4_10Law (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_4_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 4 10) (show (shape 2 4 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 16 a
lemma CA2_4_10I2R16Certificates_valid :
    CA2_4_10I2R16Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_4_10I2R16P_check : ∀ a : PairSlot, contains (CA2_4_10I2R16Raw a) (CA2_4_10I2R16P a) = true := by
  decide +kernel
lemma CA2_4_10I2R16P_sound (a : PairSlot) :
    (CA2_4_10I2R16P a).Encloses (CA2_4_10I2R16Value a) :=
  contains_sound (CA2_4_10I2R16Raw_sound a) (CA2_4_10I2R16P_check a)
lemma CA2_4_10I2R16Terms_sound (a : PairSlot) :
    (CA2_4_10I2R16Terms a).Encloses (Foundation.entropyTerm (CA2_4_10I2R16Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_4_10I2R16Certificates_valid
    (CA2_4_10I2R16CertificateIndex a) (CA2_4_10I2R16P_sound a)
lemma CA2_4_10I2R16Entropy_sound : CA2_4_10I2R16Entropy.Encloses (Foundation.finiteEntropy CA2_4_10I2R16Value) := by
  exact contains_sound (entropyPair_enclosed CA2_4_10I2R16Value CA2_4_10I2R16Terms CA2_4_10I2R16Terms_sound) (by decide +kernel)
lemma CA2_4_10I2R16Mass_sound : CA2_4_10I2R16Mass.Encloses (∑ a, CA2_4_10I2R16Value a) := by
  exact contains_sound (pairSumBall_sound CA2_4_10I2R16P CA2_4_10I2R16Value CA2_4_10I2R16P_sound) (by decide +kernel)
lemma CA2_4_10I2R16MassTerm_sound : CA2_4_10I2R16MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_4_10I2R16Value a))) :=
  entropyTerm_zero_ball (CA2_4_10I2R16Mass_sound)
lemma CA2_4_10I2R16H_sound : CA2_4_10I2R16H.Encloses (homogeneousEntropy CA2_4_10I2R16Value) := by
  exact contains_sound (homogeneous_enclosed CA2_4_10I2R16Value CA2_4_10I2R16MassTerm_sound CA2_4_10I2R16Entropy_sound) (by decide +kernel)
lemma CA2_4_10I2ResidualEntropies_sound (k : Fin 17) :
    (CA2_4_10I2ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 2 4 10)) (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) k)) := by
  fin_cases k
  · exact CA2_4_10I2R0H_sound
  · exact CA2_4_10I2R1H_sound
  · exact CA2_4_10I2R2H_sound
  · exact CA2_4_10I2R3H_sound
  · exact CA2_4_10I2R4H_sound
  · exact CA2_4_10I2R5H_sound
  · exact CA2_4_10I2R6H_sound
  · exact CA2_4_10I2R7H_sound
  · exact CA2_4_10I2R8H_sound
  · exact CA2_4_10I2R9H_sound
  · exact CA2_4_10I2R10H_sound
  · exact CA2_4_10I2R11H_sound
  · exact CA2_4_10I2R12H_sound
  · exact CA2_4_10I2R13H_sound
  · exact CA2_4_10I2R14H_sound
  · exact CA2_4_10I2R15H_sound
  · exact CA2_4_10I2R16H_sound
lemma CA2_4_10I2Group_sound_oai : CA2_4_10I2Group.Encloses
    (groupedEntropy (below (shape 2 4 10)) (fun u => (stageALaw (shape 2 4 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA2_4_10I2Singleton_sound
    (finSumBall_sound 17 CA2_4_10I2ResidualEntropies _ CA2_4_10I2ResidualEntropies_sound)) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_4_10I2Group_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_4_10I2Group_sound_oai
