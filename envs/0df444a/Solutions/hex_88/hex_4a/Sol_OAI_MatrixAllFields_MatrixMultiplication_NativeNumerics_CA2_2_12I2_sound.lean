-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_2_12I2_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T12:20:18.431614+00:00
-- url     : https://prove2.me/submissions/322b97ba-3fdf-4bbc-8829-b18fc6f0babd

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Definitions.hex_41.hex_ce.Def_OAIQ254M012
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_2c.hex_ed.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A2_2_12Law_sound
import Theorems.hex_75.hex_5b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2PairH_sound
import Theorems.hex_32.hex_33.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R0H_sound
import Theorems.hex_59.hex_c8.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R10H_sound
import Theorems.hex_13.hex_22.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R11H_sound
import Theorems.hex_4f.hex_6d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R12H_sound
import Theorems.hex_e7.hex_42.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R13H_sound
import Theorems.hex_d3.hex_f4.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R14H_sound
import Theorems.hex_82.hex_37.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R15H_sound
import Theorems.hex_2b.hex_f5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R16H_sound
import Theorems.hex_d1.hex_55.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R1H_sound
import Theorems.hex_9c.hex_98.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R2H_sound
import Theorems.hex_09.hex_d7.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R3H_sound
import Theorems.hex_60.hex_ff.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R4H_sound
import Theorems.hex_55.hex_6d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R5H_sound
import Theorems.hex_a3.hex_12.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R7H_sound
import Theorems.hex_4f.hex_e5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R8H_sound
import Theorems.hex_f4.hex_d9.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2R9H_sound
import Theorems.hex_d2.hex_bb.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_2_12I2Singleton_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball
import Theorems.hex_6a.hex_dd.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_halfTable_sound
import Theorems.hex_92.hex_b0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_homogeneous_enclosed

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

end Ball

end MatrixMultiplication.AllFieldCertificates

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
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA2_2_12I2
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
lemma CA2_2_12I2R6Raw_sound (a : PairSlot) :
    (CA2_2_12I2R6Raw a).Encloses (CA2_2_12I2R6Value a) := by
  exact residualBall_sound_on (below (shape 2 2 12)) A2_2_12Law (fun u => (stageALaw (shape 2 2 12) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_2_12Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 2 12) (show (shape 2 2 12) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 6 a
lemma CA2_2_12I2R6Certificates_valid :
    CA2_2_12I2R6Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_2_12I2R6P_check : ∀ a : PairSlot, contains (CA2_2_12I2R6Raw a) (CA2_2_12I2R6P a) = true := by
  decide +kernel
lemma CA2_2_12I2R6P_sound (a : PairSlot) :
    (CA2_2_12I2R6P a).Encloses (CA2_2_12I2R6Value a) :=
  contains_sound (CA2_2_12I2R6Raw_sound a) (CA2_2_12I2R6P_check a)
lemma CA2_2_12I2R6Terms_sound (a : PairSlot) :
    (CA2_2_12I2R6Terms a).Encloses (Foundation.entropyTerm (CA2_2_12I2R6Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_2_12I2R6Certificates_valid
    (CA2_2_12I2R6CertificateIndex a) (CA2_2_12I2R6P_sound a)
lemma CA2_2_12I2R6Entropy_sound : CA2_2_12I2R6Entropy.Encloses (Foundation.finiteEntropy CA2_2_12I2R6Value) := by
  exact contains_sound (entropyPair_enclosed CA2_2_12I2R6Value CA2_2_12I2R6Terms CA2_2_12I2R6Terms_sound) (by decide +kernel)
lemma CA2_2_12I2R6Mass_sound : CA2_2_12I2R6Mass.Encloses (∑ a, CA2_2_12I2R6Value a) := by
  exact contains_sound (pairSumBall_sound CA2_2_12I2R6P CA2_2_12I2R6Value CA2_2_12I2R6P_sound) (by decide +kernel)
lemma CA2_2_12I2R6MassTermLog_sound : CA2_2_12I2R6MassTermLog.Encloses (Real.log ((∑ a, CA2_2_12I2R6Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_2_12I2R6Mass_sound) (w := CA2_2_12I2R6MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_2_12I2R6MassTerm_sound : CA2_2_12I2R6MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_2_12I2R6Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_2_12I2R6Mass_sound) CA2_2_12I2R6MassTermLog_sound) (by decide +kernel)
lemma CA2_2_12I2R6H_sound : CA2_2_12I2R6H.Encloses (homogeneousEntropy CA2_2_12I2R6Value) := by
  exact contains_sound (homogeneous_enclosed CA2_2_12I2R6Value CA2_2_12I2R6MassTerm_sound CA2_2_12I2R6Entropy_sound) (by decide +kernel)
lemma CA2_2_12I2ResidualEntropies_sound (k : Fin 17) :
    (CA2_2_12I2ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 2 2 12)) (fun u => (stageALaw (shape 2 2 12) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) k)) := by
  fin_cases k
  · exact CA2_2_12I2R0H_sound
  · exact CA2_2_12I2R1H_sound
  · exact CA2_2_12I2R2H_sound
  · exact CA2_2_12I2R3H_sound
  · exact CA2_2_12I2R4H_sound
  · exact CA2_2_12I2R5H_sound
  · exact CA2_2_12I2R6H_sound
  · exact CA2_2_12I2R7H_sound
  · exact CA2_2_12I2R8H_sound
  · exact CA2_2_12I2R9H_sound
  · exact CA2_2_12I2R10H_sound
  · exact CA2_2_12I2R11H_sound
  · exact CA2_2_12I2R12H_sound
  · exact CA2_2_12I2R13H_sound
  · exact CA2_2_12I2R14H_sound
  · exact CA2_2_12I2R15H_sound
  · exact CA2_2_12I2R16H_sound
lemma CA2_2_12I2Group_sound : CA2_2_12I2Group.Encloses
    (groupedEntropy (below (shape 2 2 12)) (fun u => (stageALaw (shape 2 2 12) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA2_2_12I2Singleton_sound
    (finSumBall_sound 17 CA2_2_12I2ResidualEntropies _ CA2_2_12I2ResidualEntropies_sound)) (by decide +kernel)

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
lemma CA2_2_12I2_sound_oai : CA2_2_12I2H.Encloses (stageACapacity (shape 2 2 12) 2) := by
  have hb := contains_sound (Ball.add_sound CA2_2_12I2PairH_sound
    (Ball.neg_sound (Ball.mul_sound
      (by simpa only [Rat.cast_ofNat] using Ball.exact_sound 2) CA2_2_12I2Group_sound)))
    (show contains (.add CA2_2_12I2PairH (.neg (.mul (.exact 2) CA2_2_12I2Group))) CA2_2_12I2H = true by decide +kernel)
  unfold CA2_2_12I2PairValue at hb
  simpa only [stageACapacity, nativeCapacity,
    show (2 : Fin 3) ≠ 0 by decide, ite_false, if_false, sub_eq_add_neg] using hb

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_2_12I2_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_2_12I2_sound_oai
