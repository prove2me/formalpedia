-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_4_11I1_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T11:49:08.171717+00:00
-- url     : https://prove2.me/submissions/c27f3ec4-1da7-4762-bbe6-21dcc7f63dde

import Mathlib
import Definitions.hex_26.hex_75.Def_OAIQ254M007
import Definitions.hex_27.hex_8b.Def_OAIQ254M010
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_2b.hex_4f.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A1_4_11Law_sound
import Theorems.hex_27.hex_e3.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_4_11I1ResidualEntropies_sound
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

lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

lemma pairSumBall_sound (bs : PairSlot → Ball) (v : PairSlot → ℝ)
    (h : ∀ a, (bs a).Encloses (v a)) :
    (pairSumBall bs).Encloses (∑ a, v a) := by
  exact product_fin6_enclosed _ _ (fun i j => h (i,j))

lemma doublePairSumBall_sound (bs : PairSlot × PairSlot → Ball)
    (v : PairSlot × PairSlot → ℝ) (h : ∀ a, (bs a).Encloses (v a)) :
    (doublePairSumBall bs).Encloses (∑ a, v a) := by
  rw [Fintype.sum_prod_type]
  exact pairSumBall_sound _ _ (fun i => pairSumBall_sound _ _ (fun j => h (i,j)))

lemma entropyDoublePair_enclosed (p : PairSlot × PairSlot → ℝ)
    (bs : PairSlot × PairSlot → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (doublePairSumBall bs).Encloses (Foundation.finiteEntropy p) :=
  doublePairSumBall_sound _ _ h

lemma pairLawBall_sound_on {A : Type*} [Fintype A] (support : List Shape) (s : Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (bq : Shape → A → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (hq : ∀ u ∈ support, ∀ a, (bq u a).Encloses (q u a))
    (hcq : ∀ u ∈ support, ∀ a, (bq (complement s u) a).Encloses (q (complement s u) a))
    (ij : A × A) :
    (pairLawBall support s bs bq ij).Encloses (pairLaw support s p q ij) := by
  apply listSumBall_sound
  intro u hu
  exact Ball.mul_sound (Ball.mul_sound (hp u hu) (hq u hu ij.1)) (hcq u hu ij.2)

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

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators

lemma sparseTripleBall_eq (a b c : Ball) :
    sparseTripleBall a b c = .mul (.mul a b) c := by
  unfold sparseTripleBall
  split_ifs with h
  · rcases h with h | h
    · subst b
      cases a
      cases c
      simp [Ball.mul, Ball.exact]
    · subst c
      cases a
      cases b
      simp [Ball.mul, Ball.exact]
  · rfl

lemma sparsePairLawBall_eq {A : Type*} (support : List Shape) (s : Shape)
    (p : Shape → Ball) (q : Shape → A → Ball) (ij : A × A) :
    sparsePairLawBall support s p q ij = pairLawBall support s p q ij := by
  simp only [sparsePairLawBall, sparseTripleBall_eq, pairLawBall]

lemma sparsePairLawBall_sound_on {A : Type*} [Fintype A] (support : List Shape) (s : Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (bq : Shape → A → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (hq : ∀ u ∈ support, ∀ a, (bq u a).Encloses (q u a))
    (hcq : ∀ u ∈ support, ∀ a, (bq (complement s u) a).Encloses (q (complement s u) a))
    (ij : A × A) :
    (sparsePairLawBall support s bs bq ij).Encloses (pairLaw support s p q ij) := by
  rw [sparsePairLawBall_eq]
  exact pairLawBall_sound_on support s bs p bq q hp hq hcq ij

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitA1_4_11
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
lemma A1_4_11_below : below (shape 1 4 11) = [
  (shape 0 0 8),
  (shape 0 1 7),
  (shape 0 2 6),
  (shape 0 3 5),
  (shape 0 4 4),
  (shape 1 0 7),
  (shape 1 1 6),
  (shape 1 2 5),
  (shape 1 3 4),
  (shape 1 4 3)] := by decide +kernel

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SupportedContraction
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

lemma halfTable_degree_zero_0 : ∀ t ∈ shapes 8, ∀ ij : PairSlot,
    pairDegree ij ≠ t 0 → halfTable t 0 ij = .exact 0 := by
  decide +kernel
lemma halfTable_degree_zero_1 : ∀ t ∈ shapes 8, ∀ ij : PairSlot,
    pairDegree ij ≠ t 1 → halfTable t 1 ij = .exact 0 := by
  decide +kernel
lemma halfTable_degree_zero_2 : ∀ t ∈ shapes 8, ∀ ij : PairSlot,
    pairDegree ij ≠ t 2 → halfTable t 2 ij = .exact 0 := by
  decide +kernel

lemma halfTable_degree_zero (t : Shape) (ht : t ∈ shapes 8) (w : Fin 3)
    (ij : PairSlot) (h : pairDegree ij ≠ t w) : halfTable t w ij = .exact 0 := by
  fin_cases w
  · exact halfTable_degree_zero_0 t ht ij h
  · exact halfTable_degree_zero_1 t ht ij h
  · exact halfTable_degree_zero_2 t ht ij h

lemma listSumBall_eq_zero {A : Type*} (xs : List A) (b : A → Ball)
    (h : ∀ x ∈ xs, b x = .exact 0) : listSumBall xs b = .exact 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Ball.add (b x) (listSumBall xs b) = .exact 0
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    decide +kernel

lemma stageAPairBall_zero (s : Shape) (hs : s ∈ positiveInitial) (bs : Shape → Ball)
    (w : Fin 3) (ij : PairSlot × PairSlot)
    (h : pairDegree ij.1 + pairDegree ij.2 ≠ s w) :
    sparsePairLawBall (below s) s bs (fun u => halfTable u w) ij = .exact 0 := by
  apply listSumBall_eq_zero
  intro u hu
  have hc := stageA_support_complement s hs u hu
  by_cases hl : pairDegree ij.1 = u w
  · have hr : pairDegree ij.2 ≠ (complement s u) w := by
      simp only [complement]
      have hu_le := hc.2 w
      omega
    have hz := halfTable_degree_zero (complement s u)
      (stageA_children_size s hs _ hc.1) w ij.2 hr
    simp only [sparseTripleBall, hz, or_true, ite_true, if_true]
  · have hz := halfTable_degree_zero u (stageA_children_size s hs u hu) w ij.1 hl
    simp only [sparseTripleBall, hz, true_or, ite_true, if_true]

lemma stageAPairBall_eq (s : Shape) (hs : s ∈ positiveInitial) (bs : Shape → Ball)
    (w : Fin 3) (ij : PairSlot × PairSlot) :
    stageAPairBall s bs w ij =
      sparsePairLawBall (below s) s bs (fun u => halfTable u w) ij := by
  unfold stageAPairBall
  split_ifs with h
  · rfl
  · exact (stageAPairBall_zero s hs bs w ij h).symm

lemma stageAPairBall_sound (s : Shape) (hs : s ∈ positiveInitial)
    (bs : Shape → Ball) (p : Shape → ℝ)
    (hp : ∀ u ∈ below s, (bs u).Encloses (p u)) (w : Fin 3) (ij : PairSlot × PairSlot) :
    (stageAPairBall s bs w ij).Encloses
      (pairLaw (below s) s p (fun u a => (halfLaw u w a : ℝ)) ij) := by
  rw [stageAPairBall_eq s hs]
  exact sparsePairLawBall_sound_on (below s) s bs p (fun u => halfTable u w)
    (fun u a => (halfLaw u w a : ℝ)) hp
    (fun u hu a => halfTable_sound u (stageA_children_size s hs u hu) w a)
    (fun u hu a => halfTable_sound (complement s u)
      (stageA_children_size s hs _ (stageA_support_complement s hs u hu).1) w a) ij

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA1_4_11I1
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
lemma CA1_4_11I1PairRaw_sound (a : PairSlot × PairSlot) :
    (CA1_4_11I1PairRaw a).Encloses (CA1_4_11I1PairValue a) := by
  exact stageAPairBall_sound (shape 1 4 11) (by decide +kernel) A1_4_11Law (fun u => (stageALaw (shape 1 4 11) u : ℝ)) (fun u _ => A1_4_11Law_sound u) 1 a
lemma CA1_4_11I1PairCertificates_valid :
    CA1_4_11I1PairCertificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_4_11I1PairP_check_0_0 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((0,0),(k,l))) (CA1_4_11I1PairP ((0,0),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_0_1 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((0,1),(k,l))) (CA1_4_11I1PairP ((0,1),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_0_2 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((0,2),(k,l))) (CA1_4_11I1PairP ((0,2),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_0_3 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((0,3),(k,l))) (CA1_4_11I1PairP ((0,3),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_0_4 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((0,4),(k,l))) (CA1_4_11I1PairP ((0,4),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_0_5 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((0,5),(k,l))) (CA1_4_11I1PairP ((0,5),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_1_0 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((1,0),(k,l))) (CA1_4_11I1PairP ((1,0),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_1_1 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((1,1),(k,l))) (CA1_4_11I1PairP ((1,1),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_1_2 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((1,2),(k,l))) (CA1_4_11I1PairP ((1,2),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_1_3 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((1,3),(k,l))) (CA1_4_11I1PairP ((1,3),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_1_4 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((1,4),(k,l))) (CA1_4_11I1PairP ((1,4),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_1_5 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((1,5),(k,l))) (CA1_4_11I1PairP ((1,5),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_2_0 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((2,0),(k,l))) (CA1_4_11I1PairP ((2,0),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_2_1 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((2,1),(k,l))) (CA1_4_11I1PairP ((2,1),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_2_2 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((2,2),(k,l))) (CA1_4_11I1PairP ((2,2),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_2_3 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((2,3),(k,l))) (CA1_4_11I1PairP ((2,3),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_2_4 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((2,4),(k,l))) (CA1_4_11I1PairP ((2,4),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_2_5 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((2,5),(k,l))) (CA1_4_11I1PairP ((2,5),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_3_0 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((3,0),(k,l))) (CA1_4_11I1PairP ((3,0),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_3_1 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((3,1),(k,l))) (CA1_4_11I1PairP ((3,1),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_3_2 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((3,2),(k,l))) (CA1_4_11I1PairP ((3,2),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_3_3 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((3,3),(k,l))) (CA1_4_11I1PairP ((3,3),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_3_4 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((3,4),(k,l))) (CA1_4_11I1PairP ((3,4),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_3_5 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((3,5),(k,l))) (CA1_4_11I1PairP ((3,5),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_4_0 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((4,0),(k,l))) (CA1_4_11I1PairP ((4,0),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_4_1 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((4,1),(k,l))) (CA1_4_11I1PairP ((4,1),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_4_2 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((4,2),(k,l))) (CA1_4_11I1PairP ((4,2),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_4_3 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((4,3),(k,l))) (CA1_4_11I1PairP ((4,3),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_4_4 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((4,4),(k,l))) (CA1_4_11I1PairP ((4,4),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_4_5 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((4,5),(k,l))) (CA1_4_11I1PairP ((4,5),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_5_0 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((5,0),(k,l))) (CA1_4_11I1PairP ((5,0),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_5_1 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((5,1),(k,l))) (CA1_4_11I1PairP ((5,1),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_5_2 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((5,2),(k,l))) (CA1_4_11I1PairP ((5,2),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_5_3 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((5,3),(k,l))) (CA1_4_11I1PairP ((5,3),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_5_4 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((5,4),(k,l))) (CA1_4_11I1PairP ((5,4),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check_5_5 : ∀ k l : Fin 6, contains (CA1_4_11I1PairRaw ((5,5),(k,l))) (CA1_4_11I1PairP ((5,5),(k,l))) = true := by
  decide +kernel
lemma CA1_4_11I1PairP_check (a : PairSlot × PairSlot) : contains (CA1_4_11I1PairRaw a) (CA1_4_11I1PairP a) = true := by
  rcases a with ⟨⟨i,j⟩,⟨k,l⟩⟩
  revert j i
  apply forall_fin6
  · exact forall_fin6 (CA1_4_11I1PairP_check_0_0 k l) (CA1_4_11I1PairP_check_0_1 k l) (CA1_4_11I1PairP_check_0_2 k l) (CA1_4_11I1PairP_check_0_3 k l) (CA1_4_11I1PairP_check_0_4 k l) (CA1_4_11I1PairP_check_0_5 k l)
  · exact forall_fin6 (CA1_4_11I1PairP_check_1_0 k l) (CA1_4_11I1PairP_check_1_1 k l) (CA1_4_11I1PairP_check_1_2 k l) (CA1_4_11I1PairP_check_1_3 k l) (CA1_4_11I1PairP_check_1_4 k l) (CA1_4_11I1PairP_check_1_5 k l)
  · exact forall_fin6 (CA1_4_11I1PairP_check_2_0 k l) (CA1_4_11I1PairP_check_2_1 k l) (CA1_4_11I1PairP_check_2_2 k l) (CA1_4_11I1PairP_check_2_3 k l) (CA1_4_11I1PairP_check_2_4 k l) (CA1_4_11I1PairP_check_2_5 k l)
  · exact forall_fin6 (CA1_4_11I1PairP_check_3_0 k l) (CA1_4_11I1PairP_check_3_1 k l) (CA1_4_11I1PairP_check_3_2 k l) (CA1_4_11I1PairP_check_3_3 k l) (CA1_4_11I1PairP_check_3_4 k l) (CA1_4_11I1PairP_check_3_5 k l)
  · exact forall_fin6 (CA1_4_11I1PairP_check_4_0 k l) (CA1_4_11I1PairP_check_4_1 k l) (CA1_4_11I1PairP_check_4_2 k l) (CA1_4_11I1PairP_check_4_3 k l) (CA1_4_11I1PairP_check_4_4 k l) (CA1_4_11I1PairP_check_4_5 k l)
  · exact forall_fin6 (CA1_4_11I1PairP_check_5_0 k l) (CA1_4_11I1PairP_check_5_1 k l) (CA1_4_11I1PairP_check_5_2 k l) (CA1_4_11I1PairP_check_5_3 k l) (CA1_4_11I1PairP_check_5_4 k l) (CA1_4_11I1PairP_check_5_5 k l)
lemma CA1_4_11I1PairP_sound (a : PairSlot × PairSlot) :
    (CA1_4_11I1PairP a).Encloses (CA1_4_11I1PairValue a) :=
  contains_sound (CA1_4_11I1PairRaw_sound a) (CA1_4_11I1PairP_check a)
lemma CA1_4_11I1PairTerms_sound (a : PairSlot × PairSlot) :
    (CA1_4_11I1PairTerms a).Encloses (Foundation.entropyTerm (CA1_4_11I1PairValue a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_4_11I1PairCertificates_valid
    (CA1_4_11I1PairCertificateIndex a) (CA1_4_11I1PairP_sound a)
lemma CA1_4_11I1PairEntropy_sound : CA1_4_11I1PairEntropy.Encloses (Foundation.finiteEntropy CA1_4_11I1PairValue) := by
  exact contains_sound (entropyDoublePair_enclosed CA1_4_11I1PairValue CA1_4_11I1PairTerms CA1_4_11I1PairTerms_sound) (by decide +kernel)
lemma CA1_4_11I1PairMass_sound : CA1_4_11I1PairMass.Encloses (∑ a, CA1_4_11I1PairValue a) := by
  exact contains_sound (doublePairSumBall_sound CA1_4_11I1PairP CA1_4_11I1PairValue CA1_4_11I1PairP_sound) (by decide +kernel)
lemma CA1_4_11I1PairMassTermLog_sound : CA1_4_11I1PairMassTermLog.Encloses (Real.log ((∑ a, CA1_4_11I1PairValue a))) := by
  exact checkLog_sound logTwoBall_sound (CA1_4_11I1PairMass_sound) (w := CA1_4_11I1PairMassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA1_4_11I1PairMassTerm_sound : CA1_4_11I1PairMassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_4_11I1PairValue a))) := by
  exact contains_sound (entropyTerm_ball (CA1_4_11I1PairMass_sound) CA1_4_11I1PairMassTermLog_sound) (by decide +kernel)
lemma CA1_4_11I1PairH_sound : CA1_4_11I1PairH.Encloses (homogeneousEntropy CA1_4_11I1PairValue) := by
  exact contains_sound (homogeneous_enclosed CA1_4_11I1PairValue CA1_4_11I1PairMassTerm_sound CA1_4_11I1PairEntropy_sound) (by decide +kernel)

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
lemma CA1_4_11I1Singles_sound (u : Shape) (hu : u ∈ below (shape 1 4 11))
    (hd : designated (Equiv.refl (Fin 3)) 1 u) :
    (CA1_4_11I1Singles u).Encloses (homogeneousEntropy ((fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) u)) := by
  rw [A1_4_11_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 0 8) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 1 7) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 2 6) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 3 5) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 4 4) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 0 7) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 1 6) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 2 5) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 3 4) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 4 3) by decide +kernel) hd |>.elim
lemma CA1_4_11I1Singleton_sound : CA1_4_11I1Singleton.Encloses
    (singletonEntropy (below (shape 1 4 11)) (fun u => (stageALaw (shape 1 4 11) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ))) := by
  exact contains_sound (singletonBall_sound (below (shape 1 4 11)) A1_4_11Law (fun u => (stageALaw (shape 1 4 11) u : ℝ)) (Equiv.refl (Fin 3)) 1
    CA1_4_11I1Singles (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) (fun u _ => A1_4_11Law_sound u) CA1_4_11I1Singles_sound) (by decide +kernel)
lemma CA1_4_11I1Group_sound : CA1_4_11I1Group.Encloses
    (groupedEntropy (below (shape 1 4 11)) (fun u => (stageALaw (shape 1 4 11) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA1_4_11I1Singleton_sound
    (finSumBall_sound 17 CA1_4_11I1ResidualEntropies _ CA1_4_11I1ResidualEntropies_sound)) (by decide +kernel)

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
lemma CA1_4_11I1_sound_oai : CA1_4_11I1H.Encloses (stageACapacity (shape 1 4 11) 1) := by
  have hb := contains_sound (Ball.add_sound CA1_4_11I1PairH_sound
    (Ball.neg_sound (Ball.mul_sound
      (by simpa only [Rat.cast_ofNat] using Ball.exact_sound 2) CA1_4_11I1Group_sound)))
    (show contains (.add CA1_4_11I1PairH (.neg (.mul (.exact 2) CA1_4_11I1Group))) CA1_4_11I1H = true by decide +kernel)
  unfold CA1_4_11I1PairValue at hb
  simpa only [stageACapacity, nativeCapacity,
    show (1 : Fin 3) ≠ 0 by decide, ite_false, if_false, sub_eq_add_neg] using hb

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_4_11I1_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_4_11I1_sound_oai
