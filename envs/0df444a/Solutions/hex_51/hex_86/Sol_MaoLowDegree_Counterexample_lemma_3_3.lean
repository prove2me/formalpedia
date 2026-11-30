-- Prove2me | solution 1 for MaoLowDegree.Counterexample.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:27:52.421194+00:00
-- url     : https://prove2.me/submissions/daf89c29-70c3-483f-97a0-f6129f23adf9

import Definitions.hex_ae.hex_16.Def_MaoLowDegree_Counterexample_computationalClaims
import Theorems.hex_9b.hex_ad.Thm_ThreeSum_BinomialEntropy_log_choose_entropy_bounds

open Classical Filter Finset
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample.L33
open MaoLowDegree.Counterexample

def good {T : ℕ} (s : ℕ) (Z : Finset (Vec T)) : Prop :=
  LinearIndependent F₂ (fun z : Z => lift s z.val)

lemma card_vec (T : ℕ) : Fintype.card (Vec T) = 2 ^ T := by simp [Vec]

lemma card_seq (T N : ℕ) : Fintype.card (Fin N → Vec T) = (2 ^ T) ^ N := by
  rw [Fintype.card_fun, card_vec, Fintype.card_fin]

lemma good_mono {T s : ℕ} {Z Z' : Finset (Vec T)} (h : Z ⊆ Z') (hg : good s Z') : good s Z :=
  hg.comp (fun z : Z => (⟨z.val, h z.property⟩ : Z'))
    (fun x y hxy => Subtype.ext (by have := congrArg Subtype.val hxy; simpa using this))

lemma li_of_good {T s N : ℕ} {Z : Finset (Vec T)} (w : Fin N → Vec T) (hw : Function.Injective w)
    (hZ : ∀ k, w k ∈ Z) (hg : good s Z) : LinearIndependent F₂ (fun j => lift s (w j)) :=
  hg.comp (fun k => (⟨w k, hZ k⟩ : Z)) (fun x y hxy => hw (congrArg Subtype.val hxy))

lemma card_eq_pair (T N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    (univ.filter (fun w : Fin N → Vec T => w i = w j)).card * 2 ^ T ≤ (2 ^ T) ^ N := by
  have inj : Set.InjOn (fun p : (Fin N → Vec T) × Vec T => Function.update p.1 j (p.1 j + p.2))
      ↑((univ.filter (fun w : Fin N → Vec T => w i = w j)) ×ˢ (univ : Finset (Vec T))) := by
    rintro ⟨w, c⟩ hw ⟨w', c'⟩ hw' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hw hw'
    have hk : ∀ k, k ≠ j → w k = w' k := by
      intro k hk
      have := congrFun heq k
      simpa [Function.update_of_ne hk] using this
    have hjj : w j = w' j := by rw [← hw.1, ← hw'.1]; exact hk i hij
    have hww : w = w' := by
      funext k; by_cases h : k = j
      · subst h; exact hjj
      · exact hk k h
    subst hww
    have := congrFun heq j
    simp only [Function.update_self] at this
    have hc : c = c' := by
      have := congrArg (fun x => x - w j) this
      simpa using this
    rw [hc]
  have key : ((univ.filter (fun w : Fin N → Vec T => w i = w j)) ×ˢ (univ : Finset (Vec T))).card
      ≤ (univ : Finset (Fin N → Vec T)).card := by
    refine card_le_card_of_injOn (fun p => Function.update p.1 j (p.1 j + p.2))
      (fun _ _ => mem_univ _) ?_
    exact inj
  rw [card_product, card_univ, card_univ, card_vec, card_seq] at key; exact key

lemma card_noninj (T N : ℕ) :
    (univ.filter (fun w : Fin N → Vec T => ¬ Function.Injective w)).card * 2 ^ T ≤
      N ^ 2 * (2 ^ T) ^ N := by
  set P := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hsub : univ.filter (fun w : Fin N → Vec T => ¬ Function.Injective w) ⊆
      P.biUnion (fun p => univ.filter (fun w : Fin N → Vec T => w p.1 = w p.2)) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hw
    obtain ⟨x, y, hxy, hne⟩ := hw
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, P]
    exact ⟨(x, y), hne, hxy⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := P) (t := fun p => univ.filter (fun w : Fin N → Vec T => w p.1 = w p.2))
  have hP : P.card ≤ N ^ 2 := by
    calc P.card ≤ (univ : Finset (Fin N × Fin N)).card := card_le_card (filter_subset _ _)
      _ = N ^ 2 := by simp [sq]
  calc (univ.filter (fun w : Fin N → Vec T => ¬ Function.Injective w)).card * 2 ^ T
      ≤ (∑ p ∈ P, (univ.filter (fun w : Fin N → Vec T => w p.1 = w p.2)).card) * 2 ^ T :=
        Nat.mul_le_mul_right _ (h1.trans h2)
    _ = ∑ p ∈ P, (univ.filter (fun w : Fin N → Vec T => w p.1 = w p.2)).card * 2 ^ T := by
        rw [sum_mul]
    _ ≤ ∑ p ∈ P, (2 ^ T) ^ N := by
        apply sum_le_sum; intro p hp
        exact card_eq_pair T N p.1 p.2 (mem_filter.mp hp).2
    _ = P.card * (2 ^ T) ^ N := by rw [sum_const, smul_eq_mul]
    _ ≤ N ^ 2 * (2 ^ T) ^ N := Nat.mul_le_mul_right _ hP

lemma card_inj_into {T N : ℕ} (Z : Finset (Vec T)) (S : Finset (Fin N → Vec T))
    (hS : ∀ w ∈ S, Function.Injective w ∧ ∀ k, w k ∈ Z) :
    S.card ≤ Z.card.descFactorial N := by
  have hsub : S ⊆ (univ.filter (fun g : Fin N → Z => Function.Injective g)).image
      (fun g k => (g k).val) := by
    intro w hw
    obtain ⟨hinj, hZ⟩ := hS w hw
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun k => ⟨w k, hZ k⟩, fun x y hxy => hinj (congrArg Subtype.val hxy), rfl⟩
  calc S.card ≤ _ := card_le_card hsub
    _ ≤ (univ.filter (fun g : Fin N → Z => Function.Injective g)).card := card_image_le
    _ = Fintype.card {g : Fin N → Z // Function.Injective g} := by
        rw [Fintype.card_subtype]
    _ = Fintype.card (Fin N ↪ Z) :=
        Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
    _ = Z.card.descFactorial N := by
        rw [Fintype.card_embedding_eq]; simp

lemma card_supersets {T : ℕ} (I : Finset (Vec T)) (N1 : ℕ) (hI : I.card ≤ N1)
    (S : Finset (Finset (Vec T)))
    (hS : ∀ Z' : Finset (Vec T), I ⊆ Z' → Z'.card = N1 → Z' ∈ S) :
    (2 ^ T - I.card).choose (N1 - I.card) ≤ (S.filter (fun Z' => I ⊆ Z')).card := by
  have hc : (univ \ I).card = 2 ^ T - I.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_vec]
  rw [← hc, ← card_powersetCard]
  refine card_le_card_of_injOn (fun X => X ∪ I) ?_ ?_
  · intro X hX
    simp only [mem_coe, mem_powersetCard] at hX
    have hdisj : Disjoint X I := by
      rw [disjoint_left]; intro x hx hxI
      have := hX.1 hx; simp at this; exact this hxI
    simp only [mem_coe, mem_filter]
    refine ⟨hS _ subset_union_right ?_, subset_union_right⟩
    rw [card_union_of_disjoint hdisj, hX.2]; omega
  · intro X hX Y hY hXY
    simp only [mem_coe, mem_powersetCard] at hX hY
    have hX' : X = (X ∪ I) \ I := by
      ext x; constructor
      · intro hx; have := hX.1 hx; simp at this; simp [hx, this]
      · intro hx; simp at hx; tauto
    have hY' : Y = (Y ∪ I) \ I := by
      ext x; constructor
      · intro hx; have := hY.1 hx; simp at this; simp [hx, this]
      · intro hx; simp at hx; tauto
    simp only at hXY
    rw [hX', hY', hXY]

def badInj (T s N : ℕ) : Finset (Fin N → Vec T) :=
  univ.filter (fun w => Function.Injective w ∧ ¬ LinearIndependent F₂ (fun j => lift s (w j)))

def badSets (T s N : ℕ) : Finset (Finset (Vec T)) :=
  (powersetCard N (univ : Finset (Vec T))).filter (fun Z => ¬ good s Z)

lemma double_count (T s N0 N1 : ℕ) (hN : N0 ≤ N1) :
    (badInj T s N0).card * (2 ^ T - N0).choose (N1 - N0) ≤
      (badSets T s N1).card * N1.descFactorial N0 := by
  refine card_mul_le_card_mul (fun w Z => ∀ k, w k ∈ Z) ?_ ?_
  · intro w hw
    simp only [badInj, mem_filter, mem_univ, true_and] at hw
    have hI : (univ.image w).card = N0 := by rw [card_image_of_injective _ hw.1]; simp
    have := card_supersets (univ.image w) N1 (by omega) (badSets T s N1) (by
      intro Z' hsub hcard
      simp only [badSets, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨hcard, fun hg => hw.2 (li_of_good w hw.1 (fun k => hsub (by simp)) hg)⟩)
    rw [hI] at this
    refine this.trans (le_of_eq ?_)
    unfold bipartiteAbove
    congr 1; ext Z; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun k => h2 (by simp)⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; intro x hx; simp at hx; obtain ⟨k, rfl⟩ := hx; exact h2 k
  · intro Z hZ
    simp only [badSets, mem_filter, mem_powersetCard] at hZ
    rw [← hZ.1.2]
    apply card_inj_into
    intro w hw
    simp only [bipartiteBelow, badInj, mem_filter, mem_univ, true_and] at hw
    exact ⟨hw.1.1, hw.2⟩

lemma choose_identity (M N0 N1 : ℕ) (hN : N0 ≤ N1) :
    M.choose N1 * N1.descFactorial N0 = M.descFactorial N0 * (M - N0).choose (N1 - N0) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have := Nat.choose_mul (n := M) (k := N1) (s := N0) hN
  calc M.choose N1 * (N0.factorial * N1.choose N0)
      = N0.factorial * (M.choose N1 * N1.choose N0) := by ring
    _ = N0.factorial * (M.choose N0 * (M - N0).choose (N1 - N0)) := by rw [this]
    _ = _ := by ring

theorem main_count (T s N0 N1 : ℕ) (hN : N0 ≤ N1) (hM : N1 ≤ 2 ^ T) :
    ((univ.filter (fun w : Fin N0 → Vec T => ¬ LinearIndependent F₂ (fun j => lift s (w j)))).card
        : ℝ) / ((2 : ℝ) ^ T) ^ N0 ≤
      (N0 : ℝ) ^ 2 / 2 ^ T + ((badSets T s N1).card : ℝ) / ((2 ^ T).choose N1 : ℕ) := by
  set M := 2 ^ T with hMdef
  have hsplit : (univ.filter (fun w : Fin N0 → Vec T =>
      ¬ LinearIndependent F₂ (fun j => lift s (w j)))).card ≤
      (univ.filter (fun w : Fin N0 → Vec T => ¬ Function.Injective w)).card +
        (badInj T s N0).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp only [mem_union, mem_filter, mem_univ, true_and, badInj]
    by_cases h : Function.Injective w
    · exact Or.inr ⟨h, hw⟩
    · exact Or.inl h
  have hMpos : (0 : ℝ) < 2 ^ T := by positivity
  have hpow : ((2 : ℝ) ^ T) ^ N0 = ((M ^ N0 : ℕ) : ℝ) := by rw [hMdef]; push_cast; ring
  have hN0M : N0 ≤ M := le_trans hN hM
  have hdpos : 0 < M.descFactorial N0 := Nat.descFactorial_pos.mpr hN0M
  have hD : 0 < (M - N0).choose (N1 - N0) := Nat.choose_pos (by omega)
  have hCpos : 0 < M.choose N1 := Nat.choose_pos hM
  have hdle : M.descFactorial N0 ≤ M ^ N0 := Nat.descFactorial_le_pow _ _

  have hA := card_noninj T N0
  have hA' : ((univ.filter (fun w : Fin N0 → Vec T => ¬ Function.Injective w)).card : ℝ) /
      ((2 : ℝ) ^ T) ^ N0 ≤ (N0 : ℝ) ^ 2 / 2 ^ T := by
    rw [div_le_div_iff₀ (by positivity) hMpos]
    have : ((univ.filter (fun w : Fin N0 → Vec T => ¬ Function.Injective w)).card * 2 ^ T : ℕ)
        ≤ (N0 ^ 2 * (2 ^ T) ^ N0 : ℕ) := hA
    exact_mod_cast this

  have hB := double_count T s N0 N1 hN
  have hid := choose_identity M N0 N1 hN
  have hB' : ((badInj T s N0).card : ℝ) / ((2 : ℝ) ^ T) ^ N0 ≤
      ((badSets T s N1).card : ℝ) / (M.choose N1 : ℕ) := by
    rw [hpow, div_le_div_iff₀ (by exact_mod_cast (pow_pos (by positivity : 0 < M) N0)) (by exact_mod_cast hCpos)]

    have h1 : (badInj T s N0).card * M.choose N1 * ((M - N0).choose (N1 - N0)) ≤
        (badSets T s N1).card * M.descFactorial N0 * ((M - N0).choose (N1 - N0)) := by
      calc (badInj T s N0).card * M.choose N1 * ((M - N0).choose (N1 - N0))
          = ((badInj T s N0).card * (M - N0).choose (N1 - N0)) * M.choose N1 := by ring
        _ ≤ ((badSets T s N1).card * N1.descFactorial N0) * M.choose N1 :=
            Nat.mul_le_mul_right _ hB
        _ = (badSets T s N1).card * (M.choose N1 * N1.descFactorial N0) := by ring
        _ = _ := by rw [hid]; ring
    have h2 : (badInj T s N0).card * M.choose N1 ≤ (badSets T s N1).card * M.descFactorial N0 :=
      Nat.le_of_mul_le_mul_right h1 hD
    have h3 : (badInj T s N0).card * M.choose N1 ≤ (badSets T s N1).card * M ^ N0 :=
      h2.trans (Nat.mul_le_mul_left _ hdle)
    exact_mod_cast h3
  calc ((univ.filter (fun w : Fin N0 → Vec T =>
        ¬ LinearIndependent F₂ (fun j => lift s (w j)))).card : ℝ) / ((2 : ℝ) ^ T) ^ N0
      ≤ (((univ.filter (fun w : Fin N0 → Vec T => ¬ Function.Injective w)).card +
          (badInj T s N0).card : ℕ) : ℝ) / ((2 : ℝ) ^ T) ^ N0 := by
        apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast hsplit
    _ = ((univ.filter (fun w : Fin N0 → Vec T => ¬ Function.Injective w)).card : ℝ) /
          ((2 : ℝ) ^ T) ^ N0 + ((badInj T s N0).card : ℝ) / ((2 : ℝ) ^ T) ^ N0 := by
        push_cast; ring
    _ ≤ _ := add_le_add hA' hB'

end MaoLowDegree.Counterexample.L33

open Classical Filter Finset
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample.L33
open MaoLowDegree.Counterexample

lemma prob_uniform {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    prob (PMF.uniformOfFintype α) E = ((univ.filter E).card : ℝ) / Fintype.card α := by
  unfold prob probE
  simp only [PMF.uniformOfFintype_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

lemma probE_uniformOfFinset {α : Type} [Fintype α] (S : Finset α) (h : S.Nonempty) (E : α → Prop) :
    probE (PMF.uniformOfFinset S h) E = ((S.filter E).card : ENNReal) * ((S.card : ENNReal))⁻¹ := by
  unfold probE
  simp only [PMF.uniformOfFinset_apply]
  rw [← sum_filter, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
  have hf : univ.filter (fun x => E x ∧ x ∈ S) = S.filter E := by
    ext x; simp [and_comm]
  rw [hf]

lemma prob_uniformSubset (T s k : ℕ) (hk : k ≤ 2 ^ T) :
    prob (uniformSubset T k) (fun Z => good s Z) =
      1 - ((badSets T s k).card : ℝ) / ((2 ^ T).choose k : ℕ) := by
  have hk' : k ≤ Fintype.card (Vec T) := by rw [card_vec]; exact hk
  unfold uniformSubset prob
  rw [dif_pos hk', probE_uniformOfFinset]
  have hcard : ((univ : Finset (Vec T)).powersetCard k).card = (2 ^ T).choose k := by
    rw [card_powersetCard, card_univ, card_vec]
  have hpos : 0 < (2 ^ T).choose k := Nat.choose_pos hk
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, hcard]
  simp only [ENNReal.toReal_natCast]
  have hsum := card_filter_add_card_filter_not
    (s := (univ : Finset (Vec T)).powersetCard k) (fun Z => good s Z)
  rw [hcard] at hsum
  unfold badSets
  have hpos' : (0 : ℝ) < ((2 ^ T).choose k : ℕ) := by exact_mod_cast hpos
  rw [eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div]
  rw [div_eq_one_iff_eq hpos'.ne']
  exact_mod_cast hsum

def colMap (T N0 : ℕ) {n : ℕ} (Y : Graph n) : Fin N0 → Vec T :=
  fun j i => if edgeAt Y i.val (T + j.val) then 1 else 0

def chi (T N0 : ℕ) {n : ℕ} (w : Fin N0 → Vec T) : Graph n := fun e =>
  if h : e.val.1.val < T ∧ T ≤ e.val.2.val ∧ e.val.2.val < T + N0 then
    decide (w ⟨e.val.2.val - T, by omega⟩ ⟨e.val.1.val, h.1⟩ = 1)
  else false

def xorG {n : ℕ} (Y Z : Graph n) : Graph n := fun e => xor (Y e) (Z e)

lemma edgeAt_anchor {n : ℕ} (Y : Graph n) (i k : ℕ) (hik : i < k) (hk : k < n) :
    edgeAt Y i k = Y ⟨(⟨i, by omega⟩, ⟨k, hk⟩), hik⟩ := by
  unfold edgeAt
  rw [dif_pos (by omega), dif_pos hk, dif_pos (by omega)]
  unfold orderedEdge
  rw [dif_pos (by simpa [Fin.lt_def] using hik)]

lemma zmod_xor (b : Bool) (x : ZMod 2) :
    ((if xor b (decide (x = 1)) then 1 else 0 : ZMod 2)) = (if b then 1 else 0) + x := by
  fin_cases x <;> cases b <;> decide

lemma colMap_xor (T N0 n : ℕ) (h : T + N0 ≤ n) (Y : Graph n) (w : Fin N0 → Vec T) :
    colMap T N0 (xorG Y (chi T N0 w)) = colMap T N0 Y + w := by
  funext j i
  have hk : T + j.val < n := by omega
  have hik : i.val < T + j.val := by omega
  simp only [colMap, Pi.add_apply]
  rw [edgeAt_anchor _ _ _ hik hk, edgeAt_anchor _ _ _ hik hk]
  simp only [xorG, chi]
  rw [dif_pos ⟨i.isLt, by omega, by omega⟩]
  have : (⟨T + j.val - T, by omega⟩ : Fin N0) = j := Fin.ext (by simp)
  simp only [this]
  exact zmod_xor _ _

lemma xorG_invol {n : ℕ} (Y Z : Graph n) : xorG (xorG Y Z) Z = Y := by
  funext e; simp [xorG]

lemma zmod_add_self {N0 T : ℕ} (w : Fin N0 → Vec T) : w + w = 0 := by
  funext j i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize w j i = x
  fin_cases x <;> decide

lemma fiber_eq (T N0 n : ℕ) (h : T + N0 ≤ n) (v w : Fin N0 → Vec T) :
    (univ.filter (fun Y : Graph n => colMap T N0 Y = v)).card =
      (univ.filter (fun Y : Graph n => colMap T N0 Y = v + w)).card := by
  refine card_nbij' (fun Y => xorG Y (chi T N0 w)) (fun Y => xorG Y (chi T N0 w)) ?_ ?_ ?_ ?_
  · intro Y hY
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hY ⊢
    rw [colMap_xor T N0 n h, hY]
  · intro Y hY
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hY ⊢
    rw [colMap_xor T N0 n h, hY, add_assoc, zmod_add_self, add_zero]
  · intro Y _; exact xorG_invol _ _
  · intro Y _; exact xorG_invol _ _

lemma count_pushforward (T N0 n : ℕ) (h : T + N0 ≤ n) (P : (Fin N0 → Vec T) → Prop) :
    (univ.filter (fun Y : Graph n => P (colMap T N0 Y))).card =
      (univ.filter P).card * (univ.filter (fun Y : Graph n => colMap T N0 Y = 0)).card := by
  rw [card_eq_sum_card_fiberwise (f := colMap T N0) (t := univ.filter P)
    (by intro Y hY; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hY ⊢; exact hY)]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv
  rw [filter_filter]
  have : (univ.filter (fun Y : Graph n => P (colMap T N0 Y) ∧ colMap T N0 Y = v)) =
      univ.filter (fun Y : Graph n => colMap T N0 Y = v) := by
    ext Y; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h'; exact ⟨h' ▸ hv, h'⟩
  rw [this, fiber_eq T N0 n h 0 v, zero_add]

theorem prob_null_cols (T N0 n : ℕ) (h : T + N0 ≤ n) (P : (Fin N0 → Vec T) → Prop) :
    prob (nullLaw n) (fun Y => P (colMap T N0 Y)) =
      ((univ.filter P).card : ℝ) / ((2 : ℝ) ^ T) ^ N0 := by
  unfold nullLaw
  rw [prob_uniform]
  have htot := count_pushforward T N0 n h (fun _ => True)
  simp only [filter_true, card_univ] at htot
  rw [card_seq] at htot
  rw [count_pushforward T N0 n h P, htot]
  have hc : 0 < (univ.filter (fun Y : Graph n => colMap T N0 Y = 0)).card := by
    have : 0 < Fintype.card (Graph n) := Fintype.card_pos
    rw [htot] at this
    exact Nat.pos_of_mul_pos_left this
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hc.ne')]

end MaoLowDegree.Counterexample.L33

open Classical Filter Finset
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample.L33
open MaoLowDegree.Counterexample

lemma floor_ratio (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun ℓ : ℕ => ((⌊c * ℓ⌋₊ : ℕ) : ℝ) / ℓ) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

lemma ent_limit (a σ : ℝ) (ha : 0 < a) (hσ : 0 ≤ σ) :
    Tendsto (fun ℓ : ℕ => ((⌊a * ℓ⌋₊ : ℕ) : ℝ) *
        Real.binEntropy (((⌊σ * ℓ⌋₊ : ℕ) : ℝ) / (⌊a * ℓ⌋₊ : ℕ)) / ℓ)
      atTop (𝓝 (a * Real.binEntropy (σ / a))) := by
  have hT := floor_ratio a ha.le
  have hs := floor_ratio σ hσ
  have hq : Tendsto (fun ℓ : ℕ => (((⌊σ * ℓ⌋₊ : ℕ) : ℝ) / ℓ) / (((⌊a * ℓ⌋₊ : ℕ) : ℝ) / ℓ))
      atTop (𝓝 (σ / a)) := hs.div hT ha.ne'
  have hH := (Real.binEntropy_continuous.tendsto (σ / a)).comp hq
  have hprod := hT.mul hH
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ' : (ℓ : ℝ) ≠ 0 := by linarith
  simp only [Function.comp_apply]
  rw [div_div_div_cancel_right₀ hℓ']
  ring

lemma bE_eq (u : ℝ) : binaryEntropy u = Real.binEntropy u / Real.log 2 := by
  unfold binaryEntropy log₂ Real.binEntropy
  rw [Real.log_inv, Real.log_inv]; ring

lemma choose_large (a σ : ℝ) (ha : 0 < a) (hσ : 0 ≤ σ) (hσa : σ ≤ a)
    (hent : (1/2 : ℝ) < a * binaryEntropy (σ / a)) :
    ∀ᶠ ℓ : ℕ in atTop, (4 * 2 ^ ℓ : ℝ) ≤ (((⌊a * ℓ⌋₊).choose (⌊σ * ℓ⌋₊) : ℕ) : ℝ) ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [bE_eq, mul_div_assoc', lt_div_iff₀ hl2] at hent
  set κ := a * Real.binEntropy (σ / a) - 1/2 * Real.log 2 with hκ
  have hκpos : 0 < κ := by rw [hκ]; linarith
  have h1 : ∀ᶠ ℓ : ℕ in atTop, 1/2 * Real.log 2 + κ / 2 < ((⌊a * ℓ⌋₊ : ℕ) : ℝ) *
        Real.binEntropy (((⌊σ * ℓ⌋₊ : ℕ) : ℝ) / (⌊a * ℓ⌋₊ : ℕ)) / ℓ :=
    (ent_limit a σ ha hσ).eventually (lt_mem_nhds (by rw [hκ]; linarith))
  have hc : 0 < κ / (8 * (a + 1)) := by positivity
  have h2 : ∀ᶠ ℓ : ℕ in atTop, ‖Real.log ((a + 1) * ℓ)‖ ≤ κ / (8 * (a + 1)) * ‖id ((a + 1) * (ℓ : ℝ))‖ :=
    (Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop).eventually
      (Real.isLittleO_log_id_atTop.def hc)
  have h3 : ∀ᶠ ℓ : ℕ in atTop, 8 * Real.log 2 / κ ≤ ℓ :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with ℓ h1 h2 h3 h4
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast h4
  set T := ⌊a * ℓ⌋₊ with hT
  set s := ⌊σ * ℓ⌋₊ with hs
  have hsT : s ≤ T := Nat.floor_le_floor (by nlinarith)
  have hTle : (T : ℝ) ≤ a * ℓ := Nat.floor_le (by positivity)
  have hCpos : 0 < T.choose s := Nat.choose_pos hsT
  have hEB := (ThreeSum.BinomialEntropy.log_choose_entropy_bounds hsT).1

  have hlogT : Real.log ((T : ℝ) + 1) ≤ κ * ℓ / 8 := by
    have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hle : (T : ℝ) + 1 ≤ (a + 1) * ℓ := by nlinarith
    calc Real.log ((T : ℝ) + 1) ≤ Real.log ((a + 1) * ℓ) := Real.log_le_log hpos hle
      _ ≤ ‖Real.log ((a + 1) * ℓ)‖ := le_abs_self _
      _ ≤ κ / (8 * (a + 1)) * ‖id ((a + 1) * (ℓ : ℝ))‖ := h2
      _ = κ * ℓ / 8 := by
          simp only [id, Real.norm_eq_abs]
          rw [abs_of_pos (by positivity)]
          field_simp
  have hmain : (T : ℝ) * Real.binEntropy ((s : ℝ) / T) ≥ (1/2 * Real.log 2 + κ / 2) * ℓ := by
    have := h1
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hlogC : Real.log ((T.choose s : ℕ) : ℝ) ≥ (1/2 * Real.log 2) * ℓ + 3 * κ * ℓ / 8 := by
    linarith
  have hκℓ : 2 * Real.log 2 ≤ κ * ℓ / 4 := by
    rw [div_le_iff₀ hκpos] at h3; linarith
  have hlog4 : Real.log (4 * 2 ^ ℓ : ℝ) = 2 * Real.log 2 + ℓ * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hCpos' : (0 : ℝ) < ((T.choose s : ℕ) : ℝ) := by exact_mod_cast hCpos
  have : Real.log (4 * 2 ^ ℓ : ℝ) ≤ Real.log ((((T.choose s : ℕ) : ℝ)) ^ 2) := by
    rw [hlog4, Real.log_pow]; push_cast; nlinarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp this

end MaoLowDegree.Counterexample.L33

open Classical Filter Finset
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample.L33
open MaoLowDegree.Counterexample

lemma log₂_eq (x : ℝ) : log₂ x = Real.logb 2 x := rfl

lemma ell_tendsto : Tendsto ell atTop atTop := by
  have h : Tendsto (fun n : ℕ => log₂ (n : ℝ)) atTop atTop := by
    simp only [log₂_eq]
    exact (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact tendsto_nat_ceil_atTop.comp h

lemma n_le_pow (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ≤ 2 ^ (ell n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) = 2 ^ (Real.logb 2 n) := (Real.rpow_logb (by norm_num) (by norm_num) hn').symm
    _ ≤ (2 : ℝ) ^ ((ell n : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [← log₂_eq]; exact Nat.le_ceil _)
    _ = 2 ^ (ell n) := Real.rpow_natCast _ _

lemma pow_lt_two_n (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) ^ (ell n) < 2 * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log₂ (n : ℝ) := by
    rw [log₂_eq]; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hc : ((ell n : ℕ) : ℝ) < log₂ (n : ℝ) + 1 := Nat.ceil_lt_add_one hlog
  calc (2 : ℝ) ^ (ell n) = (2 : ℝ) ^ ((ell n : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ < (2 : ℝ) ^ (Real.logb 2 n + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [← log₂_eq]; exact hc)
    _ = 2 * n := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn',
          Real.rpow_one]; ring

lemma sq_le_two_pow (ℓ : ℕ) (h : 4 ≤ ℓ) : ℓ ^ 2 ≤ 2 ^ ℓ := by
  induction ℓ, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

lemma lin_le_pow (a : ℝ) : ∀ᶠ ℓ : ℕ in atTop, a * ℓ ≤ 2 ^ ℓ / 4 := by
  have h1 : ∀ᶠ ℓ : ℕ in atTop, 4 * a ≤ ℓ :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h1, eventually_ge_atTop 4] with ℓ h1 h2
  have hsq : ((ℓ ^ 2 : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast sq_le_two_pow ℓ h2
  push_cast at hsq
  have hℓ : (0 : ℝ) ≤ ℓ := by positivity
  nlinarith

def gT (a : ℝ) (ℓ : ℕ) : ℕ := ⌊a * ℓ⌋₊

lemma gT_strictMono (a : ℝ) (ha : 1 < a) : StrictMono (gT a) := by
  intro x y hxy
  have hx : (gT a x : ℝ) ≤ a * x := Nat.floor_le (by positivity)
  have hy : a * y < (gT a y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxy' : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
  have : (gT a x : ℝ) < gT a y := by nlinarith
  exact_mod_cast this

def sP (a σ : ℝ) (T : ℕ) : ℕ :=
  if h : ∃ ℓ : ℕ, gT a ℓ = T then ⌊σ * (Nat.find h : ℝ)⌋₊ else ⌊σ / a * T⌋₊

lemma sP_gT (a σ : ℝ) (ha : 1 < a) (ℓ : ℕ) : sP a σ (gT a ℓ) = ⌊σ * ℓ⌋₊ := by
  have h : ∃ ℓ' : ℕ, gT a ℓ' = gT a ℓ := ⟨ℓ, rfl⟩
  unfold sP
  rw [dif_pos h]
  have := Nat.find_spec h
  rw [(gT_strictMono a ha).injective this]

lemma sP_ge (a σ : ℝ) (ha : 1 < a) (hσ : 0 ≤ σ) (T : ℕ) : ⌊σ / a * T⌋₊ ≤ sP a σ T := by
  unfold sP
  split_ifs with h
  · apply Nat.floor_le_floor
    have hs := Nat.find_spec h
    have hle : (gT a (Nat.find h) : ℝ) ≤ a * (Nat.find h) := Nat.floor_le (by positivity)
    rw [hs] at hle
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · exact le_rfl

lemma sP_tendsto (a σ : ℝ) (ha : 1 < a) (hσ : 0 < σ) : Tendsto (sP a σ) atTop atTop := by
  refine tendsto_atTop_mono (sP_ge a σ ha hσ.le) ?_
  exact tendsto_nat_floor_atTop.comp
    (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)

lemma sP_lt (a σ γ₀ : ℝ) (ha : 1 < a) (hσ : 0 < σ) (hγ : σ / a < γ₀) :
    ∀ᶠ T : ℕ in atTop, (sP a σ T : ℝ) < γ₀ * T := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((σ / a) / (γ₀ - σ / a))
  filter_upwards [eventually_ge_atTop (max N 1)] with T hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast le_trans (le_max_right _ _) hT
  have hTN : (N : ℝ) ≤ T := by exact_mod_cast le_trans (le_max_left _ _) hT
  have hc : 0 < σ / a := by positivity
  have hgap : 0 < γ₀ - σ / a := by linarith
  have hkey : σ / a * (T + 1) < γ₀ * T := by
    have : (σ / a) / (γ₀ - σ / a) < T := lt_of_lt_of_le hN hTN
    rw [div_lt_iff₀ hgap] at this
    nlinarith
  unfold sP
  split_ifs with h
  · have hs := Nat.find_spec h
    have hlt : a * (Nat.find h) < (gT a (Nat.find h) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hs] at hlt
    have hfl : (⌊σ * (Nat.find h : ℝ)⌋₊ : ℝ) ≤ σ * (Nat.find h) := Nat.floor_le (by positivity)
    have : σ * (Nat.find h) ≤ σ / a * (T + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  · have hfl : (⌊σ / a * T⌋₊ : ℝ) ≤ σ / a * T := Nat.floor_le (by positivity)
    nlinarith

lemma punct_along (γ₀ : ℝ) (hpunct : Puncturing γ₀) (a σ : ℚ) (ha : (1 : ℝ) < a)
    (hσ : (0 : ℝ) < σ) (hγ : (σ : ℝ) / a < γ₀) :
    Tendsto (fun n => prob (uniformSubset (anchors a n)
        ⌊(1 - 1/2 : ℝ) * binomLE (anchors a n) (liftDegree σ n)⌋₊)
        (fun Z => good (liftDegree σ n) Z)) atTop (𝓝 1) := by
  have hP := hpunct (sP a σ) (sP_tendsto a σ ha hσ) (sP_lt a σ γ₀ ha hσ hγ) (1/2)
    (by norm_num) (by norm_num)
  have hA : Tendsto (fun n => anchors a n) atTop atTop :=
    (gT_strictMono (a : ℝ) ha).tendsto_atTop.comp ell_tendsto
  refine (hP.comp hA).congr ?_
  intro n
  have e1 : anchors a n = gT a (ell n) := rfl
  have e2 : liftDegree σ n = sP a σ (anchors a n) := by rw [e1, sP_gT a σ ha]; rfl
  simp only [Function.comp_apply]
  rw [e2]
  rfl

lemma prob_le_one {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) : prob p E ≤ 1 := by
  unfold prob probE
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  rw [ENNReal.ofReal_one]
  calc (∑ x, if E x then p x else 0) ≤ ∑ x, p x := sum_le_sum (fun x _ => by split_ifs <;> simp)
    _ = 1 := by have := PMF.tsum_coe p; rwa [tsum_fintype] at this

lemma rank_iff {n : ℕ} (a σ : ℚ) (Y : Graph n) :
    liftedRank a σ Y = columns n ↔
      LinearIndependent F₂ (fun j => lift (liftDegree σ n) (colMap (anchors a n) (columns n) Y j)) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  unfold liftedRank Set.finrank
  exact eq_comm

lemma prob_rank_eq {n : ℕ} (a σ : ℚ) (h : anchors a n + columns n ≤ n) :
    prob (nullLaw n) (fun Y : Graph n => liftedRank a σ Y = columns n) =
      ((univ.filter (fun w : Fin (columns n) → Vec (anchors a n) =>
        LinearIndependent F₂ (fun j => lift (liftDegree σ n) (w j)))).card : ℝ) /
          ((2 : ℝ) ^ (anchors a n)) ^ (columns n) := by
  have hE : (fun Y : Graph n => liftedRank a σ Y = columns n) =
      (fun Y => (fun w : Fin (columns n) → Vec (anchors a n) =>
        LinearIndependent F₂ (fun j => lift (liftDegree σ n) (w j)))
          (colMap (anchors a n) (columns n) Y)) := funext fun Y => propext (rank_iff a σ Y)
  rw [hE]
  exact prob_null_cols (anchors a n) (columns n) n h
    (fun w => LinearIndependent F₂ (fun j => lift (liftDegree σ n) (w j)))

theorem main (γ₀ : ℝ) (hγ : 0 < γ₀) (hpunct : Puncturing γ₀)
    (a σ : ℚ) (hparams : NullConditions γ₀ a σ) :
    Tendsto (fun n => prob (nullLaw n) (fun Y => liftedRank a σ Y = columns n))
      atTop (nhds 1) := by
  obtain ⟨ha0, hσ0, ha2, hmin, hent⟩ := hparams
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hσ0' : (0 : ℝ) < σ := by exact_mod_cast hσ0
  have hσγ : (σ : ℝ) / a < γ₀ := lt_of_lt_of_le hmin (min_le_left _ _)
  have hσh : (σ : ℝ) / a < 1/2 := lt_of_lt_of_le hmin (min_le_right _ _)
  have hσa : (σ : ℝ) ≤ a := by
    rw [div_lt_iff₀ ha0'] at hσh; linarith
  have hPu := punct_along γ₀ hpunct a σ (by linarith) hσ0' hσγ
  have hgeo : Tendsto (fun n => ((1/2 : ℝ)) ^ (ell n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ell_tendsto
  have hlow := hPu.sub hgeo
  rw [sub_zero] at hlow

  have hEℓ : ∀ᶠ ℓ : ℕ in atTop, ((a : ℝ) * ℓ ≤ 2 ^ ℓ / 4) ∧
      (4 * 2 ^ ℓ : ℝ) ≤ (((⌊(a : ℝ) * ℓ⌋₊).choose (⌊(σ : ℝ) * ℓ⌋₊) : ℕ) : ℝ) ^ 2 :=
    (lin_le_pow a).and (choose_large a σ ha0' hσ0'.le hσa hent)
  have hEn := ell_tendsto.eventually hEℓ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hEn, eventually_ge_atTop 4] with n hE hn4
    obtain ⟨hlin, hch⟩ := hE
    set ℓ := ell n with hℓ
    set T := anchors a n with hT
    set s := liftDegree σ n with hs
    set N0 := columns n with hN0
    set N1 := ⌊(1 - 1/2 : ℝ) * binomLE T s⌋₊ with hN1
    have hn1 : 1 ≤ n := by omega
    have hnle := n_le_pow n hn1
    have hnlt := pow_lt_two_n n hn1
    rw [← hℓ] at hnle hnlt
    have hTle : (T : ℝ) ≤ a * ℓ := Nat.floor_le (by positivity)
    have hT2 : 2 * ℓ ≤ T := Nat.le_floor (by push_cast; nlinarith)
    have hsT : s ≤ T := Nat.floor_le_floor (by
      have : (0 : ℝ) ≤ ℓ := by positivity
      nlinarith)
    have hN0sq : N0 * N0 ≤ n := Nat.sqrt_le n
    have hN02 : 2 ≤ N0 := Nat.le_sqrt.mpr (by omega)

    have hF1 : T + N0 ≤ n := by
      have h2T : (2 * T : ℝ) < n := by linarith
      have h2T' : 2 * T < n := by exact_mod_cast h2T
      have : 2 * N0 ≤ N0 * N0 := Nat.mul_le_mul_right _ hN02
      omega

    have hch' : (4 * 2 ^ ℓ : ℝ) ≤ ((T.choose s : ℕ) : ℝ) ^ 2 := hch
    have hCle : T.choose s ≤ binomLE T s := by
      unfold binomLE
      exact single_le_sum (f := fun j => T.choose j) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self s))
    have h2N0 : 2 * N0 ≤ T.choose s := by
      have h1 : ((2 * N0 : ℕ) : ℝ) ^ 2 ≤ ((T.choose s : ℕ) : ℝ) ^ 2 := by
        have : ((N0 * N0 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN0sq
        push_cast at this ⊢
        nlinarith
      have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).mp h1
      exact_mod_cast h2
    have hF2 : N0 ≤ N1 := by
      rw [hN1]
      apply Nat.le_floor
      have : ((2 * N0 : ℕ) : ℝ) ≤ (binomLE T s : ℝ) := by exact_mod_cast h2N0.trans hCle
      push_cast at this
      linarith

    have hbin : binomLE T s ≤ 2 ^ T := by
      unfold binomLE
      rw [← Nat.sum_range_choose T]
      exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    have hF3 : N1 ≤ 2 ^ T := by
      have : N1 ≤ binomLE T s := by
        rw [hN1]
        apply Nat.floor_le_of_le
        have : (0 : ℝ) ≤ binomLE T s := by positivity
        linarith
      omega

    rw [prob_rank_eq a σ hF1]
    have hmc := main_count T s N0 N1 hF2 hF3
    have hpu := prob_uniformSubset T s N1 hF3
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin N0 → Vec T)))
      (fun w => LinearIndependent F₂ (fun j => lift s (w j)))
    rw [card_univ, card_seq] at hsum
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ T) ^ N0 := by positivity
    have hsum' : ((univ.filter (fun w : Fin N0 → Vec T =>
        LinearIndependent F₂ (fun j => lift s (w j)))).card : ℝ) / ((2 : ℝ) ^ T) ^ N0 =
        1 - ((univ.filter (fun w : Fin N0 → Vec T =>
        ¬ LinearIndependent F₂ (fun j => lift s (w j)))).card : ℝ) / ((2 : ℝ) ^ T) ^ N0 := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
      have : ((_ + _ : ℕ) : ℝ) = (((2 ^ T) ^ N0 : ℕ) : ℝ) := congrArg _ hsum
      push_cast at this; exact this

    have hcol : (N0 : ℝ) ^ 2 / 2 ^ T ≤ (1/2 : ℝ) ^ ℓ := by
      have h1 : (N0 : ℝ) ^ 2 ≤ 2 ^ ℓ := by
        have : ((N0 * N0 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN0sq
        push_cast at this; nlinarith
      have h2 : (2 : ℝ) ^ (2 * ℓ) ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT2
      rw [div_le_iff₀ (by positivity)]
      calc (N0 : ℝ) ^ 2 ≤ 2 ^ ℓ := h1
        _ = (1/2 : ℝ) ^ ℓ * 2 ^ (2 * ℓ) := by
            rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (1/2 : ℝ) ^ ℓ * 2 ^ T := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hsum', hpu]
    linarith
  · exact Eventually.of_forall (fun n => prob_le_one _ _)

end MaoLowDegree.Counterexample.L33

open MaoLowDegree.Counterexample

theorem solution (γ₀ : ℝ) (hγ : 0 < γ₀) (hpunct : Puncturing γ₀)
    (a σ : ℚ) (hparams : NullConditions γ₀ a σ) :
    Tendsto (fun n => prob (nullLaw n) (fun Y => liftedRank a σ Y = columns n))
      atTop (nhds 1) :=
  L33.main γ₀ hγ hpunct a σ hparams
