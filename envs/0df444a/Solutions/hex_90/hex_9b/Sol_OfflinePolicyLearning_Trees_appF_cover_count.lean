-- Prove2me | solution 1 for OfflinePolicyLearning.Trees.appF_cover_count
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:32:09.18285+00:00
-- url     : https://prove2.me/submissions/7988b6c6-65aa-4f43-a11d-addea74c8f92

import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming
import Definitions.hex_03.hex_51.Def_OfflinePolicyLearning_Trees_Setting

open Finset
open OfflinePolicyLearning.Trees

private noncomputable def below {I : Type*} (s : Finset I) (y : I → ℝ) (b : ℝ) : Finset I :=
  s.filter fun i => y i < b

private theorem below_sdiff_card {I : Type*} [DecidableEq I] (s : Finset I)
    (y : I → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ((below s y b) \ (below s y a)).card = (below s y b).card - (below s y a).card :=
  card_sdiff_of_subset (fun i hi => by
    simp only [below, mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le hab⟩)

private theorem threshold_cover {I : Type*} (s : Finset I) (y : I → ℝ)
    {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 0 < K) (hbudget : 1 ≤ (K : ℝ) * δ) :
    ∃ c : Fin K → ℝ, ∀ b : ℝ, ∃ j,
      ((s.filter fun i => ¬ (y i < b ↔ y i < c j)).card : ℝ) ≤ δ * s.card := by
  classical
  -- Consecutive ranks in a single bucket differ by at most the error budget.
  let w := ⌊δ * (s.card : ℝ)⌋₊ + 1
  have hw : 0 < w := by dsimp [w]; omega
  have hsize : s.card < K * w := by
    have hw' : δ * (s.card : ℝ) < (w : ℝ) := by
      simpa [w] using Nat.lt_floor_add_one (δ * (s.card : ℝ))
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have h := calc
      (s.card : ℝ) = 1 * (s.card : ℝ) := (one_mul _).symm
      _ ≤ ((K : ℝ) * δ) * s.card := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ < (K : ℝ) * w := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hw' hK'
    exact_mod_cast h
  let bucket (b : ℝ) : Fin K := ⟨(below s y b).card / w,
    (Nat.div_lt_iff_lt_mul hw).2 ((card_filter_le s _).trans_lt hsize)⟩
  let c (j : Fin K) : ℝ := if h : ∃ b, bucket b = j then h.choose else 0
  refine ⟨c, fun b => ⟨bucket b, ?_⟩⟩
  have hrep : bucket (c (bucket b)) = bucket b := by
    have hex : ∃ a, bucket a = bucket b := ⟨b, rfl⟩
    simpa only [c, dif_pos hex] using hex.choose_spec
  let a := c (bucket b)
  change bucket a = bucket b at hrep
  have hquot : (below s y a).card / w = (below s y b).card / w := congrArg Fin.val hrep
  have ha := Nat.mod_add_div (below s y a).card w
  have hb := Nat.mod_add_div (below s y b).card w
  have hra := Nat.mod_lt (below s y a).card hw
  have hrb := Nat.mod_lt (below s y b).card hw
  rw [hquot] at ha
  have hfloor := Nat.floor_le (show 0 ≤ δ * (s.card : ℝ) by positivity)
  suffices hm : (s.filter fun i => ¬ (y i < b ↔ y i < a)).card < w by
    have hm' : (s.filter fun i => ¬ (y i < b ↔ y i < a)).card ≤ ⌊δ * (s.card : ℝ)⌋₊ := by
      simpa only [w, Nat.lt_succ_iff] using hm
    exact (Nat.cast_le.mpr hm').trans hfloor
  rcases le_total a b with hab | hba
  · have heq : (s.filter fun i => ¬ (y i < b ↔ y i < a)) = below s y b \ below s y a := by
      ext i
      have himp : y i < a → y i < b := fun h => h.trans_le hab
      simp only [below, mem_filter, mem_sdiff]
      tauto
    rw [heq, below_sdiff_card s y hab]
    omega
  · have heq : (s.filter fun i => ¬ (y i < b ↔ y i < a)) = below s y a \ below s y b := by
      ext i
      have himp : y i < b → y i < a := fun h => h.trans_le hba
      simp only [below, mem_filter, mem_sdiff]
      tauto
    rw [heq, below_sdiff_card s y hba]
    omega

private def treeCount (p d K k : ℕ) : ℕ :=
  p ^ (2 ^ k - 1) * K ^ (2 ^ k - 1) * d ^ (2 ^ k)

private theorem treeCount_succ (p d K k : ℕ) :
    treeCount p d K (k + 1) = p * K * (treeCount p d K k * treeCount p d K k) := by
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by
    rw [pow_succ]; omega
  have hleaves : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
  unfold treeCount
  rw [hexp, hleaves]
  simp only [pow_add, pow_one]
  ring

private theorem tree_cover {p d n K : ℕ} (x : Fin n → (Fin p → ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hbudget : 1 ≤ (K : ℝ) * δ) (k : ℕ) :
    ∀ s : Finset (Fin n), ∃ c : Fin (treeCount p d K k) → DTree p d (k + 1),
      ∀ T : DTree p d (k + 1), ∃ i,
        ((s.filter fun j => T.eval (x j) ≠ (c i).eval (x j)).card : ℝ) ≤ (k : ℝ) * δ * s.card := by
  classical
  induction k with
  | zero =>
    intro s
    let e : Fin (treeCount p d K 0) ≃ Fin d := finCongr (by simp [treeCount])
    refine ⟨fun i => .leaf (e i), ?_⟩
    intro T
    cases T with
    | leaf a => exact ⟨e.symm a, by simp⟩
    | node _ _ l _ => cases l
  | succ k ih =>
    intro s
    choose thresholds hthresholds using fun j : Fin p =>
      threshold_cover s (fun i => x i j) hδ hK hbudget
    -- Each candidate split determines the samples used to build its child covers.
    let left (j : Fin p) (b : Fin K) := s.filter fun i => x i j < thresholds j b
    let right (j : Fin p) (b : Fin K) := s.filter fun i => ¬ x i j < thresholds j b
    choose l hl using fun j b => ih (left j b)
    choose r hr using fun j b => ih (right j b)
    let N := treeCount p d K k
    let e : (Fin p × Fin K) × (Fin N × Fin N) ≃ Fin (treeCount p d K (k + 1)) :=
      ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
        (finCongr (treeCount_succ p d K k).symm)
    let center (t : (Fin p × Fin K) × (Fin N × Fin N)) : DTree p d (k + 1 + 1) :=
      .node t.1.1 (thresholds t.1.1 t.1.2) (l t.1.1 t.1.2 t.2.1) (r t.1.1 t.1.2 t.2.2)
    refine ⟨fun i => center (e.symm i), ?_⟩
    intro T
    cases T with
    | node j b T₁ T₂ =>
      obtain ⟨b', hb'⟩ := hthresholds j b
      obtain ⟨i₁, hi₁⟩ := hl j b' T₁
      obtain ⟨i₂, hi₂⟩ := hr j b' T₂
      refine ⟨e ((j, b'), (i₁, i₂)), ?_⟩
      simp only [Equiv.symm_apply_apply, center]
      let B := s.filter fun i => ¬ (x i j < b ↔ x i j < thresholds j b')
      let E₁ := (left j b').filter fun i => T₁.eval (x i) ≠ (l j b' i₁).eval (x i)
      let E₂ := (right j b').filter fun i => T₂.eval (x i) ≠ (r j b' i₂).eval (x i)
      let E := s.filter fun i => (DTree.node j b T₁ T₂).eval (x i) ≠
        (DTree.node j (thresholds j b') (l j b' i₁) (r j b' i₂)).eval (x i)
      have hsub : E ⊆ B ∪ (E₁ ∪ E₂) := by
        intro i hi
        have hi' := mem_filter.mp hi
        simp only [DTree.eval] at hi'
        simp only [B, E₁, E₂, left, right, mem_union, mem_filter]
        by_cases h : x i j < b <;> by_cases h' : x i j < thresholds j b' <;>
          simp [h, h'] at hi' ⊢ <;> tauto
      have hcard := (card_le_card hsub).trans
        ((card_union_le B (E₁ ∪ E₂)).trans (Nat.add_le_add_left (card_union_le E₁ E₂) _))
      have hsplit : (left j b').card + (right j b').card = s.card :=
        card_filter_add_card_filter_not _
      have hsplit' : ((left j b').card : ℝ) + (right j b').card = s.card := by exact_mod_cast hsplit
      have hcard' : (E.card : ℝ) ≤ (B.card : ℝ) + ((E₁.card : ℝ) + E₂.card) := by
        exact_mod_cast hcard
      change (B.card : ℝ) ≤ δ * s.card at hb'
      change (E₁.card : ℝ) ≤ (k : ℝ) * δ * (left j b').card at hi₁
      change (E₂.card : ℝ) ≤ (k : ℝ) * δ * (right j b').card at hi₂
      refine hcard'.trans ((add_le_add hb' (add_le_add hi₁ hi₂)).trans_eq ?_)
      rw [← mul_add, hsplit', Nat.cast_succ]
      ring

theorem solution (p d L : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d) (hL : 1 ≤ L) (ε : ℝ)
    (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) (x : Fin n → (Fin p → ℝ)) :
    ∃ c : Fin (p ^ (2 ^ L - 1) * ⌈(L : ℝ) / ε⌉₊ ^ (2 ^ L - 1) * d ^ (2 ^ L)) →
        ((Fin p → ℝ) → Fin d),
      (∀ i, c i ∈ treePolicies p d L) ∧
        ∀ π ∈ treePolicies p d L, ∃ i, OfflinePolicyLearning.Regret.hammingDist x π (c i) ≤ ε := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  let δ := ε / ((k + 1 : ℕ) : ℝ)
  let K := ⌈((k + 1 : ℕ) : ℝ) / ε⌉₊
  have hdepth : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hδ : 0 < δ := div_pos hε hdepth
  have hceil : ((k + 1 : ℕ) : ℝ) / ε ≤ (K : ℝ) := Nat.le_ceil _
  have hbudget : 1 ≤ (K : ℝ) * δ := by
    dsimp [δ]
    rw [← mul_div_assoc, le_div_iff₀ hdepth, one_mul]
    exact (div_le_iff₀ hε).1 hceil
  have hK : 0 < K := by
    by_contra! h
    have hz : K = 0 := by omega
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa [hz] using hbudget)
  obtain ⟨c, hc⟩ := tree_cover x hδ hK hbudget k univ
  have hle : treeCount p d K k ≤ treeCount p d K (k + 1) := by
    have hleaves : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hnodes : (2 : ℕ) ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hp hnodes)
      (Nat.pow_le_pow_right hK hnodes)) (Nat.pow_le_pow_right hd hleaves)
  let index (i : Fin (treeCount p d K (k + 1))) : Fin (treeCount p d K k) :=
    if hi : i.val < treeCount p d K k then ⟨i.val, hi⟩
    else ⟨0, by unfold treeCount; positivity⟩
  refine ⟨fun i => (c (index i)).eval, fun i => ⟨c (index i), rfl⟩, ?_⟩
  rintro π ⟨T, rfl⟩
  obtain ⟨j, hj⟩ := hc T
  refine ⟨Fin.castLE hle j, ?_⟩
  have hjindex : index (Fin.castLE hle j) = j := by simp [index, j.isLt]
  change OfflinePolicyLearning.Regret.hammingDist x T.eval (c (index (Fin.castLE hle j))).eval ≤ ε
  rw [hjindex]
  unfold OfflinePolicyLearning.Regret.hammingDist
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ hn').2
  simp only [card_univ, Fintype.card_fin] at hj
  have hdepthδ : ((k + 1 : ℕ) : ℝ) * δ = ε := by dsimp [δ]; field_simp
  have hkδ : (k : ℝ) * δ ≤ ε := by
    rw [← hdepthδ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ.le
  exact hj.trans (mul_le_mul_of_nonneg_right hkδ hn'.le)
