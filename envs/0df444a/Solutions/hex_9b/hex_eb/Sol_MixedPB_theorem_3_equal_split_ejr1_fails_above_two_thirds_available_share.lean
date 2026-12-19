-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr1_fails_above_two_thirds_available_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:27:27.312431+00:00
-- url     : https://prove2.me/submissions/53a26dbb-d7d8-43a5-99f3-68e7a2b757b0

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

namespace MixedPB

namespace E1TA

/-! Voters `Fin (g+1+M)`: the group `G = {i < g}`, one extra voter `x = g`, and `M` idle
voters `i > g` approving nothing.  Projects `Fin g ⊕ Option Bool`: `inl j` is voter `j`'s
private project (cost `e`), `inr none` is the shared project `S` approved by `G ∪ {x}`
(cost `s`), `inr (some t)` are two common projects `q_t` approved by `G` (cost `c`). -/

abbrev PP (g : ℕ) := Fin g ⊕ Option Bool

theorem card_lt (N k : ℕ) (h : k ≤ N) :
    (Finset.univ.filter fun i : Fin N => i.val < k).card = k := by
  have : (Finset.univ.filter fun i : Fin N => i.val < k) = Finset.univ.image (Fin.castLE h) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, by ext; simp⟩
    · rintro ⟨j, -, rfl⟩; simp
  rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective h)]; simp

variable (g M : ℕ) (hg : 2 ≤ g) (δ : ℝ) (hδ : 0 < δ)

def memA (i : Fin (g + 1 + M)) : PP g → Bool
  | .inl j => j.val == i.val
  | .inr none => decide (i.val ≤ g)
  | .inr (some _) => decide (i.val < g)

def A (i : Fin (g + 1 + M)) : Finset (PP g) := Finset.univ.filter fun p => memA g M i p = true

theorem mem_A_inl (i : Fin (g + 1 + M)) (j : Fin g) : Sum.inl j ∈ A g M i ↔ j.val = i.val := by
  rw [A, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, memA, beq_iff_eq]

theorem mem_A_S (i : Fin (g + 1 + M)) : (Sum.inr none : PP g) ∈ A g M i ↔ i.val ≤ g := by
  rw [A, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, memA, decide_eq_true_eq]

theorem mem_A_q (i : Fin (g + 1 + M)) (t : Bool) :
    (Sum.inr (some t) : PP g) ∈ A g M i ↔ i.val < g := by
  rw [A, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, memA, decide_eq_true_eq]

noncomputable def ee : ℝ := ((g : ℝ) + 1) / (3 * g + 1)
noncomputable def ss : ℝ := ((g : ℝ) ^ 2 - 1) / (3 * g + 1)
noncomputable def c0 : ℝ := (g : ℝ) * (g + 1) / (3 * g + 1)

noncomputable def cst : PP g → ℝ
  | .inl _ => ee g
  | .inr none => ss g
  | .inr (some _) => c0 g + δ

include hg in
theorem gR : (2 : ℝ) ≤ g := by exact_mod_cast hg

include hg in
theorem ee_pos : 0 < ee g := by
  have := gR g hg; unfold ee; positivity

include hg in
theorem ss_pos : 0 < ss g := by
  have := gR g hg; unfold ss
  apply div_pos <;> nlinarith

include hg in
theorem c0_pos : 0 < c0 g := by
  have := gR g hg; unfold c0; positivity

include hg in
theorem F1 : ss g / ((g : ℝ) + 1) = ((g : ℝ) - 1) / (3 * g + 1) := by
  have := gR g hg; unfold ss
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; ring

include hg in
theorem F2 : ee g + ss g = c0 g := by
  have := gR g hg; unfold ee ss c0
  rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]; ring

theorem F3 : (g : ℝ) * ee g = c0 g := by
  unfold ee c0; rw [mul_div_assoc']

include hg in
theorem F4 : (g : ℝ) * (1 - ss g / ((g : ℝ) + 1) - ee g) = c0 g := by
  have := gR g hg
  rw [F1 g hg]; unfold ee c0
  field_simp; ring

include hg in
theorem F6 : ss g / ((g : ℝ) + 1) + ee g ≤ 1 := by
  have := gR g hg
  rw [F1 g hg]; unfold ee
  rw [← add_div, div_le_one (by positivity)]; linarith

include hg hδ in
theorem cst_pos (p : PP g) : 0 < cst g δ p := by
  have := c0_pos g hg
  rcases p with j | _ | t
  · exact ee_pos g hg
  · exact ss_pos g hg
  · show 0 < c0 g + δ; linarith

noncomputable def I0 : Instance (g + 1 + M) (PP g) where
  budget := ((g + 1 + M : ℕ) : ℝ)
  approvals := A g M
  cost := cst g δ
  n_pos := by omega
  budget_pos := by positivity
  cost_pos := cst_pos g hg δ hδ
  support_nonempty := by
    intro p
    rcases p with j | _ | t
    · exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_A_inl g M _ j).2 rfl⟩⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_A_S g M _).2 (by show 0 ≤ g; omega)⟩⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_A_q g M _ t).2 (by show 0 < g; omega)⟩⟩

theorem I0_app : (I0 g M hg δ hδ).approvals = A g M := rfl
theorem I0_budget : (I0 g M hg δ hδ).budget = ((g + 1 + M : ℕ) : ℝ) := rfl
theorem cost_inl (j : Fin g) : (I0 g M hg δ hδ).cost (Sum.inl j) = ee g := rfl
theorem cost_S : (I0 g M hg δ hδ).cost (Sum.inr none) = ss g := rfl
theorem cost_q (t : Bool) : (I0 g M hg δ hδ).cost (Sum.inr (some t)) = c0 g + δ := rfl

theorem supp_inl (j : Fin g) :
    supporters (I0 g M hg δ hδ) (Sum.inl j) = {⟨j.val, by omega⟩} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I0_app,
    mem_A_inl, Finset.mem_singleton]
  constructor
  · intro h; ext; simp [h]
  · rintro rfl; rfl

def Sset : Finset (Fin (g + 1 + M)) := Finset.univ.filter fun i => i.val < g + 1
def Gset : Finset (Fin (g + 1 + M)) := Finset.univ.filter fun i => i.val < g

theorem card_Sset : (Sset g M).card = g + 1 := card_lt _ _ (by omega)
theorem card_Gset : (Gset g M).card = g := card_lt _ _ (by omega)

theorem supp_S : supporters (I0 g M hg δ hδ) (Sum.inr none) = Sset g M := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I0_app,
    mem_A_S, Sset]; omega

theorem supp_q (t : Bool) : supporters (I0 g M hg δ hδ) (Sum.inr (some t)) = Gset g M := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I0_app,
    mem_A_q, Gset]

def isPre : PP g → Bool
  | .inr (some _) => false
  | _ => true

def pre : Finset (PP g) := Finset.univ.filter fun p => isPre g p = true

theorem mem_pre (p : PP g) : p ∈ pre g ↔ isPre g p = true := by
  rw [pre, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
theorem S_mem_pre : (Sum.inr none : PP g) ∈ pre g := (mem_pre g _).2 rfl
theorem inl_mem_pre (j : Fin g) : (Sum.inl j : PP g) ∈ pre g := (mem_pre g _).2 rfl
theorem q_not_mem_pre (t : Bool) : (Sum.inr (some t) : PP g) ∉ pre g := by
  rw [mem_pre]; simp [isPre]

theorem mem_pre_cases (p : PP g) (hp : p ∈ pre g) :
    p = Sum.inr none ∨ ∃ j, p = Sum.inl j := by
  rcases p with j | _ | t
  · exact Or.inr ⟨j, rfl⟩
  · exact Or.inl rfl
  · exact absurd hp (q_not_mem_pre g t)

theorem not_pre_cases (p : PP g) (hp : p ∉ pre g) : ∃ t, p = Sum.inr (some t) := by
  rcases p with j | _ | t
  · exact absurd (inl_mem_pre g j) hp
  · exact absurd (S_mem_pre g) hp
  · exact ⟨t, rfl⟩

theorem card_pre : (pre g).card = g + 1 := by
  have : pre g = insert (Sum.inr none) (Finset.univ.image Sum.inl) := by
    ext p; rw [mem_pre]; rcases p with j | _ | t <;> simp [isPre]
  rw [this, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inl_injective]; simp

theorem costSet_pre_sub (X : Finset (PP g)) (hX : X ⊆ pre g) (hS : Sum.inr none ∈ X) :
    costSet (I0 g M hg δ hδ) X = ss g + ((X.card : ℝ) - 1) * ee g := by
  unfold costSet
  rw [← Finset.add_sum_erase X _ hS, cost_S]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => ee g), Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem hS]
  · rw [Nat.cast_sub (Finset.card_pos.2 ⟨_, hS⟩)]; simp
  · intro p hp
    rcases mem_pre_cases g p (hX (Finset.mem_of_mem_erase hp)) with rfl | ⟨j, rfl⟩
    · exact absurd rfl (Finset.ne_of_mem_erase hp)
    · rfl

noncomputable def BG : ℝ := ss g + (g : ℝ) * ee g

theorem costSet_pre : costSet (I0 g M hg δ hδ) (pre g) = BG g := by
  rw [costSet_pre_sub g M hg δ hδ _ le_rfl (S_mem_pre g), card_pre, BG]; push_cast; ring

theorem greedy_aux : ∀ m : ℕ, ∀ X : Finset (PP g), X ⊆ pre g → Sum.inr none ∈ X →
    (pre g \ X).card = m → GreedyRun (I0 g M hg δ hδ) (BG g) .standard X (pre g) := by
  have hee := ee_pos g hg
  intro m
  induction m with
  | zero =>
    intro X hX hS hm
    have hsub : pre g ⊆ X := by
      intro p hp; by_contra hpS
      have : p ∈ pre g \ X := Finset.mem_sdiff.2 ⟨hp, hpS⟩
      rw [Finset.card_eq_zero.1 hm] at this; simp at this
    have hXe : X = pre g := Finset.Subset.antisymm hX hsub
    subst hXe
    apply GreedyRun.stop
    intro p hp
    rw [costSet_pre]
    have := cst_pos g hg δ hδ p
    show BG g < BG g + cst g δ p
    linarith
  | succ m ih =>
    intro X hX hS hm
    obtain ⟨r, hr⟩ : (pre g \ X).Nonempty := by rw [← Finset.card_pos]; omega
    rw [Finset.mem_sdiff] at hr
    obtain ⟨j, rfl⟩ : ∃ j, r = Sum.inl j := by
      rcases mem_pre_cases g r hr.1 with h | h
      · subst h; exact absurd hS hr.2
      · exact h
    have hcardX : X.card + (m + 1) = g + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hX
      rw [hm, card_pre] at h1; omega
    have hcX := costSet_pre_sub g M hg δ hδ X hX hS
    have hXg : (X.card : ℝ) ≤ g := by exact_mod_cast (by omega : X.card ≤ g)
    refine GreedyRun.step_standard _ _ (Sum.inl j) rfl ⟨⟨hr.2, ?_⟩, fun q hq => ?_⟩ ?_
    · rw [hcX, cost_inl, BG]; nlinarith
    · rcases q with j' | _ | t
      · rw [supp_inl, supp_inl, Finset.card_singleton, Finset.card_singleton]
      · exact absurd hS hq.1
      · exfalso
        have h2 := hq.2
        rw [hcX, cost_q, BG, ← F3 g] at h2
        have hX1 : (1 : ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hS⟩
        nlinarith
    · apply ih
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact hr.1
        · exact hX hp
      · exact Finset.mem_insert_of_mem hS
      · have : pre g \ insert (Sum.inl j) X = (pre g \ X).erase (Sum.inl j) := by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hr), hm]; rfl

theorem greedy : IsGreedyOutcome (I0 g M hg δ hδ) .standard (BG g) ∅ (pre g) := by
  have hee := ee_pos g hg
  have hss := ss_pos g hg
  refine GreedyRun.step_standard _ _ (Sum.inr none) rfl ⟨⟨by simp, ?_⟩, fun q _ => ?_⟩ ?_
  · rw [costSet, Finset.sum_empty, cost_S, BG]; nlinarith [gR g hg]
  · rw [supp_S, card_Sset]
    rcases q with j | _ | t
    · rw [supp_inl, Finset.card_singleton]; omega
    · rw [supp_S, card_Sset]
    · rw [supp_q, card_Gset]; omega
  · apply greedy_aux g M hg δ hδ _ _ (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | h
      · exact S_mem_pre g
      · exact absurd h (Finset.notMem_empty _)) (Finset.mem_insert_self _ _) rfl

noncomputable def πv (i : Fin (g + 1 + M)) : ℝ :=
  if i.val < g then ss g / ((g : ℝ) + 1) + ee g
  else if i.val = g then ss g / ((g : ℝ) + 1) else 0

theorem pre_inter_G (i : Fin (g + 1 + M)) (hi : i.val < g) :
    pre g ∩ A g M i = {Sum.inr none, Sum.inl ⟨i.val, hi⟩} := by
  ext p
  rcases p with j | _ | t
  · simp only [Finset.mem_inter, inl_mem_pre, true_and, mem_A_inl, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, false_or, Sum.inl.injEq]
    constructor
    · intro h; ext; exact h
    · rintro rfl; rfl
  · simp only [Finset.mem_inter, S_mem_pre, true_and, mem_A_S, Finset.mem_insert,
      Finset.mem_singleton, true_or, iff_true]; omega
  · simp [q_not_mem_pre]

theorem pre_inter_x (i : Fin (g + 1 + M)) (hi : i.val = g) :
    pre g ∩ A g M i = {Sum.inr none} := by
  ext p
  rcases p with j | _ | t
  · simp only [Finset.mem_inter, inl_mem_pre, true_and, mem_A_inl, Finset.mem_singleton,
      reduceCtorEq, iff_false]
    intro h; have := j.isLt; omega
  · simp only [Finset.mem_inter, S_mem_pre, true_and, mem_A_S, Finset.mem_singleton,
      iff_true]; omega
  · simp [q_not_mem_pre]

theorem pre_inter_idle (i : Fin (g + 1 + M)) (hi : g < i.val) : pre g ∩ A g M i = ∅ := by
  ext p
  rcases p with j | _ | t
  · simp only [Finset.mem_inter, inl_mem_pre, true_and, mem_A_inl, Finset.notMem_empty,
      iff_false]
    intro h; have := j.isLt; omega
  · simp only [Finset.mem_inter, S_mem_pre, true_and, mem_A_S, Finset.notMem_empty,
      iff_false]; omega
  · simp [q_not_mem_pre]

theorem π_val : equalSplitPayment (I0 g M hg δ hδ) (pre g) = πv g M := by
  funext i
  unfold equalSplitPayment πv
  rw [I0_app]
  by_cases hi : i.val < g
  · rw [if_pos hi, pre_inter_G g M i hi, Finset.sum_insert (by simp), Finset.sum_singleton,
      supp_S, supp_inl, cost_S, cost_inl, card_Sset]
    simp
  · rw [if_neg hi]
    by_cases hx : i.val = g
    · rw [if_pos hx, pre_inter_x g M i hx, Finset.sum_singleton, supp_S, cost_S, card_Sset]
      simp
    · rw [if_neg hx, pre_inter_idle g M i (by omega), Finset.sum_empty]

include hg in
theorem πv_le (i : Fin (g + 1 + M)) : 0 ≤ πv g M i ∧ πv g M i ≤ 1 := by
  have h6 := F6 g hg
  have he := ee_pos g hg; have hs := ss_pos g hg
  have : 0 ≤ ss g / ((g : ℝ) + 1) := by positivity
  unfold πv; split_ifs <;> constructor <;> linarith

noncomputable def bv (i : Fin (g + 1 + M)) : ℝ := 1 - πv g M i

include hg in
theorem bv_eq (i : Fin (g + 1 + M)) : bv g M i = max 0 (1 - πv g M i) := by
  have h := πv_le g M hg i
  unfold bv; rw [max_eq_right (by linarith)]

theorem sum_πv : ∑ i, πv g M i = BG g := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
  have h1 : ∀ j : Fin g, πv g M (Fin.castAdd M (Fin.castSucc j)) = ss g / ((g : ℝ) + 1) + ee g := by
    intro j; unfold πv; rw [if_pos (by simp)]
  have h2 : πv g M (Fin.castAdd M (Fin.last g)) = ss g / ((g : ℝ) + 1) := by
    unfold πv; rw [if_neg (by simp), if_pos (by simp)]
  have h3 : ∀ j : Fin M, πv g M (Fin.natAdd (g + 1) j) = 0 := by
    intro j; unfold πv; rw [if_neg (by simp; omega), if_neg (by simp; omega)]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), h2, Finset.sum_congr rfl (fun j _ => h3 j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_const_zero,
    add_zero, BG]
  have : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  field_simp; ring

theorem sum_bv : ∑ i, bv g M i = ((g + 1 + M : ℕ) : ℝ) - BG g := by
  unfold bv
  rw [Finset.sum_sub_distrib, sum_πv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

noncomputable def αv : ℝ := (((g + 1 + M : ℕ) : ℝ) - BG g) / ((g + 1 + M : ℕ) : ℝ)

theorem water : IsRebalanced (I0 g M hg δ hδ) (αv g M) (πv g M) (bv g M) ∧
    IsMinimumEndowment (πv g M) (bv g M) 1 := by
  apply rebalancing_water_filling_is_optimal (I0 g M hg δ hδ) (αv g M) (πv g M) (bv g M) 1
  · exact bv_eq g M hg
  · rw [I0_budget, αv, sum_bv]
    have : (0 : ℝ) < ((g + 1 + M : ℕ) : ℝ) := by positivity
    field_simp
  · exact ⟨⟨0, by omega⟩, (πv_le g M hg _).2⟩

theorem profile : IsPreallocationProfile (I0 g M hg δ hδ) (pre g) (αv g M)
    (equalSplitPayment (I0 g M hg δ hδ) (pre g)) (bv g M) := by
  rw [π_val]
  refine ⟨?_, ⟨fun i => (πv_le g M hg i).1, ?_⟩, (water g M hg δ hδ).1⟩
  · rw [αv, ← sum_bv]
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun i _ => by rw [bv_eq g M hg]; exact le_max_left _ _
  · rw [sum_πv, costSet_pre]

theorem mes : IsCostMESOutcome (I0 g M hg δ hδ) (pre g) (bv g M) (pre g) := by
  refine ⟨⟨pre g, bv g M⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  obtain ⟨t, rfl⟩ := not_pre_cases g p hp
  unfold SupporterFunds
  rw [supp_q, cost_q]
  have hb : ∀ i ∈ Gset g M, bv g M i = 1 - ss g / ((g : ℝ) + 1) - ee g := by
    intro i hi
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold bv πv; rw [if_pos hi]; ring
  show ∑ i ∈ Gset g M, bv g M i < _
  rw [Finset.sum_congr rfl hb, Finset.sum_const, card_Gset, nsmul_eq_mul, F4 g hg]
  linarith

theorem sat_G (i : Fin (g + 1 + M)) (hi : i.val < g) :
    costSatisfaction (I0 g M hg δ hδ) i (pre g) = c0 g := by
  unfold costSatisfaction costSet
  rw [I0_app, pre_inter_G g M i hi, Finset.sum_insert (by simp), Finset.sum_singleton,
    cost_S, cost_inl, add_comm, F2 g hg]

def Tset : Finset (PP g) := {Sum.inr (some true), Sum.inr (some false)}

theorem not_ejr1 (a : ℝ) (ha : 2 * (c0 g + δ) ≤ a * g) :
    ¬ EJR1 (I0 g M hg δ hδ) a (pre g) := by
  intro h
  have hcoh : IsCohesive (I0 g M hg δ hδ) a (Gset g M) (Tset g) := by
    refine ⟨⟨⟨0, by omega⟩, by simp [Gset]; omega⟩, ?_, ?_⟩
    · intro p hp
      simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hp
      rw [commonApproved, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [I0_app]
      rcases hp with rfl | rfl <;> exact (mem_A_q g M i _).2 hi
    · unfold costSet Tset
      rw [Finset.sum_insert (by simp), Finset.sum_singleton, cost_q, cost_q, card_Gset, I0_budget]
      have : (0 : ℝ) < ((g + 1 + M : ℕ) : ℝ) := by positivity
      have e : a * (g : ℝ) * ((g + 1 + M : ℕ) : ℝ) / (((g + 1 + M : ℕ) : ℝ)) = a * g := by
        field_simp
      rw [e]; linarith
  rcases h (Gset g M) (Tset g) hcoh with hT | ⟨i, hi, p, hp, hlt⟩
  · exact q_not_mem_pre g true (hT (by simp [Tset]))
  · simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_sdiff] at hp
    obtain ⟨t, rfl⟩ := not_pre_cases g p hp.2
    rw [sat_G g M hg δ hδ i hi, cost_q] at hlt
    unfold costSet Tset at hlt
    rw [Finset.sum_insert (by simp), Finset.sum_singleton, cost_q, cost_q] at hlt
    linarith

end E1TA

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 2 / 3 < θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (θ * α) Pstar := by
  intro h
  have h32 : 0 < 3 * θ - 2 := by linarith
  have hθ0 : 0 < θ := by linarith
  set g : ℕ := ⌈(2 - θ) / (3 * θ - 2)⌉₊ + 2 with hgdef
  have hg : 2 ≤ g := by omega
  have hgR : (2 - θ) / (3 * θ - 2) + 1 ≤ (g : ℝ) := by
    rw [hgdef]; push_cast
    have := Nat.le_ceil ((2 - θ) / (3 * θ - 2)); linarith
  have hkey : 2 * (g : ℝ) + 2 < θ * (3 * g + 1) := by
    have h1 : (2 - θ) / (3 * θ - 2) * (3 * θ - 2) = 2 - θ := div_mul_cancel₀ _ h32.ne'
    have h2 : ((2 - θ) / (3 * θ - 2) + 1) * (3 * θ - 2) ≤ (g : ℝ) * (3 * θ - 2) :=
      mul_le_mul_of_nonneg_right hgR h32.le
    nlinarith
  have hg3 : (0 : ℝ) < 3 * g + 1 := by positivity
  have hgpos : (0 : ℝ) < g := by positivity
  -- r := 2 c0 / g < θ
  set r : ℝ := 2 * E1TA.c0 g / g with hrdef
  have hr : r < θ := by
    rw [hrdef, E1TA.c0, div_lt_iff₀ hgpos, mul_div_assoc', div_lt_iff₀ hg3]; nlinarith
  have hr0 : 0 < r := by
    rw [hrdef]; have := E1TA.c0_pos g hg; positivity
  set ε : ℝ := 1 - r / θ with hεdef
  have hε : 0 < ε := by
    rw [hεdef, sub_pos, div_lt_one hθ0]; exact hr
  have hBG : 0 < E1TA.BG g := by
    unfold E1TA.BG; have := E1TA.ss_pos g hg; have := E1TA.ee_pos g hg; positivity
  set M : ℕ := ⌈E1TA.BG g / ε⌉₊ with hMdef
  have hN : E1TA.BG g / ε < ((g + 1 + M : ℕ) : ℝ) := by
    have := Nat.le_ceil (E1TA.BG g / ε)
    rw [← hMdef] at this; push_cast; linarith
  have hNpos : (0 : ℝ) < ((g + 1 + M : ℕ) : ℝ) := by positivity
  -- θ α g > 2 c0
  have hα : r < θ * E1TA.αv g M := by
    unfold E1TA.αv
    rw [div_lt_iff₀ hε] at hN
    have hfrac : E1TA.BG g / ((g + 1 + M : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]; linarith
    have : (((g + 1 + M : ℕ) : ℝ) - E1TA.BG g) / ((g + 1 + M : ℕ) : ℝ) =
        1 - E1TA.BG g / ((g + 1 + M : ℕ) : ℝ) := by field_simp
    rw [this]
    have hrθ : r = θ * (1 - ε) := by rw [hεdef]; field_simp; ring
    rw [hrθ]; nlinarith
  set δ : ℝ := (θ * E1TA.αv g M * g - 2 * E1TA.c0 g) / 2 with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    have : r * g < θ * E1TA.αv g M * g := by nlinarith
    rw [hrdef, div_mul_cancel₀ _ hgpos.ne'] at this
    linarith
  have h1 := h (E1TA.I0 g M hg δ hδ) (E1TA.BG g) (E1TA.pre g) (E1TA.pre g) (E1TA.αv g M)
    (equalSplitPayment (E1TA.I0 g M hg δ hδ) (E1TA.pre g)) (E1TA.bv g M)
    (E1TA.greedy g M hg δ hδ) rfl (E1TA.profile g M hg δ hδ) (E1TA.mes g M hg δ hδ)
  exact E1TA.not_ejr1 g M hg δ hδ _ (by rw [hδdef]; linarith) h1
