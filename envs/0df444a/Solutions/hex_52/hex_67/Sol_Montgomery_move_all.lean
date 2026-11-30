-- Prove2me | solution 1 for Montgomery.move_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:09:00.629959+00:00
-- url     : https://prove2.me/submissions/72a040cb-d317-4230-b7a1-4920399bd5f1

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Theorems.hex_a0.hex_cb.Thm_Montgomery_abs_load_le_of_move
public import Theorems.hex_c6.hex_d1.Thm_Montgomery_sum_split_pair
public import Theorems.hex_31.hex_d4.Thm_Montgomery_moveBound_le
public import Theorems.hex_46.hex_f7.Thm_Montgomery_Dense_card_univ
public import Theorems.hex_67.hex_c8.Thm_Montgomery_aux_claim55
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_43.hex_67.Thm_Montgomery_ind_and
public import Theorems.hex_4a.hex_f9.Thm_Montgomery_ind_le_one
public import Theorems.hex_8e.hex_b9.Thm_Montgomery_ind_neg
public import Theorems.hex_5c.hex_45.Thm_Montgomery_ind_nonneg
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos
public import Theorems.hex_4d.hex_61.Thm_Montgomery_k_pos
public import Theorems.hex_1b.hex_a6.Thm_Montgomery_load_add
public import Theorems.hex_fb.hex_f7.Thm_Montgomery_load_comm
public import Theorems.hex_f8.hex_ad.Thm_Montgomery_load_smul
public import Theorems.hex_4b.hex_32.Thm_Montgomery_load_sum
public import Theorems.hex_d6.hex_71.Thm_Montgomery_move_at_vertex
public import Theorems.hex_e3.hex_fd.Thm_Montgomery_sum_load_nbrIn
public import Theorems.hex_f7.hex_4f.Thm_Montgomery_total_add
public import Theorems.hex_b0.hex_94.Thm_Montgomery_total_smul
public import Theorems.hex_62.hex_fa.Thm_Montgomery_total_sum


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 4000000
namespace Montgomery
theorem _root_.solution {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {zv : V → ℝ} {z : V → V → ℝ} (hz : Corrections G part zv z)
    {W : Finset V} (hW : ∀ j, NeighbourRich G part j {x ∈ W | part x = j})
    (hWcard : ∀ j, r * #{x ∈ W | part x = j} = #W) (hWne : W.Nonempty) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      -- E1
      (∀ p q, G.Adj p q → ¬ (p ∈ W ∧ q ∈ W) → load r G ψ p q = z p q) ∧
      -- E2
      (∀ p q, G.Adj p q → p ∈ W → q ∈ W →
        |load r G ψ p q| ≤ 12 * n ^ 2 * r ^ 2 / #W ^ 2) ∧
      -- E3
      (∀ K ∈ G.cliqueFinset r, n * r ≤ 2 * #W → |ψ K| ≤ 135 * n ^ 2 * r ^ 2 / k G part univ) ∧
      ∀ K ∈ G.cliqueFinset r, #W ≤ n → |ψ K| ≤ moveAllBound G part n W K := by
  classical
  have hG := hD.partite
  have hrpos : 0 < r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
  obtain ⟨w₀, hw₀⟩ := hWne
  have hn0 : 0 < n := hD.pos w₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk0 : (0 : ℝ) ≤ k G part univ := Nat.cast_nonneg _
  have hWpos : (0 : ℝ) < #W := by exact_mod_cast card_pos.2 ⟨w₀, hw₀⟩
  have hWle : (#W : ℝ) ≤ r * n := by
    have := card_le_univ W
    rw [hD.card_univ] at this
    exact_mod_cast this
  have hnrW : 1 ≤ n * r / (#W : ℝ) := by
    rw [le_div_iff₀ hWpos]
    linarith
  -- the traces of `W` on the parts
  let Wp : V → Finset V := fun w => {x ∈ W | part x = part w}
  have hWp_part : ∀ w, ∀ y ∈ Wp w, part y = part w := fun w y hy => (mem_filter.1 hy).2
  have hWp_card : ∀ w, (#(Wp w) : ℝ) = #W / r := by
    intro w
    have := hWcard (part w)
    rw [eq_div_iff hr0.ne']
    have : (r : ℝ) * #(Wp w) = #W := by exact_mod_cast this
    linarith
  have hWp_pos : ∀ w, (0 : ℝ) < #(Wp w) := fun w => by
    rw [hWp_card]
    positivity
  have hWp_ne : ∀ w, (Wp w).Nonempty := fun w => card_pos.1 (by exact_mod_cast hWp_pos w)
  have hWp_W : ∀ w, Wp w ⊆ W := fun w => filter_subset _ _
  -- the first round: Lemma 5.2 at every vertex outside `W`
  have H1 : ∀ w : V, ∃ φ : Finset V → ℝ, w ∉ W →
      total r G φ = 0 ∧ (∀ u, G.Adj w u → load r G φ w u = z w u) ∧
      (∀ p q, G.Adj p q → (p ∉ Wp w ∧ p ≠ w ∧ q ∉ Wp w ∧ q ≠ w) ∨
        (¬ G.Adj w p ∧ ¬ G.Adj w q) → load r G φ p q = 0) ∧
      (∀ u x, G.Adj u x → u ∈ Wp w → G.Adj w x → |load r G φ u x| ≤ 2 * |z w x| / #(Wp w)) ∧
      ∀ K ∈ G.cliqueFinset r, |φ K| ≤ moveBound G part n w (z w) (Wp w) K := by
    intro w
    by_cases hw : w ∉ W
    · obtain ⟨φ, h⟩ := move_at_vertex hD hr hn rfl (zv w) (z w)
        (fun i hi => hz.sum_eq w i hi) (hW (part w)) (hWp_ne w)
        (fun h => hw (hWp_W w h))
      exact ⟨φ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose ψ1 hψ1 using H1
  -- the corrections left after the first round
  let z' : V → V → ℝ := fun p q => z p q - 1 / 2 * ∑ w ∈ Wᶜ, load r G (ψ1 w) p q
  let zv' : V → ℝ := fun v => zv v - 1 / 2 * ∑ w ∈ Wᶜ, vload r G (ψ1 w) v
  have hz'sum : ∀ v i, i ≠ part v → ∑ u ∈ nbrIn G part v i, z' v u = zv' v := by
    intro v i hi
    simp only [z', zv']
    rw [sum_sub_distrib, ← mul_sum, sum_comm, hz.sum_eq v i hi]
    congr 2
    exact sum_congr rfl fun w _ => sum_load_nbrIn hG (ψ1 w) hi
  -- the loads of one weighting of the first round on an edge `pq` avoiding its centre
  have hL1 : ∀ w ∈ Wᶜ, ∀ p q, G.Adj p q → p ≠ w → q ≠ w →
      |load r G (ψ1 w) p q| ≤ (ind (p ∈ W ∧ part w = part p) + ind (q ∈ W ∧ part w = part q)) *
        (2 * r / #W) := by
    intro w hw p q hpq hpw hqw
    have hw' : w ∉ W := mem_compl.1 hw
    obtain ⟨_, _, h2, h3, _⟩ := hψ1 w hw'
    refine (abs_load_le_of_move hG (hWp_part w) h2 h3 hpq hpw hqw).trans ?_
    have hb : ∀ x, G.Adj w x → 2 * |z w x| / #(Wp w) ≤ 2 * r / #W := by
      intro x hx
      rw [hWp_card, div_div_eq_mul_div]
      have := hz.abs_le w x hx
      rw [div_le_div_iff_of_pos_right hWpos]
      nlinarith
    rw [add_mul]
    refine add_le_add ?_ ?_
    · by_cases c : p ∈ Wp w ∧ G.Adj w q
      · rw [ind_pos c, one_mul, ind_pos ⟨hWp_W w c.1, (hWp_part w p c.1).symm⟩, one_mul]
        exact hb q c.2
      · rw [ind_neg c, zero_mul]
        exact mul_nonneg (ind_nonneg _) (by positivity)
    · by_cases c : q ∈ Wp w ∧ G.Adj w p
      · rw [ind_pos c, one_mul, ind_pos ⟨hWp_W w c.1, (hWp_part w q c.1).symm⟩, one_mul]
        exact hb p c.2
      · rw [ind_neg c, zero_mul]
        exact mul_nonneg (ind_nonneg _) (by positivity)
  -- the vertices of `Wᶜ` in a given part
  have hcount_part : ∀ x : V, ∑ w ∈ Wᶜ, ind (part w = part x) ≤ n := by
    intro x
    unfold ind
    rw [sum_boole]
    have : #{w ∈ Wᶜ | part w = part x} ≤ n := by
      rw [← hD.card_part (part x)]
      exact card_le_card fun w hw => by simpa [P] using (mem_filter.1 hw).2
    exact_mod_cast this
  have hcount_part' : ∀ x : V, x ∈ W → ∑ w ∈ Wᶜ, ind (part w = part x) ≤ n - #W / r := by
    intro x hx
    unfold ind
    rw [sum_boole]
    have hsub : ({w ∈ Wᶜ | part w = part x} : Finset V) ⊆ P part (part x) \ Wp x := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      refine mem_sdiff.2 ⟨by simpa [P] using hw2, fun h => mem_compl.1 hw1 (hWp_W x h)⟩
    have hWpP : Wp x ⊆ P part (part x) := fun y hy => by simpa [P] using hWp_part x y hy
    have := card_le_card hsub
    rw [card_sdiff_of_subset hWpP, hD.card_part] at this
    have h2 : ((#{w ∈ Wᶜ | part w = part x} : ℕ) : ℝ) ≤ ((n - #(Wp x) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sub (by
      have := card_le_card hWpP
      rwa [hD.card_part] at this), hWp_card] at h2
    exact h2
  -- Claim 5.4
  have hz'eq : ∀ p q, G.Adj p q → z' p q = z p q * (1 - (ind (p ∉ W) + ind (q ∉ W)) / 2) -
      1 / 2 * ∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, load r G (ψ1 w) p q := by
    intro p q hpq
    have hne := G.ne_of_adj hpq
    simp only [z']
    rw [sum_split_pair Wᶜ (fun w => load r G (ψ1 w) p q) hne]
    have e1 : ind (p ∈ Wᶜ) * load r G (ψ1 p) p q = ind (p ∉ W) * z p q := by
      by_cases hp : p ∈ W
      · rw [ind_neg (by simpa using hp), ind_neg (not_not.2 hp)]
        ring
      · rw [ind_pos (mem_compl.2 hp), ind_pos hp, (hψ1 p hp).2.1 q hpq]
    have e2 : ind (q ∈ Wᶜ) * load r G (ψ1 q) p q = ind (q ∉ W) * z p q := by
      by_cases hq : q ∈ W
      · rw [ind_neg (by simpa using hq), ind_neg (not_not.2 hq)]
        ring
      · rw [ind_pos (mem_compl.2 hq), ind_pos hq, load_comm, (hψ1 q hq).2.1 p hpq.symm,
          hz.symm]
    rw [e1, e2]
    ring
  have hrest1 : ∀ p q, G.Adj p q →
      |∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, load r G (ψ1 w) p q| ≤
        (ind (p ∈ W) + ind (q ∈ W)) * n * (2 * r / #W) := by
    intro p q hpq
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, |load r G (ψ1 w) p q|
        ≤ ∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q,
            (ind (p ∈ W ∧ part w = part p) + ind (q ∈ W ∧ part w = part q)) * (2 * r / #W) :=
          sum_le_sum fun w hw => by
            obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
            exact hL1 w hw1 p q hpq (Ne.symm hw2.1) (Ne.symm hw2.2)
      _ ≤ ∑ w ∈ Wᶜ,
            (ind (p ∈ W ∧ part w = part p) + ind (q ∈ W ∧ part w = part q)) * (2 * r / #W) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
            mul_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (by positivity)
      _ = (ind (p ∈ W) * ∑ w ∈ Wᶜ, ind (part w = part p) +
            ind (q ∈ W) * ∑ w ∈ Wᶜ, ind (part w = part q)) * (2 * r / #W) := by
          rw [← sum_mul, sum_add_distrib]
          simp_rw [ind_and]
          rw [← mul_sum, ← mul_sum]
      _ ≤ (ind (p ∈ W) * n + ind (q ∈ W) * n) * (2 * r / #W) :=
          mul_le_mul_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left (hcount_part p) (ind_nonneg _))
            (mul_le_mul_of_nonneg_left (hcount_part q) (ind_nonneg _))) (by positivity)
      _ = (ind (p ∈ W) + ind (q ∈ W)) * n * (2 * r / #W) := by ring
  have hz'0 : ∀ p q, G.Adj p q → p ∉ W → q ∉ W → z' p q = 0 := by
    intro p q hpq hp hq
    have h := hrest1 p q hpq
    rw [ind_neg hp, ind_neg hq, add_zero, zero_mul, zero_mul, abs_nonpos_iff] at h
    rw [hz'eq p q hpq, h, ind_pos hp, ind_pos hq]
    ring
  have hz'bd : ∀ p q, G.Adj p q → |z' p q| ≤ 3 * n * r / #W := by
    intro p q hpq
    have h := hrest1 p q hpq
    have hzpq := hz.abs_le p q hpq
    have hi3 : ind (p ∈ W) + ind (q ∈ W) ≤ 2 := by
      have := ind_le_one (p ∈ W)
      have := ind_le_one (q ∈ W)
      linarith
    have hfac : |1 - (ind (p ∉ W) + ind (q ∉ W)) / 2| ≤ 1 := by
      rw [abs_le]
      have := ind_le_one (p ∉ W)
      have := ind_le_one (q ∉ W)
      have := ind_nonneg (p ∉ W)
      have := ind_nonneg (q ∉ W)
      constructor <;> linarith
    rw [hz'eq p q hpq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb1 : |z p q| * |1 - (ind (p ∉ W) + ind (q ∉ W)) / 2| ≤ 1 := by
      calc |z p q| * |1 - (ind (p ∉ W) + ind (q ∉ W)) / 2| ≤ 1 * 1 :=
            mul_le_mul hzpq hfac (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    have hb2 : 1 / 2 * |∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, load r G (ψ1 w) p q| ≤ 2 * n * r / #W := by
      have : (ind (p ∈ W) + ind (q ∈ W)) * n * (2 * r / #W) ≤ 2 * n * (2 * r / #W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi3 hn'.le) (by positivity)
      have e : (2 * n * (2 * r / #W) : ℝ) = 2 * (2 * n * r / #W) := by ring
      linarith
    have : (1 : ℝ) ≤ n * r / #W := hnrW
    have e : 3 * n * r / (#W : ℝ) = n * r / #W + 2 * n * r / #W := by ring
    linarith
  -- the second round
  have H2 : ∀ w : V, ∃ φ : Finset V → ℝ, w ∉ W →
      total r G φ = 0 ∧ (∀ u, G.Adj w u → load r G φ w u = z' w u) ∧
      (∀ p q, G.Adj p q → (p ∉ Wp w ∧ p ≠ w ∧ q ∉ Wp w ∧ q ≠ w) ∨
        (¬ G.Adj w p ∧ ¬ G.Adj w q) → load r G φ p q = 0) ∧
      (∀ u x, G.Adj u x → u ∈ Wp w → G.Adj w x → |load r G φ u x| ≤ 2 * |z' w x| / #(Wp w)) ∧
      ∀ K ∈ G.cliqueFinset r, |φ K| ≤ moveBound G part n w (z' w) (Wp w) K := by
    intro w
    by_cases hw : w ∉ W
    · obtain ⟨φ, h⟩ := move_at_vertex hD hr hn rfl (zv' w) (z' w)
        (fun i hi => hz'sum w i hi) (hW (part w)) (hWp_ne w)
        (fun h => hw (hWp_W w h))
      exact ⟨φ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose ψ2 hψ2 using H2
  let z'' : V → V → ℝ := fun p q => z' p q - ∑ w ∈ Wᶜ, load r G (ψ2 w) p q
  -- the loads of one weighting of the second round on an edge `pq` avoiding its centre
  have hL2 : ∀ w ∈ Wᶜ, ∀ p q, G.Adj p q → p ≠ w → q ≠ w →
      |load r G (ψ2 w) p q| ≤ (ind (p ∈ W ∧ part w = part p) * ind (q ∈ W) +
        ind (q ∈ W ∧ part w = part q) * ind (p ∈ W)) * (6 * n * r ^ 2 / #W ^ 2) := by
    intro w hw p q hpq hpw hqw
    have hw' : w ∉ W := mem_compl.1 hw
    obtain ⟨_, _, h2, h3, _⟩ := hψ2 w hw'
    refine (abs_load_le_of_move hG (hWp_part w) h2 h3 hpq hpw hqw).trans ?_
    have hb : ∀ x, G.Adj w x → 2 * |z' w x| / #(Wp w) ≤ ind (x ∈ W) * (6 * n * r ^ 2 / #W ^ 2) := by
      intro x hx
      by_cases hxW : x ∈ W
      · rw [ind_pos hxW, one_mul, hWp_card, div_div_eq_mul_div]
        have := hz'bd w x hx
        calc 2 * |z' w x| * r / #W ≤ 2 * (3 * n * r / #W) * r / #W := by gcongr
          _ = 6 * n * r ^ 2 / #W ^ 2 := by field_simp; ring
      · rw [ind_neg hxW, zero_mul, hz'0 w x hx hw' hxW, abs_zero, mul_zero, zero_div]
    rw [add_mul]
    refine add_le_add ?_ ?_
    · by_cases c : p ∈ Wp w ∧ G.Adj w q
      · rw [ind_pos c, one_mul, ind_pos ⟨hWp_W w c.1, (hWp_part w p c.1).symm⟩, one_mul]
        exact hb q c.2
      · rw [ind_neg c, zero_mul]
        exact mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (by positivity)
    · by_cases c : q ∈ Wp w ∧ G.Adj w p
      · rw [ind_pos c, one_mul, ind_pos ⟨hWp_W w c.1, (hWp_part w q c.1).symm⟩, one_mul]
        exact hb p c.2
      · rw [ind_neg c, zero_mul]
        exact mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (by positivity)
  -- Claim 5.5
  have hz''eq : ∀ p q, G.Adj p q → z'' p q = z' p q * (1 - ind (p ∉ W) - ind (q ∉ W)) -
      ∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, load r G (ψ2 w) p q := by
    intro p q hpq
    have hne := G.ne_of_adj hpq
    simp only [z'']
    rw [sum_split_pair Wᶜ (fun w => load r G (ψ2 w) p q) hne]
    have e1 : ind (p ∈ Wᶜ) * load r G (ψ2 p) p q = ind (p ∉ W) * z' p q := by
      by_cases hp : p ∈ W
      · rw [ind_neg (by simpa using hp), ind_neg (not_not.2 hp)]
        ring
      · rw [ind_pos (mem_compl.2 hp), ind_pos hp, (hψ2 p hp).2.1 q hpq]
    have e2 : ind (q ∈ Wᶜ) * load r G (ψ2 q) p q = ind (q ∉ W) * z' p q := by
      by_cases hq : q ∈ W
      · rw [ind_neg (by simpa using hq), ind_neg (not_not.2 hq)]
        ring
      · have hsym : z' q p = z' p q := by
          simp only [z']
          rw [hz.symm]
          congr 2
          exact sum_congr rfl fun w _ => load_comm _ _ _
        rw [ind_pos (mem_compl.2 hq), ind_pos hq, load_comm, (hψ2 q hq).2.1 p hpq.symm, hsym]
    rw [e1, e2]
    ring
  have hrest2 : ∀ p q, G.Adj p q →
      |∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, load r G (ψ2 w) p q| ≤
        ind (p ∈ W) * ind (q ∈ W) * (2 * (n - #W / r)) * (6 * n * r ^ 2 / #W ^ 2) := by
    intro p q hpq
    refine (abs_sum_le_sum_abs _ _).trans ?_
    by_cases hpW : p ∈ W
    · by_cases hqW : q ∈ W
      · rw [ind_pos hpW, ind_pos hqW, one_mul, one_mul]
        calc ∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q, |load r G (ψ2 w) p q|
            ≤ ∑ w ∈ Wᶜ with w ≠ p ∧ w ≠ q,
                (ind (part w = part p) + ind (part w = part q)) * (6 * n * r ^ 2 / #W ^ 2) :=
              sum_le_sum fun w hw => by
                obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
                refine (hL2 w hw1 p q hpq (Ne.symm hw2.1) (Ne.symm hw2.2)).trans (le_of_eq ?_)
                rw [ind_and, ind_and, ind_pos hpW, ind_pos hqW]
                ring
          _ ≤ ∑ w ∈ Wᶜ,
                (ind (part w = part p) + ind (part w = part q)) * (6 * n * r ^ 2 / #W ^ 2) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
                mul_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (by positivity)
          _ = (∑ w ∈ Wᶜ, ind (part w = part p) + ∑ w ∈ Wᶜ, ind (part w = part q)) *
                (6 * n * r ^ 2 / #W ^ 2) := by rw [← sum_mul, sum_add_distrib]
          _ ≤ ((n - #W / r) + (n - #W / r)) * (6 * n * r ^ 2 / #W ^ 2) := by
              gcongr
              · exact hcount_part' p hpW
              · exact hcount_part' q hqW
          _ = 2 * (n - #W / r) * (6 * n * r ^ 2 / #W ^ 2) := by ring
      · rw [ind_neg hqW, mul_zero, zero_mul, zero_mul]
        refine le_of_eq (sum_eq_zero fun w hw => ?_)
        obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
        have := hL2 w hw1 p q hpq (Ne.symm hw2.1) (Ne.symm hw2.2)
        rw [ind_neg hqW, ind_neg (show ¬ (q ∈ W ∧ part w = part q) from fun h => hqW h.1),
          mul_zero, zero_mul, add_zero, zero_mul] at this
        exact le_antisymm this (abs_nonneg _)
    · rw [ind_neg hpW, zero_mul, zero_mul, zero_mul]
      refine le_of_eq (sum_eq_zero fun w hw => ?_)
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      have := hL2 w hw1 p q hpq (Ne.symm hw2.1) (Ne.symm hw2.2)
      rw [ind_neg hpW, ind_neg (show ¬ (p ∈ W ∧ part w = part p) from fun h => hpW h.1),
        zero_mul, mul_zero, zero_add, zero_mul] at this
      exact le_antisymm this (abs_nonneg _)
  have hz''0 : ∀ p q, G.Adj p q → ¬ (p ∈ W ∧ q ∈ W) → z'' p q = 0 := by
    intro p q hpq hpqW
    have h := hrest2 p q hpq
    have hprod : ind (p ∈ W) * ind (q ∈ W) = 0 := by
      rw [← ind_and]
      exact ind_neg hpqW
    rw [hprod, zero_mul, zero_mul, abs_nonpos_iff] at h
    rw [hz''eq p q hpq, h, sub_zero]
    by_cases hp : p ∈ W
    · have hq : q ∉ W := fun hq => hpqW ⟨hp, hq⟩
      rw [ind_neg (not_not.2 hp), ind_pos hq]
      ring
    · by_cases hq : q ∈ W
      · rw [ind_pos hp, ind_neg (not_not.2 hq)]
        ring
      · rw [hz'0 p q hpq hp hq, zero_mul]
  have hz''bd : ∀ p q, G.Adj p q → p ∈ W → q ∈ W →
      |z'' p q| ≤ 12 * n ^ 2 * r ^ 2 / #W ^ 2 - 9 * n * r / #W := by
    intro p q hpq hp hq
    have h := hrest2 p q hpq
    rw [ind_pos hp, ind_pos hq, one_mul, one_mul] at h
    rw [hz''eq p q hpq, ind_neg (not_not.2 hp), ind_neg (not_not.2 hq), sub_zero, sub_zero,
      mul_one]
    refine (abs_sub _ _).trans ?_
    have e : 2 * ((n : ℝ) - #W / r) * (6 * n * r ^ 2 / #W ^ 2) =
        12 * n ^ 2 * r ^ 2 / #W ^ 2 - 12 * n * r / #W := aux_claim55 _ _ _ hWpos.ne' hr0.ne'
    have e2 : 12 * n ^ 2 * r ^ 2 / (#W : ℝ) ^ 2 - 9 * n * r / #W =
        3 * n * r / #W + (12 * n ^ 2 * r ^ 2 / #W ^ 2 - 12 * n * r / #W) := by ring
    rw [e2]
    exact add_le_add (hz'bd p q hpq) (h.trans (le_of_eq e))
  -- the weighting
  let ψ : Finset V → ℝ := ∑ w ∈ Wᶜ, ((1 / 2 : ℝ) • ψ1 w + ψ2 w)
  have hloadψ : ∀ p q, load r G ψ p q = z p q - z'' p q := by
    intro p q
    simp only [ψ, z'', z']
    rw [load_sum]
    simp only [load_add, load_smul]
    rw [sum_add_distrib, ← mul_sum]
    ring
  have hE1 : ∀ p q, G.Adj p q → ¬ (p ∈ W ∧ q ∈ W) → load r G ψ p q = z p q := by
    intro p q hpq h
    rw [hloadψ, hz''0 p q hpq h, sub_zero]
  have hE2 : ∀ p q, G.Adj p q → p ∈ W → q ∈ W →
      |load r G ψ p q| ≤ 12 * n ^ 2 * r ^ 2 / #W ^ 2 := by
    intro p q hpq hp hq
    rw [hloadψ]
    refine (abs_sub _ _).trans ?_
    have h1 := hz.abs_le p q hpq
    have h2 := hz''bd p q hpq hp hq
    have h3 : (1 : ℝ) ≤ 9 * n * r / #W := by
      have e : 9 * n * r / (#W : ℝ) = 9 * (n * r / #W) := by ring
      rw [e]
      linarith
    linarith
  -- the change of the weight of a clique
  have hE3 : ∀ K ∈ G.cliqueFinset r,
      |ψ K| ≤ 1 / 2 * (6 * n ^ 2 * r ^ 2 / k G part univ +
          12 * n ^ 3 * r ^ 2 * #(K ∩ W) / (#W * k G part univ)) +
        (6 * n ^ 2 * r ^ 2 / (#W * k G part univ) * (n * #(K ∩ W) + 2 * #W) +
          n * #(K ∩ W) * (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ)) *
            (n * ((#(K ∩ W) : ℝ) - 1) + 2 * #W)) := by
    intro K hK
    have hKr : #K = r := (SimpleGraph.mem_cliqueFinset_iff.1 hK).2
    have hKc := (SimpleGraph.mem_cliqueFinset_iff.1 hK).1
    set a : ℝ := (#(K ∩ W) : ℝ) with ha
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ n ^ 2 * r ^ 2 / k G part univ := by positivity
    -- counting the centres
    have hX1 : ∑ w ∈ Wᶜ, ind (w ∈ K) ≤ r := by
      unfold ind
      rw [sum_boole]
      have : #{w ∈ Wᶜ | w ∈ K} ≤ r := by
        rw [← hKr]
        exact card_le_card fun w hw => (mem_filter.1 hw).2
      exact_mod_cast this
    have hne_le : ∀ w, ind ((K ∩ Wp w).Nonempty) ≤ ∑ x ∈ K ∩ W, ind (part w = part x) := by
      intro w
      by_cases h : (K ∩ Wp w).Nonempty
      · obtain ⟨x, hx⟩ := h
        obtain ⟨hxK, hxW⟩ := mem_inter.1 hx
        rw [ind_pos ⟨x, hx⟩]
        refine le_trans ?_ (single_le_sum (fun y _ => ind_nonneg _)
          (mem_inter.2 ⟨hxK, hWp_W w hxW⟩))
        rw [ind_pos (hWp_part w x hxW).symm]
      · rw [ind_neg h]
        exact sum_nonneg fun _ _ => ind_nonneg _
    have hX2 : ∑ w ∈ Wᶜ, ind ((K ∩ Wp w).Nonempty) ≤ n * a := by
      calc ∑ w ∈ Wᶜ, ind ((K ∩ Wp w).Nonempty)
          ≤ ∑ w ∈ Wᶜ, ∑ x ∈ K ∩ W, ind (part w = part x) := sum_le_sum fun w _ => hne_le w
        _ = ∑ x ∈ K ∩ W, ∑ w ∈ Wᶜ, ind (part w = part x) := sum_comm
        _ ≤ ∑ _x ∈ K ∩ W, (n : ℝ) := sum_le_sum fun x _ => hcount_part x
        _ = n * a := by rw [sum_const, nsmul_eq_mul, ha]; ring
    -- the first round
    have hC1 : ∀ w, n * ∑ u ∈ K with G.Adj w u, |z w u| + 2 * ∑ u ∈ G.neighborFinset w, |z w u| ≤
        3 * n * r := by
      intro w
      have b1 : ∑ u ∈ K with G.Adj w u, |z w u| ≤ r := by
        calc ∑ u ∈ K with G.Adj w u, |z w u| ≤ ∑ u ∈ K with G.Adj w u, (1 : ℝ) :=
              sum_le_sum fun u hu => hz.abs_le w u (mem_filter.1 hu).2
          _ = #{u ∈ K | G.Adj w u} := by rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ r := by
              rw [← hKr]
              exact_mod_cast card_filter_le _ _
      have b2 : ∑ u ∈ G.neighborFinset w, |z w u| ≤ r * n := by
        calc ∑ u ∈ G.neighborFinset w, |z w u| ≤ ∑ _u ∈ G.neighborFinset w, (1 : ℝ) :=
              sum_le_sum fun u hu => hz.abs_le w u (by simpa using hu)
          _ = #(G.neighborFinset w) := by rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ r * n := by
              have := card_le_univ (G.neighborFinset w)
              rw [hD.card_univ] at this
              exact_mod_cast this
      nlinarith
    have hψ1K : ∀ w ∈ Wᶜ, |ψ1 w K| ≤ ind (w ∈ K) * (6 * n ^ 2 * r / k G part univ) +
        ind ((K ∩ Wp w).Nonempty) * (12 * n ^ 2 * r ^ 2 / (#W * k G part univ)) := by
      intro w hw
      refine ((hψ1 w (mem_compl.1 hw)).2.2.2.2 K hK).trans ((moveBound_le (hC1 w)).trans ?_)
      rw [hWp_card]
      apply le_of_eq
      congr 1
      · ring
      · congr 1
        field_simp
        ring
    have hS1 : ∑ w ∈ Wᶜ, |ψ1 w K| ≤
        6 * n ^ 2 * r ^ 2 / k G part univ + 12 * n ^ 3 * r ^ 2 * a / (#W * k G part univ) := by
      refine (sum_le_sum hψ1K).trans ?_
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      have t1 := mul_le_mul_of_nonneg_right hX1
        (by positivity : (0 : ℝ) ≤ 6 * n ^ 2 * r / k G part univ)
      have t2 := mul_le_mul_of_nonneg_right hX2
        (by positivity : (0 : ℝ) ≤ 12 * n ^ 2 * r ^ 2 / (#W * k G part univ))
      have e1 : (r : ℝ) * (6 * n ^ 2 * r / k G part univ) = 6 * n ^ 2 * r ^ 2 / k G part univ := by
        ring
      have e2 : n * a * (12 * n ^ 2 * r ^ 2 / (#W * k G part univ)) =
          12 * n ^ 3 * r ^ 2 * a / (#W * k G part univ) := by ring
      linarith
    -- the second round
    have hz'K : ∀ w ∈ Wᶜ, ∀ u, G.Adj w u → |z' w u| ≤ ind (u ∈ W) * (3 * n * r / #W) := by
      intro w hw u hu
      by_cases huW : u ∈ W
      · rw [ind_pos huW, one_mul]
        exact hz'bd w u hu
      · rw [ind_neg huW, zero_mul, hz'0 w u hu (mem_compl.1 hw) huW, abs_zero]
    have hC2 : ∀ w ∈ Wᶜ, n * ∑ u ∈ K with G.Adj w u, |z' w u| +
        2 * ∑ u ∈ G.neighborFinset w, |z' w u| ≤
          3 * n * r / #W * (n * #{u ∈ K ∩ W | part u ≠ part w} + 2 * #W) := by
      intro w hw
      have b1 : ∑ u ∈ K with G.Adj w u, |z' w u| ≤
          3 * n * r / #W * #{u ∈ K ∩ W | part u ≠ part w} := by
        calc ∑ u ∈ K with G.Adj w u, |z' w u|
            ≤ ∑ u ∈ K with G.Adj w u, ind (u ∈ W) * (3 * n * r / #W) :=
              sum_le_sum fun u hu => hz'K w hw u (mem_filter.1 hu).2
          _ = 3 * n * r / #W * ∑ u ∈ K with G.Adj w u, ind (u ∈ W) := by
              rw [← sum_mul]
              ring
          _ ≤ 3 * n * r / #W * #{u ∈ K ∩ W | part u ≠ part w} := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              unfold ind
              rw [sum_boole]
              have : #{u ∈ K.filter (G.Adj w ·) | u ∈ W} ≤ #{u ∈ K ∩ W | part u ≠ part w} := by
                refine card_le_card fun u hu => ?_
                simp only [mem_filter, mem_inter] at hu ⊢
                exact ⟨⟨hu.1.1, hu.2⟩, fun h => hG w u hu.1.2 h.symm⟩
              exact_mod_cast this
      have b2 : ∑ u ∈ G.neighborFinset w, |z' w u| ≤ 3 * n * r / #W * #W := by
        calc ∑ u ∈ G.neighborFinset w, |z' w u|
            ≤ ∑ u ∈ G.neighborFinset w, ind (u ∈ W) * (3 * n * r / #W) :=
              sum_le_sum fun u hu => hz'K w hw u (by simpa using hu)
          _ = 3 * n * r / #W * ∑ u ∈ G.neighborFinset w, ind (u ∈ W) := by
              rw [← sum_mul]
              ring
          _ ≤ 3 * n * r / #W * #W := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              unfold ind
              rw [sum_boole]
              exact_mod_cast card_le_card fun u hu => (mem_filter.1 hu).2
      have e : 3 * n * r / (#W : ℝ) * (n * #{u ∈ K ∩ W | part u ≠ part w} + 2 * #W) =
          n * (3 * n * r / #W * #{u ∈ K ∩ W | part u ≠ part w}) + 2 * (3 * n * r / #W * #W) := by
        ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left b1 hn'.le) (mul_le_mul_of_nonneg_left b2
        (by norm_num))
    have hb_le : ∀ w, (#{u ∈ K ∩ W | part u ≠ part w} : ℝ) ≤ a := by
      intro w
      rw [ha]
      exact_mod_cast card_filter_le _ _
    have hb_le' : ∀ w, (K ∩ Wp w).Nonempty → (#{u ∈ K ∩ W | part u ≠ part w} : ℝ) ≤ a - 1 := by
      intro w ⟨x, hx⟩
      obtain ⟨hxK, hxW⟩ := mem_inter.1 hx
      have hlt : #{u ∈ K ∩ W | part u ≠ part w} < #(K ∩ W) := by
        apply card_lt_card
        rw [ssubset_iff_of_subset (filter_subset _ _)]
        exact ⟨x, mem_inter.2 ⟨hxK, hWp_W w hxW⟩, fun h => (mem_filter.1 h).2 (hWp_part w x hxW)⟩
      have : (#{u ∈ K ∩ W | part u ≠ part w} : ℝ) + 1 ≤ #(K ∩ W) := by exact_mod_cast hlt
      rw [ha]
      linarith
    have hψ2K : ∀ w ∈ Wᶜ, |ψ2 w K| ≤
        ind (w ∈ K) * (6 * n ^ 2 * r / (#W * k G part univ) * (n * a + 2 * #W)) +
          ind ((K ∩ Wp w).Nonempty) *
            (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ) * (n * (a - 1) + 2 * #W)) := by
      intro w hw
      refine ((hψ2 w (mem_compl.1 hw)).2.2.2.2 K hK).trans ((moveBound_le (hC2 w hw)).trans ?_)
      rw [hWp_card]
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        have hb := hb_le w
        have e : (2 * n * (3 * n * r / #W * (n * #{u ∈ K ∩ W | part u ≠ part w} + 2 * #W)) /
            k G part univ : ℝ) = 6 * n ^ 2 * r / (#W * k G part univ) *
              (n * #{u ∈ K ∩ W | part u ≠ part w} + 2 * #W) := by
          field_simp
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      · by_cases hne : (K ∩ Wp w).Nonempty
        · rw [ind_pos hne, one_mul, one_mul]
          have hb := hb_le' w hne
          have e : (4 * n * (3 * n * r / #W * (n * #{u ∈ K ∩ W | part u ≠ part w} + 2 * #W)) /
              (#W / r * k G part univ) : ℝ) = 12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ) *
                (n * #{u ∈ K ∩ W | part u ≠ part w} + 2 * #W) := by
            field_simp
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        · rw [ind_neg hne, zero_mul, zero_mul]
    have hS2 : ∑ w ∈ Wᶜ, |ψ2 w K| ≤
        6 * n ^ 2 * r ^ 2 / (#W * k G part univ) * (n * a + 2 * #W) +
          n * a * (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ)) * (n * (a - 1) + 2 * #W) := by
      refine (sum_le_sum hψ2K).trans ?_
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      have hT1 : 0 ≤ 6 * n ^ 2 * r / (#W * k G part univ) * (n * a + 2 * #W) := by positivity
      have t1 := mul_le_mul_of_nonneg_right hX1 hT1
      have e1 : (r : ℝ) * (6 * n ^ 2 * r / (#W * k G part univ) * (n * a + 2 * #W)) =
          6 * n ^ 2 * r ^ 2 / (#W * k G part univ) * (n * a + 2 * #W) := by ring
      by_cases ha1 : 1 ≤ a
      · have hT2 : 0 ≤ 12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ) * (n * (a - 1) + 2 * #W) :=
          mul_nonneg (by positivity) (by nlinarith)
        have t2 := mul_le_mul_of_nonneg_right hX2 hT2
        have e2 : n * a * (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ) * (n * (a - 1) + 2 * #W)) =
            n * a * (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ)) * (n * (a - 1) + 2 * #W) := by
          ring
        linarith
      · have ha00 : #(K ∩ W) = 0 := by
          have : (#(K ∩ W) : ℝ) < 1 := by rw [← ha]; linarith
          exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
        have hzero : ∀ w ∈ Wᶜ, ind ((K ∩ Wp w).Nonempty) = 0 := by
          intro w _
          refine ind_neg fun ⟨x, hx⟩ => ?_
          obtain ⟨hxK, hxW⟩ := mem_inter.1 hx
          rw [card_eq_zero] at ha00
          exact (eq_empty_iff_forall_notMem.1 ha00) x (mem_inter.2 ⟨hxK, hWp_W w hxW⟩)
        rw [sum_eq_zero hzero, zero_mul, add_zero]
        have : (a : ℝ) = 0 := by rw [ha, ha00, Nat.cast_zero]
        rw [this] at t1 e1 ⊢
        simp only [mul_zero, zero_mul, add_zero, zero_add] at t1 e1 ⊢
        linarith
    have hψK : ψ K = ∑ w ∈ Wᶜ, (1 / 2 * ψ1 w K + ψ2 w K) := by
      simp only [ψ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hψK]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ w ∈ Wᶜ, |1 / 2 * ψ1 w K + ψ2 w K|
        ≤ ∑ w ∈ Wᶜ, (1 / 2 * |ψ1 w K| + |ψ2 w K|) := sum_le_sum fun w _ => by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = 1 / 2 * ∑ w ∈ Wᶜ, |ψ1 w K| + ∑ w ∈ Wᶜ, |ψ2 w K| := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hS1 (by norm_num)) hS2
  have hk : (0 : ℝ) < k G part univ := by
    have hδr : 1 / (8 * (r : ℝ) ^ 2) * r ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    exact_mod_cast k_pos hD hδr hn0 univ
  -- the two forms of E3
  have hE3a : ∀ K ∈ G.cliqueFinset r, n * r ≤ 2 * #W →
      |ψ K| ≤ 135 * n ^ 2 * r ^ 2 / k G part univ := by
    intro K hK hbig
    refine (hE3 K hK).trans ?_
    have hKr : #K = r := (SimpleGraph.mem_cliqueFinset_iff.1 hK).2
    have haR : (#(K ∩ W) : ℝ) ≤ r := by
      rw [← hKr]
      exact_mod_cast card_le_card inter_subset_left
    set a : ℝ := (#(K ∩ W) : ℝ)
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    set A : ℝ := n ^ 2 * r ^ 2 / k G part univ with hA
    have hA0 : 0 ≤ A := by positivity
    set t : ℝ := n / #W with ht
    have ht0 : 0 ≤ t := by positivity
    have hu : t * a ≤ 2 := by
      have hbigR : (n : ℝ) * r ≤ 2 * #W := by exact_mod_cast hbig
      have : t * a ≤ t * r := mul_le_mul_of_nonneg_left haR ht0
      have e : t * r = n * r / #W := by rw [ht]; ring
      have : n * r / (#W : ℝ) ≤ 2 := by rw [div_le_iff₀ hWpos]; linarith
      linarith
    have e1 : 1 / 2 * (6 * n ^ 2 * r ^ 2 / k G part univ +
        12 * n ^ 3 * r ^ 2 * a / (#W * k G part univ)) = 3 * A + 6 * A * (t * a) := by
      rw [hA, ht]
      field_simp
      ring
    have e2 : 6 * n ^ 2 * r ^ 2 / (#W * k G part univ) * (n * a + 2 * #W) =
        6 * A * (t * a + 2) := by
      rw [hA, ht]
      field_simp
    have e3 : n * a * (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ)) * (n * (a - 1) + 2 * #W) =
        12 * A * (t * a) * (t * a - t + 2) := by
      rw [hA, ht]
      field_simp
    rw [e1, e2, e3]
    have e4 : 135 * n ^ 2 * r ^ 2 / k G part univ = 135 * A := by rw [hA]; ring
    rw [e4]
    have hta0 : 0 ≤ t * a := mul_nonneg ht0 ha0
    nlinarith [mul_nonneg hA0 hta0, mul_nonneg (mul_nonneg hA0 hta0) ht0,
      mul_nonneg (mul_nonneg hA0 hta0) hta0, mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ 2 - t * a),
      mul_nonneg (mul_nonneg hA0 hta0) (by linarith : (0 : ℝ) ≤ 2 - t * a)]
  have hE3b : ∀ K ∈ G.cliqueFinset r, #W ≤ n → |ψ K| ≤ moveAllBound G part n W K := by
    intro K hK hsmall
    refine (hE3 K hK).trans ?_
    set a : ℝ := (#(K ∩ W) : ℝ) with ha
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    set A : ℝ := n ^ 2 * r ^ 2 / k G part univ with hA
    have hA0 : 0 ≤ A := by positivity
    set t : ℝ := n / #W with ht
    have ht1 : 1 ≤ t := by
      rw [ht, le_div_iff₀ hWpos, one_mul]
      exact_mod_cast hsmall
    have e1 : 1 / 2 * (6 * n ^ 2 * r ^ 2 / k G part univ +
        12 * n ^ 3 * r ^ 2 * a / (#W * k G part univ)) = 3 * A + 6 * A * (t * a) := by
      rw [hA, ht]
      field_simp
      ring
    have e2 : 6 * n ^ 2 * r ^ 2 / (#W * k G part univ) * (n * a + 2 * #W) =
        6 * A * (t * a + 2) := by
      rw [hA, ht]
      field_simp
    have e3 : n * a * (12 * n ^ 2 * r ^ 2 / (#W ^ 2 * k G part univ)) * (n * (a - 1) + 2 * #W) =
        12 * A * (t * a) * (t * a - t + 2) := by
      rw [hA, ht]
      field_simp
    rw [e1, e2, e3]
    unfold moveAllBound
    split_ifs with h0 h1
    · have : a = 0 := by rw [ha, h0, Nat.cast_zero]
      rw [this]
      have e : 15 * n ^ 2 * r ^ 2 / k G part univ = 15 * A := by rw [hA]; ring
      rw [e]
      nlinarith
    · have : a = 1 := by rw [ha, h1, Nat.cast_one]
      rw [this]
      have e : 51 * n ^ 3 * r ^ 2 / (#W * k G part univ) = 51 * A * t := by
        rw [hA, ht]
        field_simp
      rw [e]
      nlinarith [mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ t - 1)]
    · have ha2 : 2 ≤ a := by
        have : 2 ≤ #(K ∩ W) := by omega
        rw [ha]
        exact_mod_cast this
      have e : 45 * n ^ 4 * r ^ 2 * (#(K ∩ W) : ℝ) ^ 2 / (#W ^ 2 * k G part univ) =
          45 * A * (t * a) ^ 2 := by
        rw [hA, ht, ← ha]
        field_simp
      rw [e]
      have hta : 2 ≤ t * a := by nlinarith [mul_le_mul ht1 ha2 (by norm_num) (by linarith)]
      nlinarith [mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ t * a - 2),
        mul_nonneg (mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ t * a - 2))
          (by linarith : (0 : ℝ) ≤ t * a),
        mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ t - 1),
        mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ t * a),
        mul_nonneg (mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ t * a)) (by linarith : (0 : ℝ) ≤ t)]
  refine ⟨ψ, ?_, hE1, hE2, hE3a, hE3b⟩
  rw [total_sum]
  refine sum_eq_zero fun w hw => ?_
  rw [total_add, total_smul, (hψ1 w (mem_compl.1 hw)).1, (hψ2 w (mem_compl.1 hw)).1]
  ring
end Montgomery
