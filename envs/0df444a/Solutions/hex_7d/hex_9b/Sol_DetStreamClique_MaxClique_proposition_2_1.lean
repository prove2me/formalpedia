-- Prove2me | solution 1 for DetStreamClique.MaxClique.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:34:00.9908+00:00
-- url     : https://prove2.me/submissions/7057f2b2-3093-4bf1-bebd-dfedef92d274

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.P21Aux

open DetStreamClique.MaxClique

abbrev E2 (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

def graphOf {n : ℕ} (c : E2 n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∀ e : E2 n, e.1 = {i, j} → c e = true
  symm := ⟨by
    intro i j ⟨h, hc⟩
    refine ⟨h.symm, fun e he => hc e ?_⟩
    rw [he, Finset.pair_comm]⟩
  loopless := ⟨by intro i ⟨h, _⟩; exact h rfl⟩

def bad {n : ℕ} (S : Finset (Fin n)) (b : Bool) : Finset (E2 n → Bool) :=
  Finset.univ.filter (fun c => ∀ e : E2 n, e.1 ⊆ S → c e = b)

lemma bad_eq {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    bad S b = Fintype.piFinset (fun e : E2 n => if e.1 ⊆ S then ({b} : Finset Bool) else Finset.univ) := by
  ext c
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h e
    split_ifs with he
    · simp [h e he]
    · simp
  · intro h e he
    have := h e
    rw [if_pos he] at this
    simpa using this

lemma card_P {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun e : E2 n => e.1 ⊆ S)).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_powersetCard.2 ⟨he, e.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro s hs
    have hs' := Finset.mem_powersetCard.1 hs
    exact ⟨⟨s, hs'.2⟩, by simp [hs'.1], rfl⟩

lemma card_bad_mul {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    (bad S b).card * 2 ^ (S.card.choose 2) = 2 ^ (Fintype.card (E2 n)) := by
  rw [bad_eq, Fintype.card_piFinset, ← card_P]
  have h1 : ∀ e : E2 n, ((if e.1 ⊆ S then ({b} : Finset Bool) else Finset.univ).card)
      = if e.1 ⊆ S then 1 else 2 := by
    intro e; split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
  rw [← pow_add, add_comm, Finset.card_filter_add_card_filter_not]
  rfl

lemma gnpWeight_half (n : ℕ) (G : Graph n) :
    BollobasChromatic.Main.gnpWeight n (1/2) G = (1/2 : ℝ) ^ (n.choose 2) := by
  unfold BollobasChromatic.Main.gnpWeight
  have h : G.edgeFinset.card ≤ n.choose 2 := by
    have := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    simpa using this
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_cancel' h]

lemma graphProbability_eq (n : ℕ) (P : Graph n → Prop) :
    graphProbability n P =
      ((Finset.univ.filter P).card : ℝ) * (1/2 : ℝ) ^ (n.choose 2) := by
  unfold graphProbability BollobasChromatic.Main.gnpProb
  simp_rw [gnpWeight_half]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

lemma card_univ_le (n : ℕ) :
    ((Finset.univ : Finset (Graph n)).card) ≤ 2 ^ (n.choose 2) := by
  have hinj : Set.InjOn (fun G : Graph n => G.edgeFinset) (Finset.univ : Finset (Graph n)) := by
    intro G _ H _ h
    exact SimpleGraph.edgeFinset_inj.1 h
  have hmaps : Set.MapsTo (fun G : Graph n => G.edgeFinset) (Finset.univ : Finset (Graph n))
      ((⊤ : Graph n).edgeFinset.powerset : Finset (Finset (Edge n))) := by
    intro G _
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact SimpleGraph.edgeFinset_mono le_top
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_powerset] at this
  have htop : (⊤ : Graph n).edgeFinset.card = n.choose 2 := by
    have := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    simpa using this
  rwa [htop] at this


lemma graphOf_adj {n : ℕ} (c : E2 n → Bool) (e : E2 n) {i j : Fin n} (he : e.1 = {i, j})
    (hij : i ≠ j) : (graphOf c).Adj i j ↔ c e = true := by
  constructor
  · intro h; exact h.2 e he
  · intro h
    refine ⟨hij, fun e' he' => ?_⟩
    have : e' = e := Subtype.ext (he'.trans he.symm)
    rw [this]; exact h

lemma graphOf_injective (n : ℕ) : Function.Injective (graphOf (n := n)) := by
  intro c c' h
  funext e
  obtain ⟨i, j, hij, hije⟩ := Finset.card_eq_two.1 e.2
  have h1 := graphOf_adj c e hije hij
  have h2 := graphOf_adj c' e hije hij
  rw [h] at h1
  cases hc : c e <;> cases hc' : c' e <;> simp_all

lemma card_E2 (n : ℕ) : Fintype.card (E2 n) = n.choose 2 := by
  rw [Fintype.card_finset_len]; simp

lemma graphOf_surjective (n : ℕ) : Function.Surjective (graphOf (n := n)) := by
  have hinj := graphOf_injective n
  have himage : (Finset.univ : Finset (E2 n → Bool)).image graphOf = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hinj]
    have h2 : (Finset.univ : Finset (E2 n → Bool)).card = 2 ^ (n.choose 2) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, card_E2]
    rw [h2]; exact card_univ_le n
  intro G
  have : G ∈ (Finset.univ : Finset (E2 n → Bool)).image graphOf := by rw [himage]; simp
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 this
  exact ⟨c, hc⟩

lemma card_univ_eq (n : ℕ) :
    ((Finset.univ : Finset (Graph n)).card) = 2 ^ (n.choose 2) := by
  apply le_antisymm (card_univ_le n)
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (E2 n → Bool)))
    (t := (Finset.univ : Finset (Graph n))) graphOf (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun a _ b _ h => graphOf_injective n h)
  have h2 : (Finset.univ : Finset (E2 n → Bool)).card = 2 ^ (n.choose 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, card_E2]
  omega

/-- number of graphs containing a clique with at least t vertices -/
lemma card_bad_graphs (n t : ℕ) :
    (Finset.univ.filter (fun G : Graph n =>
        ∃ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) ∧ t ≤ U.card)).card
      * 2 ^ (t.choose 2) ≤ n.choose t * 2 ^ (n.choose 2) := by
  set Bad : Finset (E2 n → Bool) :=
    ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S => bad S true) with hBad
  have hsub : (Finset.univ.filter (fun G : Graph n =>
        ∃ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) ∧ t ≤ U.card)) ⊆ Bad.image graphOf := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨U, hU, htU⟩ := hG
    obtain ⟨c, rfl⟩ := graphOf_surjective n G
    obtain ⟨S, hSU, hS⟩ := Finset.exists_subset_card_eq htU
    refine Finset.mem_image.2 ⟨c, Finset.mem_biUnion.2 ⟨S, ?_, ?_⟩, rfl⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      obtain ⟨i, j, hij, hije⟩ := Finset.card_eq_two.1 e.2
      have hi : i ∈ U := hSU (he (by rw [hije]; simp))
      have hj : j ∈ U := hSU (he (by rw [hije]; simp))
      exact (graphOf_adj c e hije hij).1 (hU hi hj hij)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Bad) (f := graphOf)
  have h3 : Bad.card * 2 ^ (t.choose 2) ≤ n.choose t * 2 ^ (n.choose 2) := by
    calc Bad.card * 2 ^ (t.choose 2)
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (bad S true).card)
            * 2 ^ (t.choose 2) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, 2 ^ (n.choose 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hc := (Finset.mem_powersetCard.1 hS).2
          rw [← hc, card_bad_mul, card_E2]
      _ = n.choose t * 2 ^ (n.choose 2) := by
          simp [Finset.card_powersetCard]
  calc _ ≤ Bad.card * 2 ^ (t.choose 2) := Nat.mul_le_mul_right _ (h1.trans h2)
    _ ≤ _ := h3

lemma arith (n t : ℕ) (hn : 2 ≤ n) (h : n ^ 3 < 2 ^ t) : n * n.choose t ≤ 2 ^ (t.choose 2) := by
  by_cases htn : n < t
  · rw [Nat.choose_eq_zero_of_lt htn]; simp
  push Not at htn
  have ht5 : 5 ≤ t := by
    by_contra h5
    push Not at h5
    have h16 : 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_cases hn3 : 3 ≤ n
    · have : 3 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn3 3
      omega
    · have hn2 : n = 2 := by omega
      subst hn2
      have : 2 ^ 3 < 2 ^ t := by simpa using h
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      omega
  have h2 : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  have hq : t + t * t ≤ 3 * t.choose 2 := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 5 := ⟨t - 5, by omega⟩
    have : s + 5 - 1 = s + 4 := by omega
    rw [this] at h2
    nlinarith
  have hC : n.choose t ≤ n ^ t := Nat.choose_le_pow n t
  have hcube : (n * n.choose t) ^ 3 < (2 ^ (t.choose 2)) ^ 3 := by
    calc (n * n.choose t) ^ 3 = n ^ 3 * (n.choose t) ^ 3 := by ring
      _ ≤ n ^ 3 * (n ^ t) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC 3)
      _ = n ^ 3 * (n ^ 3) ^ t := by ring
      _ < 2 ^ t * (2 ^ t) ^ t := by
          have h1 := Nat.pow_le_pow_left h.le t
          have h0 : 0 < (n ^ 3) ^ t := by positivity
          calc n ^ 3 * (n ^ 3) ^ t < 2 ^ t * (n ^ 3) ^ t := Nat.mul_lt_mul_of_pos_right h h0
            _ ≤ 2 ^ t * (2 ^ t) ^ t := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (t + t * t) := by ring
      _ ≤ 2 ^ (3 * t.choose 2) := Nat.pow_le_pow_right (by norm_num) hq
      _ = (2 ^ (t.choose 2)) ^ 3 := by ring
  exact (lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube).le

end DetStreamClique.MaxClique.P21Aux

open DetStreamClique.MaxClique DetStreamClique.MaxClique.P21Aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    1 - 1 / (n : ℝ) ≤ graphProbability n
      (fun G => (G.cliqueNum : ℝ) ≤ 3 * Real.logb 2 (n : ℝ)) := by
  rw [graphProbability_eq]
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have : n = 1 := by omega
    subst this
    norm_num
  set x : ℝ := 3 * Real.logb 2 (n : ℝ) with hx
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hx0 : 0 ≤ x := by
    have : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set t := ⌊x⌋₊ + 1 with ht
  have hxt : x < (t : ℝ) := by
    rw [ht]; push_cast; exact Nat.lt_floor_add_one x
  have hpow : n ^ 3 < 2 ^ t := by
    have h1 : Real.logb 2 ((n : ℝ) ^ 3) < (t : ℝ) := by
      rw [Real.logb_pow]; push_cast; linarith
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hcount := card_bad_graphs n t
  set badF := Finset.univ.filter (fun G : Graph n =>
        ∃ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) ∧ t ≤ U.card) with hbadF
  have harith := arith n t hn2 hpow
  -- good graphs contain the complement of badF
  have hgood : (Finset.univ : Finset (Graph n)) \ badF ⊆
      Finset.univ.filter (fun G : Graph n => (G.cliqueNum : ℝ) ≤ x) := by
    intro G hG
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hbadF, Finset.mem_filter] at hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hlt : G.cliqueNum < t := by
      by_contra hge
      push Not at hge
      exact hG ⟨s, hs.isClique, by rw [hs.card_eq]; exact hge⟩
    have : G.cliqueNum ≤ ⌊x⌋₊ := by omega
    calc (G.cliqueNum : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ x := Nat.floor_le hx0
  have hcard1 := Finset.card_le_card hgood
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_eq] at hcard1
  -- real arithmetic
  have hbadle : badF.card ≤ 2 ^ (n.choose 2) := by
    have := Finset.card_le_univ badF
    rw [Fintype.card, card_univ_eq] at this; exact this
  set N := n.choose 2
  set K := t.choose 2
  have hw : (2 : ℝ) ^ N * (1/2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hnpos : (0 : ℝ) < n := by linarith
  have key : (badF.card : ℝ) * n ≤ 2 ^ N := by
    have h1 : (badF.card : ℝ) * 2 ^ K ≤ (n.choose t : ℝ) * 2 ^ N := by exact_mod_cast hcount
    have h2 : (n : ℝ) * (n.choose t : ℝ) ≤ 2 ^ K := by exact_mod_cast harith
    have h3 : (badF.card : ℝ) * n * (n.choose t) ≤ (n.choose t : ℝ) * 2 ^ N := by
      calc (badF.card : ℝ) * n * (n.choose t) = (badF.card : ℝ) * ((n : ℝ) * (n.choose t)) := by ring
        _ ≤ (badF.card : ℝ) * 2 ^ K := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := h1
    rcases Nat.eq_zero_or_pos (n.choose t) with h0 | hpos
    · -- no t-subsets: badF empty
      have hb0 : badF.card * 2 ^ K = 0 := by rw [h0, zero_mul] at hcount; omega
      have : badF.card = 0 := by
        rcases Nat.mul_eq_zero.1 hb0 with h | h
        · exact h
        · exact absurd h (by positivity)
      rw [this]; simp
    · have hp : (0 : ℝ) < n.choose t := by exact_mod_cast hpos
      nlinarith
  have hgoodR : ((2 : ℝ) ^ N - badF.card) ≤
      ((Finset.univ.filter (fun G : Graph n => (G.cliqueNum : ℝ) ≤ x)).card : ℝ) := by
    have : 2 ^ N - badF.card ≤ (Finset.univ.filter (fun G : Graph n => (G.cliqueNum : ℝ) ≤ x)).card :=
      hcard1
    have hc : ((2 ^ N - badF.card : ℕ) : ℝ) = (2 : ℝ) ^ N - badF.card := by
      rw [Nat.cast_sub hbadle]; push_cast; ring
    rw [← hc]; exact_mod_cast this
  have hwpos : (0 : ℝ) < (1/2 : ℝ) ^ N := by positivity
  have hb : (badF.card : ℝ) * (1/2 : ℝ) ^ N ≤ 1 / n := by
    rw [le_div_iff₀ hnpos]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hgoodR hwpos.le]
