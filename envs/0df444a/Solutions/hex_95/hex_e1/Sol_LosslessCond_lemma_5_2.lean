-- Prove2me | solution 1 for LosslessCond.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:48:16.50084+00:00
-- url     : https://prove2.me/submissions/a60f48b7-adae-47c7-8756-7e2e12757517

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_5b.hex_eb.Def_LosslessCond_domainFamily
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank
import Definitions.hex_e1.hex_85.Def_LosslessCond_B
import Theorems.hex_02.hex_6e.Thm_LosslessCond_lemma_5_1

set_option autoImplicit false

namespace LC32

open DetCCHard LosslessCond

variable {X Y : Type}

/-- Pad/convert a protocol of depth `≤ s` into a complete partial protocol of depth `s`. -/
theorem conv : ∀ (s : ℕ) (Q : Protocol X Y), Q.depth ≤ s →
    ∃ P : PartialProtocol X s, ∀ y : Y, ∃ β : P.BobBits, ∀ x, P.run β x = Q.eval x y := by
  intro s
  induction s with
  | zero =>
    intro Q hQ
    cases Q with
    | leaf b => exact ⟨PartialProtocol.leaf b, fun y => ⟨(), fun x => rfl⟩⟩
    | alice f p₀ p₁ => simp [Protocol.depth] at hQ
    | bob g p₀ p₁ => simp [Protocol.depth] at hQ
  | succ s ih =>
    intro Q hQ
    cases Q with
    | leaf b =>
      obtain ⟨P', hP'⟩ := ih (Protocol.leaf b) (by simp [Protocol.depth])
      refine ⟨PartialProtocol.alice (fun _ => false) P' P', fun y => ?_⟩
      obtain ⟨β', hβ'⟩ := hP' y
      refine ⟨(β', β'), fun x => ?_⟩
      show (if (false : Bool) = true then P'.run β' x else P'.run β' x) = _
      simp [hβ' x]
    | alice f p₀ p₁ =>
      have hd : max p₀.depth p₁.depth + 1 ≤ s + 1 := hQ
      obtain ⟨P0, h0⟩ := ih p₀ (by have := le_max_left p₀.depth p₁.depth; omega)
      obtain ⟨P1, h1⟩ := ih p₁ (by have := le_max_right p₀.depth p₁.depth; omega)
      refine ⟨PartialProtocol.alice f P0 P1, fun y => ?_⟩
      obtain ⟨β0, hβ0⟩ := h0 y
      obtain ⟨β1, hβ1⟩ := h1 y
      refine ⟨(β0, β1), fun x => ?_⟩
      show (if f x = true then P1.run β1 x else P0.run β0 x)
        = (if f x = true then p₁.eval x y else p₀.eval x y)
      rw [hβ0 x, hβ1 x]
    | bob g p₀ p₁ =>
      have hd : max p₀.depth p₁.depth + 1 ≤ s + 1 := hQ
      obtain ⟨P0, h0⟩ := ih p₀ (by have := le_max_left p₀.depth p₁.depth; omega)
      obtain ⟨P1, h1⟩ := ih p₁ (by have := le_max_right p₀.depth p₁.depth; omega)
      refine ⟨PartialProtocol.bob P0 P1, fun y => ?_⟩
      obtain ⟨β0, hβ0⟩ := h0 y
      obtain ⟨β1, hβ1⟩ := h1 y
      refine ⟨(g y, β0, β1), fun x => ?_⟩
      show (if g y = true then P1.run β1 x else P0.run β0 x)
        = (if g y = true then p₁.eval x y else p₀.eval x y)
      rw [hβ0 x, hβ1 x]

/-- Complete a partial protocol with Bob's bit functions. -/
theorem conv2 : ∀ (s : ℕ) (P : PartialProtocol X s) (β : Y → P.BobBits),
    ∃ Q : Protocol X Y, Q.depth ≤ s ∧ ∀ x y, Q.eval x y = P.run (β y) x := by
  intro s P
  induction P with
  | leaf b => intro β; exact ⟨Protocol.leaf b, le_refl _, fun x y => rfl⟩
  | @alice s f p₀ p₁ ih0 ih1 =>
    intro β
    obtain ⟨Q0, hd0, h0⟩ := ih0 (fun y => (β y).1)
    obtain ⟨Q1, hd1, h1⟩ := ih1 (fun y => (β y).2)
    refine ⟨Protocol.alice f Q0 Q1, ?_, fun x y => ?_⟩
    · show max Q0.depth Q1.depth + 1 ≤ s + 1
      have := max_le hd0 hd1; omega
    · show (if f x = true then Q1.eval x y else Q0.eval x y)
        = (if f x = true then p₁.run (β y).2 x else p₀.run (β y).1 x)
      rw [h0, h1]
  | @bob s p₀ p₁ ih0 ih1 =>
    intro β
    obtain ⟨Q0, hd0, h0⟩ := ih0 (fun y => (β y).2.1)
    obtain ⟨Q1, hd1, h1⟩ := ih1 (fun y => (β y).2.2)
    refine ⟨Protocol.bob (fun y => (β y).1) Q0 Q1, ?_, fun x y => ?_⟩
    · show max Q0.depth Q1.depth + 1 ≤ s + 1
      have := max_le hd0 hd1; omega
    · show (if (β y).1 = true then Q1.eval x y else Q0.eval x y)
        = (if (β y).1 = true then p₁.run (β y).2.2 x else p₀.run (β y).2.1 x)
      rw [h0, h1]

/-- A trivial protocol correct on every row of a list. -/
theorem triv (M : X → Y → Bool) : ∀ l : List X,
    ∃ Q : Protocol X Y, ∀ x ∈ l, ∀ y, Q.eval x y = M x y := by
  classical
  intro l
  induction l with
  | nil => exact ⟨Protocol.leaf false, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Protocol.alice (fun x => decide (x = a)) Q
      (Protocol.bob (M a) (Protocol.leaf false) (Protocol.leaf true)), fun x hx y => ?_⟩
    show (if decide (x = a) = true then
        (if M a y = true then true else false) else Q.eval x y) = M x y
    by_cases hxa : x = a
    · subst hxa; simp
    · have : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h hxa
        · exact h
      simp [hxa, hQ x this y]

theorem cost_mem [Fintype X] (M : X → Y → Bool) (U : Set X) (V : Set Y) :
    ∃ P : Protocol X Y, P.depth ≤ commCost M U V ∧ ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y := by
  have hne : {n : ℕ | ∃ P : Protocol X Y, P.depth ≤ n ∧
      ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y}.Nonempty := by
    obtain ⟨Q, hQ⟩ := triv (Y := Y) M (Finset.univ : Finset X).toList
    exact ⟨Q.depth, Q, le_refl _, fun x _ y _ => hQ x (by simp) y⟩
  exact Nat.sInf_mem hne

theorem back (M : X → Y → Bool) (s : ℕ) (U : Set X) (V : Set Y) (hV : V.Nonempty)
    (P : PartialProtocol X s) (hP : V ⊆ domain M P U) : commCost M U V ≤ s := by
  classical
  obtain ⟨y0, hy0⟩ := hV
  have hch : ∀ y : Y, ∃ β : P.BobBits, y ∈ V → ∀ x ∈ U, P.run β x = M x y := by
    intro y
    by_cases hy : y ∈ V
    · obtain ⟨β, hβ⟩ := hP hy
      exact ⟨β, fun _ => hβ⟩
    · obtain ⟨β, -⟩ := hP hy0
      exact ⟨β, fun h => absurd h hy⟩
  choose β hβ using hch
  obtain ⟨Q, hd, hQ⟩ := conv2 s P β
  exact Nat.sInf_le ⟨Q, hd, fun x hx y hy => by rw [hQ]; exact hβ y hy x hx⟩

end LC32

namespace LC52

open DetCCHard LosslessCond

/-- A Boolean matrix of real rank `≤ r` has at most `2^r` distinct columns. -/
theorem cols_le {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ)
    (hrank : realRank M ≤ r) [DecidableEq (X → Bool)] :
    (Finset.univ.image (fun (y : Y) (x : X) => M x y)).card ≤ 2 ^ r := by
  classical
  set A : Matrix X Y ℝ := Matrix.of fun x y => if M x y then (1 : ℝ) else 0 with hA
  have hr : A.rank ≤ r := hrank
  rw [Matrix.rank_eq_finrank_span_row] at hr
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent (K := ℝ) (t := Set.range A.row)
  haveI : Finite ↥b := hli.finite
  haveI : Fintype ↥b := Fintype.ofFinite _
  have hcard : Nat.card ↥b ≤ r := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, ← Nat.card_eq_fintype_card] at h
    exact le_of_eq_of_le h.symm hr
  set Φ : Y → (↥b → Bool) := fun y v => decide (v.1 y = 1) with hΦ
  have hfac : ∀ y y', Φ y = Φ y' → (fun x => M x y) = (fun x => M x y') := by
    intro y y' h
    have hv : ∀ v ∈ b, v y = v y' := by
      intro v hv
      obtain ⟨x, rfl⟩ := hbt hv
      have := congrFun h ⟨A.row x, hv⟩
      simp only [hΦ, Matrix.row, hA, Matrix.of_apply] at this ⊢
      by_cases h1 : M x y <;> by_cases h2 : M x y' <;> simp [h1, h2] at this ⊢
    let ev : (Y → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj y' : (Y → ℝ) →ₗ[ℝ] ℝ)
    have hker : Submodule.span ℝ b ≤ LinearMap.ker ev := by
      rw [Submodule.span_le]
      intro v hvb
      show ev v = 0
      show v y - v y' = 0
      rw [hv v hvb, sub_self]
    funext x
    have hx : A.row x ∈ LinearMap.ker ev := hker (by rw [hspan]; exact Submodule.subset_span ⟨x, rfl⟩)
    have hx' : A.row x y - A.row x y' = 0 := hx
    simp only [Matrix.row, hA, Matrix.of_apply] at hx'
    by_cases h1 : M x y <;> by_cases h2 : M x y' <;> simp [h1, h2] at hx' ⊢
  have hsub : (Finset.univ.image (fun (y : Y) (x : X) => M x y)).card
      ≤ (Finset.univ.image Φ).card := by
    apply Finset.card_le_card_of_surjOn
      (fun φ => if h : ∃ y, Φ y = φ then (fun x => M x h.choose) else fun _ => false)
    intro c hc
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨Φ y, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y)), ?_⟩
    have hex : ∃ y', Φ y' = Φ y := ⟨y, rfl⟩
    simp only [dif_pos hex]
    exact hfac _ _ hex.choose_spec
  refine le_trans hsub (le_trans (Finset.card_le_univ _) ?_)
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by norm_num) hcard

/-- Membership in a protocol domain depends only on the column. -/
theorem dom_col {X Y : Type} (M : X → Y → Bool) {s : ℕ} (P : PartialProtocol X s) (U : Set X)
    (y y' : Y) (h : (fun x => M x y) = (fun x => M x y')) (hy : y ∈ domain M P U) :
    y' ∈ domain M P U := by
  obtain ⟨β, hβ⟩ := hy
  exact ⟨β, fun x hx => by rw [hβ x hx]; exact congrFun h x⟩

open Classical in
/-- One round: a domain covering more than half of a nonempty column set `W`. -/
theorem step {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) (s : ℕ)
    (hloc : ∀ C : Finset Y, C.Nonempty → C.card ≤ a r s →
      commCost M Set.univ (C : Set Y) ≤ s)
    (W : Finset Y) (hW : W.Nonempty) :
    ∃ P : PartialProtocol X s,
      2 * (W.filter (fun y => y ∉ domain M P Set.univ)).card < W.card := by
  classical
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.2 hW
  set μ : Y → ℝ := fun y => if y ∈ W then (1 : ℝ) / W.card else 0 with hμ
  have hμ0 : ∀ y, 0 ≤ μ y := by
    intro y; simp only [hμ]; split_ifs
    · positivity
    · exact le_refl _
  have hμ1 : ∑ y, μ y = 1 := by
    simp only [hμ]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  obtain ⟨S, hSne, hSc, hS⟩ := lemma_5_1 M r hr hrank s μ hμ0 hμ1
  have hcost := hloc S hSne hSc
  obtain ⟨Q, hd, hQ⟩ := LC32.cost_mem M Set.univ (S : Set Y)
  obtain ⟨P, hP⟩ := LC32.conv s Q (le_trans hd hcost)
  refine ⟨P, ?_⟩
  have hsub : (S : Set Y) ⊆ domain M P Set.univ := by
    intro y hy
    obtain ⟨β, hβ⟩ := hP y
    exact ⟨β, fun x hx => by rw [hβ x]; exact hQ x hx y hy⟩
  have hG : domain M P Set.univ ∈ domainFamily M s := ⟨Set.univ, P, rfl⟩
  have hlt : ¬ (1 / 2 ≤ ∑ y, ((domain M P Set.univ)ᶜ).indicator μ y) := by
    intro h
    obtain ⟨y, hy, hyG⟩ := hS _ hG h
    exact hyG (hsub hy)
  have hsum : ∑ y, ((domain M P Set.univ)ᶜ).indicator μ y
      = ((W.filter (fun y => y ∉ domain M P Set.univ)).card : ℝ) / W.card := by
    have : ∀ y, ((domain M P Set.univ)ᶜ).indicator μ y
        = if y ∈ W.filter (fun y => y ∉ domain M P Set.univ) then (1 : ℝ) / W.card else 0 := by
      intro y
      by_cases h1 : y ∈ domain M P Set.univ <;> by_cases h2 : y ∈ W <;>
        simp [Set.indicator_apply, hμ, h1, h2]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum, not_le, div_lt_iff₀ hWpos] at hlt
  have : (2 : ℝ) * ((W.filter (fun y => y ∉ domain M P Set.univ)).card : ℝ) < W.card := by
    linarith
  exact_mod_cast this

open Classical in
/-- Iterating `step`: at most `t` domains cover a column set of size `≤ 2^t`. -/
theorem iter {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) (s : ℕ)
    (hloc : ∀ C : Finset Y, C.Nonempty → C.card ≤ a r s →
      commCost M Set.univ (C : Set Y) ≤ s) :
    ∀ t : ℕ, 1 ≤ t → ∀ W : Finset Y, W.card ≤ 2 ^ t →
      ∃ L : List (PartialProtocol X s), L.length ≤ t ∧
        ∀ y ∈ W, ∃ P ∈ L, y ∈ domain M P Set.univ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro W hc
    by_cases hW : W.Nonempty
    · obtain ⟨P, hP⟩ := step M r hr hrank s hloc W hW
      have h0 : (W.filter (fun y => y ∉ domain M P Set.univ)).card = 0 := by
        simp at hc; omega
      refine ⟨[P], by simp, fun y hy => ⟨P, by simp, ?_⟩⟩
      by_contra hn
      have : y ∈ W.filter (fun y => y ∉ domain M P Set.univ) := Finset.mem_filter.2 ⟨hy, hn⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this
      simp at this
    · rw [Finset.not_nonempty_iff_eq_empty] at hW
      exact ⟨[], by simp, fun y hy => by rw [hW] at hy; simp at hy⟩
  | succ t ht ih =>
    intro W hc
    by_cases hW : W.Nonempty
    · obtain ⟨P, hP⟩ := step M r hr hrank s hloc W hW
      have hc' : (W.filter (fun y => y ∉ domain M P Set.univ)).card ≤ 2 ^ t := by
        rw [pow_succ] at hc; omega
      obtain ⟨L, hL, hcov⟩ := ih _ hc'
      refine ⟨P :: L, by simp; omega, fun y hy => ?_⟩
      by_cases hn : y ∈ domain M P Set.univ
      · exact ⟨P, by simp, hn⟩
      · obtain ⟨P', hP', hy'⟩ := hcov y (Finset.mem_filter.2 ⟨hy, hn⟩)
        exact ⟨P', List.mem_cons_of_mem _ hP', hy'⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hW
      exact ⟨[], by simp, fun y hy => by rw [hW] at hy; simp at hy⟩

/-- Bob selects one of at most `2^k` protocols with `k` bits. -/
theorem select {X Y : Type} (M : X → Y → Bool) (s : ℕ) :
    ∀ (k : ℕ) (Qs : List (Protocol X Y)), Qs.length ≤ 2 ^ k → (∀ Q ∈ Qs, Q.depth ≤ s) →
      ∃ Q : Protocol X Y, Q.depth ≤ s + k ∧
        ∀ y, (∃ Q' ∈ Qs, ∀ x, Q'.eval x y = M x y) → ∀ x, Q.eval x y = M x y := by
  classical
  intro k
  induction k with
  | zero =>
    intro Qs hl hd
    match Qs, hl, hd with
    | [], _, _ => exact ⟨Protocol.leaf false, by simp [Protocol.depth], fun y ⟨Q', h, _⟩ => by simp at h⟩
    | [Q0], _, hd =>
      refine ⟨Q0, by simpa using hd Q0 (by simp), fun y ⟨Q', h, hc⟩ => ?_⟩
      simp at h; subst h; exact hc
    | _ :: _ :: _, hl, _ => simp at hl
  | succ k ih =>
    intro Qs hl hd
    obtain ⟨Q1, hd1, h1⟩ := ih (Qs.take (2 ^ k)) (by simp)
      (fun Q hQ => hd Q (List.mem_of_mem_take hQ))
    obtain ⟨Q2, hd2, h2⟩ := ih (Qs.drop (2 ^ k)) (by rw [List.length_drop, pow_succ] at *; omega)
      (fun Q hQ => hd Q (List.mem_of_mem_drop hQ))
    refine ⟨Protocol.bob
      (fun y => decide (¬ ∃ Q' ∈ Qs.take (2 ^ k), ∀ x, Q'.eval x y = M x y)) Q1 Q2, ?_, ?_⟩
    · show max Q1.depth Q2.depth + 1 ≤ s + (k + 1)
      have := max_le hd1 hd2; omega
    · intro y hy x
      show (if decide (¬ ∃ Q' ∈ Qs.take (2 ^ k), ∀ x, Q'.eval x y = M x y) = true
        then Q2.eval x y else Q1.eval x y) = M x y
      by_cases hc : ∃ Q' ∈ Qs.take (2 ^ k), ∀ x, Q'.eval x y = M x y
      · simp only [hc, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
        exact h1 y hc x
      · simp only [hc, not_false_eq_true, decide_true, if_true]
        obtain ⟨Q', hQ', hcor⟩ := hy
        rw [← List.take_append_drop (2 ^ k) Qs, List.mem_append] at hQ'
        rcases hQ' with h | h
        · exact absurd ⟨Q', h, hcor⟩ hc
        · exact h2 y ⟨Q', h, hcor⟩ x

end LC52

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : DetCCHard.realRank M ≤ r) (s : ℕ)
    (hloc : ∀ C : Finset Y, C.Nonempty → C.card ≤ a r s →
      DetCCHard.commCost M Set.univ (C : Set Y) ≤ s) :
    DetCCHard.Dcost M ≤ s + Nat.clog 2 r := by
  classical
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    exact le_trans (Nat.sInf_le ⟨DetCCHard.Protocol.leaf false, le_refl _,
      fun x => isEmptyElim x⟩) (Nat.zero_le _)
  by_cases hY : Nonempty Y
  swap
  · rw [not_nonempty_iff] at hY
    exact le_trans (Nat.sInf_le ⟨DetCCHard.Protocol.leaf false, le_refl _,
      fun x _ y => isEmptyElim y⟩) (Nat.zero_le _)
  set col : Y → X → Bool := fun y x => M x y with hcol
  set rep : Y → Y := fun y => Function.invFun col (col y) with hrep
  have hrepc : ∀ y, col (rep y) = col y := fun y => Function.invFun_eq ⟨y, rfl⟩
  have hR : (Finset.univ.image rep).card ≤ 2 ^ r := by
    have : Finset.univ.image rep = (Finset.univ.image col).image (Function.invFun col) := by
      rw [Finset.image_image]; rfl
    rw [this]
    exact le_trans Finset.card_image_le (LC52.cols_le M r hrank)
  obtain ⟨L, hL, hcov⟩ := LC52.iter M r hr hrank s hloc r hr _ hR
  -- complete each partial protocol on its own domain
  have hQ : ∀ P : PartialProtocol X s, ∃ Q : DetCCHard.Protocol X Y, Q.depth ≤ s ∧
      ∀ y ∈ domain M P Set.univ, ∀ x, Q.eval x y = M x y := by
    intro P
    by_cases hne : (domain M P Set.univ).Nonempty
    · have hc := LC32.back M s Set.univ _ hne P (le_refl _)
      obtain ⟨Q, hd, hQ⟩ := LC32.cost_mem M Set.univ (domain M P Set.univ)
      exact ⟨Q, le_trans hd hc, fun y hy x => hQ x (Set.mem_univ x) y hy⟩
    · exact ⟨DetCCHard.Protocol.leaf false, Nat.zero_le _, fun y hy => absurd ⟨y, hy⟩ hne⟩
  choose F hFd hFc using hQ
  obtain ⟨Q, hd, hQc⟩ := LC52.select M s (Nat.clog 2 r) (L.map F)
    (by rw [List.length_map]; exact le_trans hL (Nat.le_pow_clog (by norm_num) r))
    (fun Q hQ => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hQ
      exact hFd P)
  refine Nat.sInf_le ⟨Q, hd, fun x _ y _ => hQc y ?_ x⟩
  obtain ⟨P, hP, hy⟩ := hcov (rep y) (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hy' : y ∈ domain M P Set.univ := LC52.dom_col M P Set.univ (rep y) y (hrepc y) hy
  exact ⟨F P, List.mem_map.2 ⟨P, hP, rfl⟩, hFc P y hy'⟩
