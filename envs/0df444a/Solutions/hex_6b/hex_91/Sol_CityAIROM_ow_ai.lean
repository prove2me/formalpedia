-- Prove2me | solution 1 for CityAIROM.ow_ai
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:24.151897+00:00
-- url     : https://prove2.me/submissions/8a1f9abf-a396-4d0d-aee1-56e6d1fbb813

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

-- ===== Basics =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

namespace OComp
variable {Q R α β : Type}

@[simp] lemma eval_ret' (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).eval O = a := rfl
@[simp] lemma eval_query' (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).eval O = (k (O q)).eval O := rfl
@[simp] lemma queries_ret' (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).queries O = [] := rfl
@[simp] lemma queries_query' (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).queries O = q :: (k (O q)).queries O := rfl

lemma eval_bind' (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query q k ih => exact ih (O q)

lemma queries_bind' (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).queries O = c.queries O ++ (f (c.eval O)).queries O := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    show q :: ((k (O q)).bind f).queries O = q :: ((k (O q)).queries O ++ _)
    rw [ih]
    rfl

end OComp

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

/-- The set of oracles consistent with `f`. -/
noncomputable def cons (f : X → Option Y) : Finset (X → Y) := by
  classical
  exact Finset.univ.filter (Consistent f)

lemma mem_cons {f : X → Option Y} {H : X → Y} : H ∈ cons f ↔ Consistent f H := by
  classical
  unfold cons
  simp

lemma cons_eq_pi (f : X → Option Y) :
    cons f = Fintype.piFinset fun x => match f x with
      | none => (Finset.univ : Finset Y)
      | some y => {y} := by
  ext H
  rw [mem_cons, Fintype.mem_piFinset]
  constructor
  · intro h x
    cases hx : f x with
    | none => simp
    | some y => simp [h x y hx]
  · intro h x y hx
    have := h x
    rw [hx] at this
    simpa using this

lemma card_cons (f : X → Option Y) :
    (cons f).card = Fintype.card Y ^ (Finset.univ.filter fun x => f x = none).card := by
  rw [cons_eq_pi, Fintype.card_piFinset]
  have : ∀ x, ((match f x with
      | none => (Finset.univ : Finset Y)
      | some y => {y}) : Finset Y).card = if f x = none then Fintype.card Y else 1 := by
    intro x
    cases f x <;> simp
  simp only [this]
  rw [Finset.prod_ite]
  simp

lemma consistent_update_iff {f : X → Option Y} {x : X} (hx : f x = none) (y : Y) (H : X → Y) :
    Consistent (Function.update f x (some y)) H ↔ Consistent f H ∧ H x = y := by
  constructor
  · intro h
    refine ⟨fun z w hz => ?_, h x y (by simp)⟩
    have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
    exact h z w (by rw [Function.update_of_ne hzx]; exact hz)
  · rintro ⟨h, hxy⟩ z w hz
    by_cases hzx : z = x
    · subst hzx
      simp at hz
      rw [hxy, hz]
    · rw [Function.update_of_ne hzx] at hz
      exact h z w hz

lemma card_cons_update {f : X → Option Y} {x : X} (hx : f x = none) (y : Y) :
    (cons (Function.update f x (some y))).card * Fintype.card Y = (cons f).card := by
  rw [card_cons, card_cons]
  have h1 : (Finset.univ.filter fun z => Function.update f x (some y) z = none) =
      (Finset.univ.filter fun z => f z = none).erase x := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Function.update_of_ne hzx]
  rw [h1, Finset.card_erase_of_mem (by simp [hx]), ← pow_succ]
  congr 1
  have : 0 < (Finset.univ.filter fun z => f z = none).card :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  omega

/-- Fiber decomposition of a consistent set along an unfixed point. -/
lemma card_cons_filter_split {f : X → Option Y} {x : X} (hx : f x = none) (E : (X → Y) → Prop)
    [DecidablePred E] :
    ((cons f).filter E).card =
      ∑ y : Y, ((cons (Function.update f x (some y))).filter E).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun H => H x) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ext H
  simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx]
  tauto

/-- `fixOf I v` fixes exactly the points of `I`, to the values of `v`. -/
def fixOf (I : Finset X) (v : X → Y) : X → Option Y := fun x => if x ∈ I then some (v x) else none

lemma fixedCard_fixOf (I : Finset X) (v : X → Y) : fixedCard (fixOf I v) = I.card := by
  unfold fixedCard fixOf
  congr 1
  ext x
  by_cases h : x ∈ I <;> simp [h]

lemma mem_cons_fixOf {I : Finset X} {v : X → Y} {H : X → Y} :
    H ∈ cons (fixOf I v) ↔ ∀ x ∈ I, H x = v x := by
  rw [mem_cons]
  constructor
  · intro h x hx
    exact h x (v x) (by simp [fixOf, hx])
  · intro h x y hxy
    unfold fixOf at hxy
    by_cases hx : x ∈ I
    · simp [hx] at hxy; rw [h x hx, hxy]
    · simp [hx] at hxy

lemma card_cons_fixOf (I : Finset X) (v : X → Y) :
    (cons (fixOf I v)).card * Fintype.card Y ^ I.card = Fintype.card Y ^ Fintype.card X := by
  rw [card_cons]
  have : (Finset.univ.filter fun x => fixOf I v x = none) = Iᶜ := by
    ext x; by_cases h : x ∈ I <;> simp [fixOf, h]
  rw [this, Finset.card_compl, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ I)]

end CityAIROM.PSol

-- ===== DenseBF =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

theorem dense_aux (c : OComp X Y Bool) : ∀ (t : ℕ) (f : X → Option Y) (B : Finset (X → Y))
    (K : ℝ), (∀ H ∈ B, Consistent f H) →
    (∀ H, Consistent f H → (c.queries H).length ≤ t) →
    (∀ J : Finset X, (∀ x ∈ J, f x = none) → J.card ≤ t → ∀ w : X → Y,
      ((B.filter fun H => ∀ x ∈ J, H x = w x).card : ℝ) * (Fintype.card Y : ℝ) ^ J.card ≤ K) →
    ((B.filter fun H => c.eval H = true).card : ℝ) * ((cons f).card : ℝ) ≤
      K * (((cons f).filter fun H => c.eval H = true).card : ℝ) := by
  induction c with
  | ret b =>
    intro t f B K hB hq hK
    by_cases hC : (cons f).Nonempty
    · obtain ⟨H0, -⟩ := hC
      have h0 := hK ∅ (by simp) (by simp) H0
      simp at h0
      cases b
      · simp
      · simp only [OComp.eval_ret', Finset.filter_true]
        exact mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      simp [hC]
  | query x k ih =>
    intro t f B K hB hq hK
    by_cases hC : (cons f).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      simp [hC]
    obtain ⟨H0, hH0⟩ := hC
    have hH0' := mem_cons.mp hH0
    have ht := hq H0 hH0'
    simp only [OComp.queries_query', List.length_cons] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    cases hfx : f x with
    | some y =>
      have hB' : ∀ H ∈ B, H x = y := fun H hH => hB H hH x y hfx
      have e1 : (B.filter fun H => (OComp.query x k).eval H = true) =
          B.filter fun H => (k y).eval H = true := by
        refine Finset.filter_congr fun H hH => ?_
        simp [hB' H hH]
      have e2 : ((cons f).filter fun H => (OComp.query x k).eval H = true) =
          (cons f).filter fun H => (k y).eval H = true := by
        refine Finset.filter_congr fun H hH => ?_
        simp [mem_cons.mp hH x y hfx]
      rw [e1, e2]
      refine ih y t' f B K hB (fun H hH => ?_) (fun J hJ hJt w => hK J hJ (by omega) w)
      have := hq H hH
      simp only [OComp.queries_query', List.length_cons, hH x y hfx] at this
      omega
    | none =>
      have hMpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨H0 x⟩
      have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hMpos
      set M : ℝ := (Fintype.card Y : ℝ)
      -- per-branch bound
      have hbr : ∀ y : Y,
          (((B.filter fun H => H x = y).filter fun H => (k y).eval H = true).card : ℝ) *
              ((cons (Function.update f x (some y))).card : ℝ) ≤
            K / M * (((cons (Function.update f x (some y))).filter
              fun H => (k y).eval H = true).card : ℝ) := by
        intro y
        refine ih y t' (Function.update f x (some y)) (B.filter fun H => H x = y) (K / M)
          ?_ ?_ ?_
        · intro H hH
          rw [Finset.mem_filter] at hH
          exact (consistent_update_iff hfx y H).mpr ⟨hB H hH.1, hH.2⟩
        · intro H hH
          rw [consistent_update_iff hfx] at hH
          have := hq H hH.1
          simp only [OComp.queries_query', List.length_cons, hH.2] at this
          omega
        · intro J hJ hJt w
          have hxJ : x ∉ J := by
            intro hx
            have := hJ x hx
            simp at this
          have hJ' : ∀ z ∈ insert x J, f z = none := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hfx
            · have := hJ z hz
              have hzx : z ≠ x := fun h => hxJ (h ▸ hz)
              rwa [Function.update_of_ne hzx] at this
          have h := hK (insert x J) hJ' (by rw [Finset.card_insert_of_notMem hxJ]; omega)
            (Function.update w x y)
          rw [Finset.card_insert_of_notMem hxJ, pow_succ] at h
          have e : ((B.filter fun H => H x = y).filter fun H => ∀ z ∈ J, H z = w z) =
              B.filter fun H => ∀ z ∈ insert x J, H z = Function.update w x y z := by
            rw [Finset.filter_filter]
            refine Finset.filter_congr fun H _ => ?_
            constructor
            · rintro ⟨h1, h2⟩ z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · simp [h1]
              · have hzx : z ≠ x := fun h => hxJ (h ▸ hz)
                rw [Function.update_of_ne hzx]; exact h2 z hz
            · intro h
              refine ⟨by simpa using h x (Finset.mem_insert_self _ _), fun z hz => ?_⟩
              have hzx : z ≠ x := fun h => hxJ (h ▸ hz)
              have := h z (Finset.mem_insert_of_mem hz)
              rwa [Function.update_of_ne hzx] at this
          rw [e, le_div_iff₀ hM]
          linarith
      -- assemble
      have eL : ((B.filter fun H => (OComp.query x k).eval H = true).card : ℝ) =
          ∑ y : Y, (((B.filter fun H => H x = y).filter fun H => (k y).eval H = true).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun H => H x) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 2
        ext H
        by_cases hy : H x = y
        · subst hy; simp; exact Finset.mem_filter
        · simp [hy]
      have eR : (((cons f).filter fun H => (OComp.query x k).eval H = true).card : ℝ) =
          ∑ y : Y, (((cons (Function.update f x (some y))).filter
            fun H => (k y).eval H = true).card : ℝ) := by
        rw [card_cons_filter_split hfx]
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 2
        refine Finset.filter_congr fun H hH => ?_
        rw [mem_cons, consistent_update_iff hfx] at hH
        simp [hH.2]
      have eC : ∀ y : Y, ((cons f).card : ℝ) =
          ((cons (Function.update f x (some y))).card : ℝ) * M := by
        intro y
        rw [← card_cons_update hfx y]
        push_cast; rfl
      rw [eL, eR, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [eC y, ← mul_assoc]
      have := hbr y
      calc _ ≤ K / M * (((cons (Function.update f x (some y))).filter
              fun H => (k y).eval H = true).card : ℝ) * M :=
            mul_le_mul_of_nonneg_right this hM.le
        _ = _ := by field_simp

/-- `probOn` as a sum over coins. -/
lemma probOn_eq {Ω : Type} [Fintype Ω] (B : Finset (X → Y)) (E : (X → Y) → Ω → Prop)
    [∀ H ω, Decidable (E H ω)] :
    probOn B E = (∑ ω : Ω, ((B.filter fun H => E H ω).card : ℝ)) /
      ((B.card : ℝ) * (Fintype.card Ω : ℝ)) := by
  unfold probOn
  congr 1
  rw [Finset.card_filter, Finset.sum_product_right]
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.card_filter]
  push_cast
  rfl

/-- `probBF` as a sum over coins. -/
lemma probBF_eq {Ω : Type} [Fintype Ω] (f : X → Option Y) (E : (X → Y) → Ω → Prop)
    [∀ H ω, Decidable (E H ω)] :
    probBF f E = (∑ ω : Ω, (((cons f).filter fun H => E H ω).card : ℝ)) /
      (((cons f).card : ℝ) * (Fintype.card Ω : ℝ)) := by
  classical
  unfold probBF
  have h1 : ∀ inst, (@Finset.filter _ (fun p : (X → Y) × Ω => Consistent f p.1 ∧ E p.1 p.2)
      inst Finset.univ) = (cons f ×ˢ Finset.univ).filter fun p => E p.1 p.2 := by
    intro inst; ext p; simp [mem_cons]
  have h2 : ∀ inst, (@Finset.filter _ (fun p : (X → Y) × Ω => Consistent f p.1) inst
      Finset.univ) = cons f ×ˢ Finset.univ := by
    intro inst; ext p; simp [mem_cons]
  rw [h1, h2, Finset.card_product, Finset.card_univ]
  congr 1
  · rw [Finset.card_filter, Finset.sum_product_right]
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  · push_cast; rfl

theorem dense_bf' {Ω : Type} [Fintype Ω] {T : ℕ} (G : Ω → OComp X Y Bool)
    (hG : ∀ ω, (G ω).QueryBounded T)
    (f : X → Option Y) (B : Finset (X → Y)) (hBne : B.Nonempty)
    (hB : ∀ H ∈ B, Consistent f H) (c : ℝ)
    (hc : ∀ J : Finset X, (∀ x ∈ J, f x = none) → J.card ≤ T → ∀ w : X → Y,
      ((B.filter fun H => ∀ x ∈ J, H x = w x).card : ℝ) * (Fintype.card Y : ℝ) ^ J.card ≤
        c * (B.card : ℝ)) :
    probOn B (fun H ω => (G ω).eval H = true) ≤
      c * probBF f (fun H ω => (G ω).eval H = true) := by
  classical
  rw [probOn_eq, probBF_eq]
  obtain ⟨H0, hH0⟩ := hBne
  have hCpos : (0 : ℝ) < (cons f).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨H0, mem_cons.mpr (hB H0 hH0)⟩
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨H0, hH0⟩
  rcases (Nat.eq_zero_or_pos (Fintype.card Ω)) with hΩ | hΩ
  · simp [hΩ]
  have hΩ' : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have key : ∀ ω, ((B.filter fun H => (G ω).eval H = true).card : ℝ) * ((cons f).card : ℝ) ≤
      (c * B.card) * (((cons f).filter fun H => (G ω).eval H = true).card : ℝ) :=
    fun ω => dense_aux (G ω) T f B _ hB (fun H _ => hG ω H) hc
  have hsum : (∑ ω : Ω, ((B.filter fun H => (G ω).eval H = true).card : ℝ)) *
      ((cons f).card : ℝ) ≤ (c * B.card) *
        ∑ ω : Ω, (((cons f).filter fun H => (G ω).eval H = true).card : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => key ω
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (c * B.card) * (∑ ω : Ω, (((cons f).filter fun H => (G ω).eval H = true).card : ℝ))
        / ((cons f).card : ℝ) := by rw [le_div_iff₀ hCpos]; exact hsum
    _ = _ := by field_simp

end CityAIROM.PSol

-- ===== Presampling =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

/-- The oracles of `R` agreeing with `v` on `I`. -/
def agree (R : Finset (X → Y)) (I : Finset X) (v : X → Y) : Finset (X → Y) :=
  R.filter fun H => ∀ x ∈ I, H x = v x

lemma agree_empty (R : Finset (X → Y)) (v : X → Y) : agree R ∅ v = R := by
  unfold agree; simp

lemma agree_agree (R : Finset (X → Y)) (I J : Finset X) (hIJ : Disjoint I J) (v w : X → Y) :
    agree (agree R I v) J w = agree R (I ∪ J) (fun x => if x ∈ I then v x else w x) := by
  unfold agree
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun H _ => ?_
  constructor
  · rintro ⟨h1, h2⟩ x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp [hx, h1 x hx]
    · have : x ∉ I := Finset.disjoint_right.mp hIJ hx
      simp [this, h2 x hx]
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := h x (Finset.mem_union_left _ hx); simpa [hx] using this
    · have hxI : x ∉ I := Finset.disjoint_right.mp hIJ hx
      have := h x (Finset.mem_union_right _ hx); simpa [hxI] using this

/-- Density inequality, the arithmetic core: from heaviness of `(I, v)` and non-heaviness of
`(I ∪ J, v')`. -/
lemma density_arith {T i j r b a' m : ℕ} (hj : j ≤ T)
    (hheavy : 2 ^ i * r ^ T ≤ (b * m ^ i) ^ T)
    (hlight : ¬ 2 ^ (i + j) * r ^ T ≤ (a' * m ^ (i + j)) ^ T) :
    a' * m ^ j ≤ 2 * b := by
  by_contra hc
  push Not at hc
  apply hlight
  have h1 : (2 * b) ^ T ≤ (a' * m ^ j) ^ T := Nat.pow_le_pow_left hc.le T
  calc 2 ^ (i + j) * r ^ T = 2 ^ j * (2 ^ i * r ^ T) := by ring
    _ ≤ 2 ^ T * (b * m ^ i) ^ T :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hj) hheavy
    _ = (2 * b) ^ T * (m ^ i) ^ T := by ring
    _ ≤ (a' * m ^ j) ^ T * (m ^ i) ^ T := Nat.mul_le_mul_right _ h1
    _ = (a' * m ^ (i + j)) ^ T := by ring

theorem presampling_core {Ω : Type} [Fintype Ω] {S T P g : ℕ} (W : Ω → OComp X Y Bool)
    (hW : ∀ ω, (W ω).QueryBounded T) (hP : (S + g) * T ≤ P) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ f : X → Option Y, fixedCard f ≤ P →
      probBF f (fun H ω => (W ω).eval H = true) ≤ ε) :
    ∀ R : Finset (X → Y), (∑ ω : Ω, ((R.filter fun H => (W ω).eval H = true).card : ℝ)) ≤
      (Fintype.card Ω : ℝ) * (2 * ε * R.card +
        ((Fintype.card Y : ℝ) ^ Fintype.card X) / 2 ^ (S + g)) := by
  classical
  set M := Fintype.card Y
  set N := Fintype.card X
  intro R
  induction hR : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
  subst hR
  by_cases hsmall : R.card * 2 ^ (S + g) ≤ M ^ N
  · -- small case
    have hRL : (R.card : ℝ) ≤ (M : ℝ) ^ N / 2 ^ (S + g) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hsmall
    calc (∑ ω : Ω, ((R.filter fun H => (W ω).eval H = true).card : ℝ))
        ≤ ∑ _ω : Ω, (R.card : ℝ) :=
          Finset.sum_le_sum fun ω _ => by exact_mod_cast Finset.card_filter_le _ _
      _ = (Fintype.card Ω : ℝ) * R.card := by simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have : 0 ≤ 2 * ε * R.card := by positivity
          linarith
  push Not at hsmall
  have hRpos : 0 < R.card := by
    rcases Nat.eq_zero_or_pos R.card with h | h
    · rw [h] at hsmall; simp at hsmall
    · exact h
  obtain ⟨H0, hH0⟩ := Finset.card_pos.mp hRpos
  -- heavy pairs
  let heavy : Finset X × (X → Y) → Prop := fun p =>
    2 ^ p.1.card * R.card ^ T ≤ ((agree R p.1 p.2).card * M ^ p.1.card) ^ T
  let cand := (Finset.univ : Finset (Finset X × (X → Y))).filter heavy
  have hcand : cand.Nonempty := ⟨(∅, H0), by simp [cand, heavy, agree_empty]⟩
  obtain ⟨⟨I, v⟩, hmem, hmax⟩ := cand.exists_max_image (fun p => p.1.card) hcand
  have hheavy : heavy (I, v) := (Finset.mem_filter.mp hmem).2
  simp only [heavy] at hheavy
  set B := agree R I v with hBdef
  set f := fixOf I v with hfdef
  have hBsub : ∀ H ∈ B, Consistent f H := by
    intro H hH
    rw [← mem_cons, hfdef, mem_cons_fixOf]
    exact (Finset.mem_filter.mp hH).2
  have hBR : B ⊆ R := Finset.filter_subset _ _
  -- |I| ≤ P and B nonempty
  have hBM : B.card * M ^ I.card ≤ M ^ N := by
    rw [← card_cons_fixOf I v]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card fun H hH => by
      rw [mem_cons]; exact hBsub H hH)
  have hIP : I.card ≤ P := by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT
      simp at hheavy
      have : I.card = 0 := by
        by_contra h0; have := Nat.one_lt_two_pow h0; omega
      rw [this]; exact Nat.zero_le _
    · have h1 : 2 ^ I.card * R.card ^ T < 2 ^ ((S + g) * T) * R.card ^ T :=
        calc 2 ^ I.card * R.card ^ T ≤ (B.card * M ^ I.card) ^ T := hheavy
          _ ≤ (M ^ N) ^ T := Nat.pow_le_pow_left hBM T
          _ < (R.card * 2 ^ (S + g)) ^ T := Nat.pow_lt_pow_left hsmall (by omega)
          _ = 2 ^ ((S + g) * T) * R.card ^ T := by rw [mul_pow, pow_mul]; ring
      have h2 : 2 ^ I.card < 2 ^ ((S + g) * T) :=
        lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
      have h3 : I.card < (S + g) * T := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
      omega
  have hBpos : 0 < B.card := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · exfalso
      rw [h] at hheavy
      rcases Nat.eq_zero_or_pos T with hT | hT
      · subst hT
        simp at hheavy
        have : I.card = 0 := by
          by_contra h0; have := Nat.one_lt_two_pow h0; omega
        rw [Finset.card_eq_zero] at this
        subst this
        rw [hBdef, agree_empty] at h
        omega
      · rw [zero_mul, zero_pow (by omega)] at hheavy
        have : 0 < 2 ^ I.card * R.card ^ T := by positivity
        omega
    · exact h
  -- density
  have hdens : ∀ J : Finset X, (∀ x ∈ J, f x = none) → J.card ≤ T → ∀ w : X → Y,
      ((B.filter fun H => ∀ x ∈ J, H x = w x).card : ℝ) * (M : ℝ) ^ J.card ≤
        2 * (B.card : ℝ) := by
    intro J hJ hJT w
    have hdisj : Disjoint I J := by
      rw [Finset.disjoint_right]
      intro x hx hxI
      have := hJ x hx
      simp [hfdef, fixOf, hxI] at this
    have hnat : (agree B J w).card * M ^ J.card ≤ 2 * B.card := by
      rcases Finset.eq_empty_or_nonempty J with hJe | hJne
      · subst hJe; rw [agree_empty]; simp; omega
      · have hlight : ¬ heavy (I ∪ J, fun x => if x ∈ I then v x else w x) := by
          intro hh
          have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
          simp only at this
          rw [Finset.card_union_of_disjoint hdisj] at this
          have := Finset.card_pos.mpr hJne
          omega
        simp only [heavy] at hlight
        rw [← agree_agree R I J hdisj, Finset.card_union_of_disjoint hdisj] at hlight
        exact density_arith hJT hheavy hlight
    have : ((agree B J w).card : ℝ) * (M : ℝ) ^ J.card ≤ 2 * (B.card : ℝ) := by
      exact_mod_cast hnat
    exact this
  -- apply dense_bf'
  have hdb := dense_bf' W hW f B (Finset.card_pos.mp hBpos) hBsub 2 hdens
  have hbf := hε f (by rw [hfdef, fixedCard_fixOf]; exact hIP)
  rw [probOn_eq] at hdb
  have hBsum : (∑ ω : Ω, ((B.filter fun H => (W ω).eval H = true).card : ℝ)) ≤
      (Fintype.card Ω : ℝ) * (2 * ε * B.card) := by
    rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hΩ | hΩ
    · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hΩ
      simp [Finset.univ_eq_empty]
    · have hpos : (0 : ℝ) < (B.card : ℝ) * (Fintype.card Ω : ℝ) := by positivity
      rw [div_le_iff₀ hpos] at hdb
      calc _ ≤ 2 * probBF f (fun H ω => (W ω).eval H = true) *
            ((B.card : ℝ) * (Fintype.card Ω : ℝ)) := hdb
        _ ≤ 2 * ε * ((B.card : ℝ) * (Fintype.card Ω : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hpos.le; linarith
        _ = _ := by ring
  -- recurse on R \ B
  have hcardN := Finset.card_sdiff_add_card_eq_card hBR
  have hlt : (R \ B).card < R.card := by omega
  have hIH := ih (R \ B).card hlt (R \ B) rfl
  have hsplit : ∀ ω, ((R.filter fun H => (W ω).eval H = true).card : ℝ) =
      (((R \ B).filter fun H => (W ω).eval H = true).card : ℝ) +
        ((B.filter fun H => (W ω).eval H = true).card : ℝ) := by
    intro ω
    have hRU : R = (R \ B) ∪ B := (Finset.sdiff_union_of_subset hBR).symm
    conv_lhs => rw [hRU]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
    push_cast; ring
  have hcard : (R.card : ℝ) = ((R \ B).card : ℝ) + B.card := by
    exact_mod_cast hcardN.symm
  rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_add_distrib, hcard]
  calc _ ≤ _ := add_le_add hIH hBsum
    _ = _ := by ring

lemma probBF_nonneg {Ω : Type} [Fintype Ω] (f : X → Option Y) (E : (X → Y) → Ω → Prop) :
    0 ≤ probBF f E := by
  unfold probBF; positivity

theorem presampling' {Ω : Type} [Fintype Ω] {S T P g : ℕ} (G : Fin (2 ^ S) → Ω → OComp X Y Bool)
    (hG : ∀ s ω, (G s ω).QueryBounded T) (adv : (X → Y) → Fin (2 ^ S))
    (hP : (S + g) * T ≤ P) (ε : ℝ)
    (hε : ∀ (s : Fin (2 ^ S)) (f : X → Option Y), fixedCard f ≤ P →
      probBF f (fun H ω => (G s ω).eval H = true) ≤ ε) :
    prob (fun p : (X → Y) × Ω => (G (adv p.1) p.2).eval p.1 = true) ≤
      2 * ε + 1 / 2 ^ g := by
  classical
  have hε0 : 0 ≤ ε := le_trans (probBF_nonneg (fun _ => none) _)
    (hε 0 (fun _ => none) (by simp [fixedCard]))
  set M := Fintype.card Y
  set N := Fintype.card X
  set L : ℝ := (M : ℝ) ^ N / 2 ^ (S + g)
  -- per-advice bound
  have hs : ∀ s : Fin (2 ^ S), (∑ ω : Ω, (((Finset.univ.filter fun H => adv H = s).filter
      fun H => (G s ω).eval H = true).card : ℝ)) ≤ (Fintype.card Ω : ℝ) *
        (2 * ε * (Finset.univ.filter fun H => adv H = s).card + L) :=
    fun s => presampling_core (G s) (hG s) hP ε hε0 (hε s) _
  -- count
  have hcount : ∀ inst, ((@Finset.filter _ (fun p : (X → Y) × Ω => (G (adv p.1) p.2).eval p.1 = true)
      inst Finset.univ).card : ℝ) = ∑ s : Fin (2 ^ S), ∑ ω : Ω,
        (((Finset.univ.filter fun H => adv H = s).filter
          fun H => (G s ω).eval H = true).card : ℝ) := by
    intro inst
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := adv)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.card_filter, Finset.sum_filter]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : adv H = s
    · subst hH; simp
    · simp [hH]
  have hsumA : (∑ s : Fin (2 ^ S), ((Finset.univ.filter fun H : X → Y => adv H = s).card : ℝ))
      = (M : ℝ) ^ N := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (X → Y)))
      (t := Finset.univ) (f := adv) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun] at this
    exact_mod_cast this.symm
  unfold prob
  rw [hcount, Fintype.card_prod, Fintype.card_fun]
  change _ / ((M ^ N * Fintype.card Ω : ℕ) : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos (M ^ N * Fintype.card Ω) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  have hpos' : (0 : ℝ) < (M : ℝ) ^ N * (Fintype.card Ω : ℝ) := by exact_mod_cast hpos
  push_cast
  rw [div_le_iff₀ hpos']
  calc _ ≤ ∑ s : Fin (2 ^ S), (Fintype.card Ω : ℝ) *
        (2 * ε * (Finset.univ.filter fun H => adv H = s).card + L) := Finset.sum_le_sum fun s _ => hs s
    _ = (Fintype.card Ω : ℝ) * (2 * ε * (M : ℝ) ^ N + 2 ^ S * L) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsumA]
        simp
    _ = _ := by
        simp only [L]
        rw [pow_add]
        field_simp

end CityAIROM.PSol

-- ===== Birthday =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset Classical

/-- No two distinct watched points are fixed to the same value. -/
def NoColl (U : Finset X) (f : X → Option Y) : Prop :=
  ∀ z ∈ U, ∀ z' ∈ U, z ≠ z' → ∀ y, f z = some y → f z' ≠ some y

/-- A collision among the watched points that are fixed or queried. -/
def CollE (U : Finset X) (f : X → Option Y) {α : Type} (c : OComp X Y α) (H : X → Y) : Prop :=
  ∃ z z', z ≠ z' ∧ z ∈ U ∧ z' ∈ U ∧ ((f z).isSome ∨ z ∈ c.queries H) ∧
    ((f z').isSome ∨ z' ∈ c.queries H) ∧ H z = H z'

/-- Values taken by `f` on watched points. -/
noncomputable def vals (U : Finset X) (f : X → Option Y) : Finset Y :=
  Finset.univ.filter fun y => ∃ z ∈ U, f z = some y

lemma collE_fixed {U : Finset X} {f : X → Option Y} {α : Type} {x : X} {k : Y → OComp X Y α}
    {y : Y} (hfx : f x = some y) (H : X → Y) (hH : H x = y) :
    CollE U f (OComp.query x k) H ↔ CollE U f (k y) H := by
  unfold CollE
  simp only [OComp.queries_query', List.mem_cons, hH]
  have key : ∀ z, ((f z).isSome = true ∨ z = x ∨ z ∈ (k y).queries H) ↔
      ((f z).isSome = true ∨ z ∈ (k y).queries H) := by
    intro z
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (by rw [hfx]; rfl)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  simp only [key]

lemma collE_update {U : Finset X} {f : X → Option Y} {α : Type} {x : X} {k : Y → OComp X Y α}
    (hfx : f x = none) (y : Y) (H : X → Y) (hH : H x = y) :
    CollE U f (OComp.query x k) H ↔ CollE U (Function.update f x (some y)) (k y) H := by
  unfold CollE
  simp only [OComp.queries_query', List.mem_cons, hH]
  have key : ∀ z, ((f z).isSome = true ∨ z = x ∨ z ∈ (k y).queries H) ↔
      ((Function.update f x (some y) z).isSome = true ∨ z ∈ (k y).queries H) := by
    intro z
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz, Function.update_of_ne hz]
  simp only [key]

theorem birthday_aux {α : Type} (U : Finset X) (c : OComp X Y α) : ∀ (t : ℕ) (f : X → Option Y),
    NoColl U f → (∀ H, Consistent f H → (c.queries H).length ≤ t) →
    2 * ((cons f).filter (CollE U f c)).card * Fintype.card Y ≤
      (2 * (vals U f).card * t + t * (t - 1)) * (cons f).card := by
  induction c with
  | ret a =>
    intro t f hN hq
    have : ((cons f).filter (CollE U f (OComp.ret a))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H hH hC
      obtain ⟨z, z', hne, hz, hz', h1, h2, heq⟩ := hC
      simp only [OComp.queries_ret', List.not_mem_nil, or_false] at h1 h2
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp h2
      have hc := mem_cons.mp hH
      have e1 := hc z y hy
      have e2 := hc z' y' hy'
      apply hN z hz z' hz' hne y hy
      rw [hy', ← e2, ← heq, e1]
    rw [this]; simp
  | query x k ih =>
    intro t f hN hq
    by_cases hC : (cons f).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      simp [hC]
    obtain ⟨H0, hH0⟩ := hC
    have ht := hq H0 (mem_cons.mp hH0)
    simp only [OComp.queries_query', List.length_cons] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    cases hfx : f x with
    | some y =>
      have e : (cons f).filter (CollE U f (OComp.query x k)) =
          (cons f).filter (CollE U f (k y)) := by
        refine Finset.filter_congr fun H hH => ?_
        exact collE_fixed hfx H (mem_cons.mp hH x y hfx)
      rw [e]
      have := ih y t' f hN (fun H hH => by
        have := hq H hH
        simp only [OComp.queries_query', List.length_cons, hH x y hfx] at this
        omega)
      refine le_trans this (Nat.mul_le_mul_right _ ?_)
      have : t' * (t' - 1) ≤ (t' + 1) * (t' + 1 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 2 * (vals U f).card * t' ≤ 2 * (vals U f).card * (t' + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    | none =>
      set V := vals U f
      set m := V.card
      set M := Fintype.card Y
      let Q := 2 * (m + 1) * t' + t' * (t' - 1)
      have hbr : ∀ y : Y, 2 * ((cons (Function.update f x (some y))).filter
          (CollE U (Function.update f x (some y)) (k y))).card * M ≤
          (if y ∈ V then 2 * (cons f).card else 0) +
            Q * (cons (Function.update f x (some y))).card := by
        intro y
        by_cases hyV : y ∈ V
        · rw [if_pos hyV, ← card_cons_update hfx y]
          have := Finset.card_filter_le (cons (Function.update f x (some y)))
            (CollE U (Function.update f x (some y)) (k y))
          have := Nat.mul_le_mul_right (2 * M) this
          nlinarith
        · rw [if_neg hyV, zero_add]
          have hN' : NoColl U (Function.update f x (some y)) := by
            intro z hz z' hz' hne y' h1 h2
            by_cases hzx : z = x
            · subst hzx
              have hz'x : z' ≠ z := fun h => hne h.symm
              rw [Function.update_self] at h1
              rw [Function.update_of_ne hz'x] at h2
              cases h1
              exact hyV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z', hz', h2⟩)
            · rw [Function.update_of_ne hzx] at h1
              by_cases hz'x : z' = x
              · subst hz'x
                rw [Function.update_self] at h2
                cases h2
                exact hyV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, h1⟩)
              · rw [Function.update_of_ne hz'x] at h2
                exact hN z hz z' hz' hne y' h1 h2
          have hV : (vals U (Function.update f x (some y))).card ≤ m + 1 := by
            have : vals U (Function.update f x (some y)) ⊆ insert y V := by
              intro y' hy'
              obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.mp hy').2
              by_cases hzx : z = x
              · subst hzx; rw [Function.update_self] at hzy; cases hzy; simp
              · rw [Function.update_of_ne hzx] at hzy
                exact Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hzy⟩)
            exact le_trans (Finset.card_le_card this) (Finset.card_insert_le _ _)
          have := ih y t' (Function.update f x (some y)) hN' (fun H hH => by
            rw [consistent_update_iff hfx] at hH
            have := hq H hH.1
            simp only [OComp.queries_query', List.length_cons, hH.2] at this
            omega)
          refine le_trans this (Nat.mul_le_mul_right _ ?_)
          have : 2 * (vals U (Function.update f x (some y))).card * t' ≤ 2 * (m + 1) * t' :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      -- assemble
      have eL : ((cons f).filter (CollE U f (OComp.query x k))).card =
          ∑ y : Y, ((cons (Function.update f x (some y))).filter
            (CollE U (Function.update f x (some y)) (k y))).card := by
        rw [card_cons_filter_split hfx]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        refine Finset.filter_congr fun H hH => ?_
        rw [mem_cons, consistent_update_iff hfx] at hH
        exact collE_update hfx y H hH.2
      have eC : ∑ y : Y, (cons (Function.update f x (some y))).card = (cons f).card := by
        have := card_cons_filter_split (E := fun _ => True) hfx
        simpa using this.symm
      have eV : ∑ y : Y, (if y ∈ V then 2 * (cons f).card else 0) = 2 * (cons f).card * m := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have : (Finset.univ.filter fun y => y ∈ V) = V := by ext; simp
        rw [this]; ring
      calc 2 * ((cons f).filter (CollE U f (OComp.query x k))).card * M
          = ∑ y : Y, 2 * ((cons (Function.update f x (some y))).filter
            (CollE U (Function.update f x (some y)) (k y))).card * M := by
            rw [eL, Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ y : Y, ((if y ∈ V then 2 * (cons f).card else 0) +
            Q * (cons (Function.update f x (some y))).card) := Finset.sum_le_sum fun y _ => hbr y
        _ = 2 * (cons f).card * m + Q * (cons f).card := by
            rw [Finset.sum_add_distrib, eV, ← Finset.mul_sum, eC]
        _ = (2 * m * (t' + 1) + (t' + 1) * (t' + 1 - 1)) * (cons f).card := by
            simp only [Q]
            rcases t' with _ | s
            · simp; ring
            · simp only [Nat.add_sub_cancel]; ring

end CityAIROM.PSol

-- ===== OwBF =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

lemma run_update {α : Type} (c : OComp X Y α) (x : X) (y' : Y) (H : X → Y)
    (hx : x ∉ c.queries H) :
    c.eval (Function.update H x y') = c.eval H ∧
      c.queries (Function.update H x y') = c.queries H := by
  induction c with
  | ret a => exact ⟨rfl, rfl⟩
  | query q k ih =>
    simp only [OComp.queries_query', List.mem_cons, not_or] at hx
    have hq : Function.update H x y' q = H q := Function.update_of_ne (Ne.symm hx.1) _ _
    simp only [OComp.eval_query', OComp.queries_query', hq]
    obtain ⟨h1, h2⟩ := ih (H q) hx.2
    exact ⟨h1, by rw [h2]⟩

lemma consistent_update_of_none {f : X → Option Y} {x : X} (hx : f x = none) (H : X → Y)
    (hH : Consistent f H) (y : Y) : Consistent f (Function.update H x y) := by
  intro z w hz
  have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
  rw [Function.update_of_ne hzx]; exact hH z w hz

/-- Fiber lemma: an event invariant under resampling an unfixed point `x` has exactly a
`1/M` fraction with `H x = y`. -/
lemma card_fiber {f : X → Option Y} {x : X} (hx : f x = none) (E : (X → Y) → Prop)
    [DecidablePred E] (hE : ∀ H y', E H → E (Function.update H x y')) (y : Y) :
    ((cons f).filter fun H => H x = y ∧ E H).card * Fintype.card Y =
      ((cons f).filter E).card := by
  rw [card_cons_filter_split hx E]
  have e1 : ((cons f).filter fun H => H x = y ∧ E H) =
      (cons (Function.update f x (some y))).filter E := by
    ext H; simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx]; tauto
  have e2 : ∀ y', ((cons (Function.update f x (some y'))).filter E).card =
      ((cons (Function.update f x (some y))).filter E).card := by
    intro y'
    refine Finset.card_bij' (fun H _ => Function.update H x y) (fun H _ => Function.update H x y')
      ?_ ?_ ?_ ?_
    · intro H hH
      simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx] at hH ⊢
      exact ⟨⟨consistent_update_of_none hx H hH.1.1 y, by simp⟩, hE H y hH.2⟩
    · intro H hH
      simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx] at hH ⊢
      exact ⟨⟨consistent_update_of_none hx H hH.1.1 y', by simp⟩, hE H y' hH.2⟩
    · intro H hH
      simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx] at hH
      rw [Function.update_idem, ← hH.1.2, Function.update_eq_self]
    · intro H hH
      simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx] at hH
      rw [Function.update_idem, ← hH.1.2, Function.update_eq_self]
  rw [e1, Finset.sum_congr rfl fun y' _ => e2 y', Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- Unpredictability of the value at the output point. -/
theorem predict_aux (y : Y) (c : OComp X Y X) : ∀ (t : ℕ) (f : X → Option Y),
    (∀ H, Consistent f H → (c.queries H).length ≤ t) →
    ((cons f).filter fun H => H (c.eval H) = y).card * Fintype.card Y ≤
      ((if y ∈ vals Finset.univ f then Fintype.card Y else 0) + (t + 1)) * (cons f).card := by
  classical
  induction c with
  | ret a =>
    intro t f _
    show ((cons f).filter fun H => H a = y).card * _ ≤ _
    cases hfa : f a with
    | some y0 =>
      by_cases hy : y0 = y
      · subst hy
        have : y0 ∈ vals Finset.univ f :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, Finset.mem_univ _, hfa⟩
        rw [if_pos this]
        have := Nat.mul_le_mul_right (Fintype.card Y) (Finset.card_filter_le (cons f) (fun H => H a = y0))
        nlinarith
      · have : ((cons f).filter fun H => H a = y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro H hH h
          exact hy ((mem_cons.mp hH a y0 hfa).symm.trans h)
        rw [this]; simp
    | none =>
      have := card_fiber hfa (fun _ => True) (fun _ _ _ => trivial) y
      simp only [and_true, Finset.filter_true] at this
      rw [this]
      nlinarith [Nat.zero_le ((if y ∈ vals Finset.univ f then Fintype.card Y else 0) *
        (cons f).card), Nat.zero_le (t * (cons f).card)]
  | query q k ih =>
    intro t f hq
    by_cases hC : (cons f).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hC; simp [hC]
    obtain ⟨H0, hH0⟩ := hC
    have ht := hq H0 (mem_cons.mp hH0)
    simp only [OComp.queries_query', List.length_cons] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    cases hfq : f q with
    | some y0 =>
      have e : ((cons f).filter fun H => H ((OComp.query q k).eval H) = y) =
          (cons f).filter fun H => H ((k y0).eval H) = y := by
        refine Finset.filter_congr fun H hH => ?_
        simp [mem_cons.mp hH q y0 hfq]
      rw [e]
      have := ih y0 t' f (fun H hH => by
        have := hq H hH
        simp only [OComp.queries_query', List.length_cons, hH q y0 hfq] at this
        omega)
      refine le_trans this (Nat.mul_le_mul_right _ ?_)
      omega
    | none =>
      set M := Fintype.card Y
      set iv := if y ∈ vals Finset.univ f then M else 0
      have hbr : ∀ y' : Y, ((cons (Function.update f q (some y'))).filter
          fun H => H ((k y').eval H) = y).card * M ≤
          (if y' = y then (cons f).card else 0) +
            (iv + (t' + 1)) * (cons (Function.update f q (some y'))).card := by
        intro y'
        by_cases hy' : y' = y
        · rw [if_pos hy', ← card_cons_update hfq y']
          have := Finset.card_filter_le (cons (Function.update f q (some y')))
            (fun H => H ((k y').eval H) = y)
          nlinarith [Nat.zero_le ((iv + (t' + 1)) * (cons (Function.update f q (some y'))).card)]
        · rw [if_neg hy', zero_add]
          have := ih y' t' (Function.update f q (some y')) (fun H hH => by
            rw [consistent_update_iff hfq] at hH
            have := hq H hH.1
            simp only [OComp.queries_query', List.length_cons, hH.2] at this
            omega)
          refine le_trans this (Nat.mul_le_mul_right _ ?_)
          have : (if y ∈ vals Finset.univ (Function.update f q (some y')) then M else 0) ≤ iv := by
            by_cases hv : y ∈ vals Finset.univ (Function.update f q (some y'))
            · rw [if_pos hv]
              obtain ⟨z, -, hz⟩ := (Finset.mem_filter.mp hv).2
              by_cases hzq : z = q
              · subst hzq; rw [Function.update_self] at hz; cases hz; exact absurd rfl hy'
              · rw [Function.update_of_ne hzq] at hz
                have : y ∈ vals Finset.univ f :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, Finset.mem_univ _, hz⟩
                simp only [iv, if_pos this, le_refl]
            · rw [if_neg hv]; exact Nat.zero_le _
          omega
      have eL : ((cons f).filter fun H => H ((OComp.query q k).eval H) = y).card =
          ∑ y' : Y, ((cons (Function.update f q (some y'))).filter
            fun H => H ((k y').eval H) = y).card := by
        rw [card_cons_filter_split hfq]
        refine Finset.sum_congr rfl fun y' _ => ?_
        congr 1
        refine Finset.filter_congr fun H hH => ?_
        rw [mem_cons, consistent_update_iff hfq] at hH
        simp [hH.2]
      have eC : ∑ y' : Y, (cons (Function.update f q (some y'))).card = (cons f).card := by
        have := card_cons_filter_split (E := fun _ => True) hfq
        simpa using this.symm
      calc ((cons f).filter fun H => H ((OComp.query q k).eval H) = y).card * M
          = ∑ y' : Y, ((cons (Function.update f q (some y'))).filter
            fun H => H ((k y').eval H) = y).card * M := by rw [eL, Finset.sum_mul]
        _ ≤ ∑ y' : Y, ((if y' = y then (cons f).card else 0) +
            (iv + (t' + 1)) * (cons (Function.update f q (some y'))).card) :=
            Finset.sum_le_sum fun y' _ => hbr y'
        _ = (cons f).card + (iv + (t' + 1)) * (cons f).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, eC]
            simp
        _ = (iv + (t' + 1 + 1)) * (cons f).card := by ring

lemma owGame_eval (B : Y → OComp X Y X) (x : X) (H : X → Y) :
    (owGame B x).eval H = decide (H ((B (H x)).eval H) = H x) := by
  unfold owGame
  simp only [OComp.eval_query']
  rw [OComp.eval_bind']
  rfl

lemma owGame_queries (B : Y → OComp X Y X) (x : X) (H : X → Y) :
    (owGame B x).queries H = x :: ((B (H x)).queries H ++ [(B (H x)).eval H]) := by
  unfold owGame
  simp only [OComp.queries_query']
  rw [OComp.queries_bind']
  rfl

lemma owGame_queryBounded (B : Y → OComp X Y X) {T : ℕ} (hB : ∀ y, (B y).QueryBounded T)
    (x : X) : (owGame B x).QueryBounded (T + 2) := by
  intro H
  rw [owGame_queries]
  simp only [List.length_cons, List.length_append, List.length_nil]
  have := hB (H x) H
  omega

/-- The inverter on `y` outputs a preimage of `y`. -/
def owW (B : Y → OComp X Y X) (y : Y) (H : X → Y) : Prop := H ((B y).eval H) = y

/-- The inverter on `y` queries or outputs `x`. -/
def owZ (B : Y → OComp X Y X) (y : Y) (x : X) (H : X → Y) : Prop :=
  x ∈ (B y).queries H ∨ (B y).eval H = x

instance owW_dec (B : Y → OComp X Y X) (y : Y) : DecidablePred (owW B y) :=
  fun H => inferInstanceAs (Decidable (H ((B y).eval H) = y))

instance owZ_dec (B : Y → OComp X Y X) (y : Y) (x : X) : DecidablePred (owZ B y x) :=
  fun H => inferInstanceAs (Decidable (x ∈ (B y).queries H ∨ (B y).eval H = x))

lemma owZ_inv (B : Y → OComp X Y X) (y : Y) (x : X) (H : X → Y) (y' : Y) (hZ : owZ B y x H) :
    owZ B y x (Function.update H x y') := by
  by_contra hn
  simp only [owZ, not_or] at hn
  have := run_update (B y) x (H x) (Function.update H x y') hn.1
  rw [Function.update_idem, Function.update_eq_self] at this
  simp only [owZ] at hZ
  rw [← this.1, ← this.2] at hn
  exact hZ.elim hn.1 hn.2

lemma owNZW_inv (B : Y → OComp X Y X) (y : Y) (x : X) (H : X → Y) (y' : Y)
    (h : ¬ owZ B y x H ∧ owW B y H) :
    ¬ owZ B y x (Function.update H x y') ∧ owW B y (Function.update H x y') := by
  obtain ⟨hZ, hW⟩ := h
  simp only [owZ, not_or] at hZ
  have hr := run_update (B y) x y' H hZ.1
  refine ⟨?_, ?_⟩
  · simp only [owZ, not_or, hr.1, hr.2]; exact hZ
  · simp only [owW, hr.1]
    rw [Function.update_of_ne hZ.2]; exact hW

lemma ow_unfixed (B : Y → OComp X Y X) (f : X → Option Y) (x : X) (hx : f x = none) :
    ((cons f).filter fun H => (owGame B x).eval H = true).card * Fintype.card Y ≤
      ∑ y : Y, (((cons f).filter (owZ B y x)).card + ((cons f).filter (owW B y)).card) := by
  have e : ((cons f).filter fun H => (owGame B x).eval H = true).card =
      ∑ y : Y, ((cons f).filter fun H => H x = y ∧ owW B y H).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun H => H x) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun H _ => ?_
    rw [owGame_eval, decide_eq_true_eq, owW]
    constructor
    · rintro ⟨h2, h3⟩; subst h3; exact ⟨rfl, h2⟩
    · rintro ⟨h3, h2⟩; subst h3; exact ⟨h2, rfl⟩
  rw [e, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit : ((cons f).filter fun H => H x = y ∧ owW B y H).card ≤
      ((cons f).filter fun H => H x = y ∧ owZ B y x H).card +
        ((cons f).filter fun H => H x = y ∧ (¬ owZ B y x H ∧ owW B y H)).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro H hH
      simp only [Finset.mem_filter, Finset.mem_union] at hH ⊢
      by_cases hz : owZ B y x H
      · exact Or.inl ⟨hH.1, hH.2.1, hz⟩
      · exact Or.inr ⟨hH.1, hH.2.1, hz, hH.2.2⟩
    · rw [Finset.disjoint_filter]
      intro H _ h1 h2
      exact h2.2.1 h1.2
  have f1 : ((cons f).filter fun H => H x = y ∧ owZ B y x H).card * Fintype.card Y =
      ((cons f).filter (owZ B y x)).card :=
    card_fiber hx (owZ B y x) (fun H y' h => owZ_inv B y x H y' h) y
  have f2 : ((cons f).filter fun H => H x = y ∧ (¬ owZ B y x H ∧ owW B y H)).card *
      Fintype.card Y = ((cons f).filter fun H => ¬ owZ B y x H ∧ owW B y H).card :=
    card_fiber hx (fun H => ¬ owZ B y x H ∧ owW B y H) (fun H y' h => owNZW_inv B y x H y' h) y
  have f3 : ((cons f).filter fun H => ¬ owZ B y x H ∧ owW B y H).card ≤
      ((cons f).filter (owW B y)).card :=
    Finset.card_le_card fun H hH => by
      simp only [Finset.mem_filter] at hH ⊢; exact ⟨hH.1, hH.2.2⟩
  calc ((cons f).filter fun H => H x = y ∧ owW B y H).card * Fintype.card Y
      ≤ (((cons f).filter fun H => H x = y ∧ owZ B y x H).card +
        ((cons f).filter fun H => H x = y ∧ (¬ owZ B y x H ∧ owW B y H)).card) *
          Fintype.card Y := Nat.mul_le_mul_right _ hsplit
    _ = _ := add_mul _ _ _
    _ ≤ _ := by rw [f1, f2]; exact Nat.add_le_add_left f3 _

lemma ow_Zsum (B : Y → OComp X Y X) {T : ℕ} (hB : ∀ y, (B y).QueryBounded T) (f : X → Option Y)
    (y : Y) : ∑ x : X, ((cons f).filter (owZ B y x)).card ≤ (T + 1) * (cons f).card := by
  have : ∑ x : X, ((cons f).filter (owZ B y x)).card =
      ∑ H ∈ cons f, (Finset.univ.filter fun x => owZ B y x H).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [this, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun H _ => ?_
  have hsub : (Finset.univ.filter fun x => owZ B y x H) ⊆
      ((B y).queries H ++ [(B y).eval H]).toFinset := by
    intro x hx
    have hx2 : owZ B y x H := (Finset.mem_filter.mp hx).2
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
    rcases hx2 with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  refine le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) ?_)
  simp only [List.length_append, List.length_singleton]
  have := hB y H
  omega

lemma ow_Wsum (B : Y → OComp X Y X) {T P : ℕ} (hB : ∀ y, (B y).QueryBounded T)
    (f : X → Option Y) (hf : fixedCard f ≤ P) (H0 : X → Y) :
    (∑ y : Y, ((cons f).filter (owW B y)).card) * Fintype.card Y ≤
      (P * Fintype.card Y + (T + 1) * Fintype.card Y) * (cons f).card := by
  have hp : ∀ y, ((cons f).filter (owW B y)).card * Fintype.card Y ≤
      ((if y ∈ vals Finset.univ f then Fintype.card Y else 0) + (T + 1)) * (cons f).card :=
    fun y => predict_aux y (B y) T f (fun H _ => hB y H)
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun y _ => hp y) ?_
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, smul_eq_mul]
  have hv : (Finset.univ.filter fun y => y ∈ vals Finset.univ f).card ≤ P := by
    refine le_trans ?_ hf
    unfold fixedCard
    have : (Finset.univ.filter fun y => y ∈ vals Finset.univ f) ⊆
        (Finset.univ.filter fun x => (f x).isSome).image (fun x => (f x).getD (H0 x)) := by
      intro y hy
      simp only [Finset.mem_filter, vals, Finset.mem_univ, true_and] at hy
      obtain ⟨z, hz⟩ := hy
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hz]; rfl
      · rw [hz]; rfl
    exact le_trans (Finset.card_le_card this) Finset.card_image_le
  have := Nat.mul_le_mul_right (Fintype.card Y) hv
  have h2 : (T + 1) * Fintype.card Y = Fintype.card Y * (T + 1) := mul_comm _ _
  omega

lemma ow_total (B : Y → OComp X Y X) {T P : ℕ} (hB : ∀ y, (B y).QueryBounded T)
    (f : X → Option Y) (hf : fixedCard f ≤ P) (H0 : X → Y) :
    (∑ x : X, ((cons f).filter fun H => (owGame B x).eval H = true).card) * Fintype.card Y ≤
      (P * Fintype.card Y + (T + 1) * Fintype.card Y) * (cons f).card +
        Fintype.card X * ∑ y : Y, ((cons f).filter (owW B y)).card := by
  set M := Fintype.card Y
  set C := cons f
  let FX : Finset X := Finset.univ.filter fun x => (f x).isSome
  have hFX : FX.card ≤ P := hf
  have hx : ∀ x, (C.filter fun H => (owGame B x).eval H = true).card * M ≤
      (if x ∈ FX then C.card * M else 0) +
        ∑ y : Y, ((C.filter (owZ B y x)).card + (C.filter (owW B y)).card) := by
    intro x
    by_cases hxF : x ∈ FX
    · rw [if_pos hxF]
      exact le_trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)) (Nat.le_add_right _ _)
    · rw [if_neg hxF, zero_add]
      have hxn : f x = none := by
        simp only [FX, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_ne_none, not_not] at hxF
        exact hxF
      exact ow_unfixed B f x hxn
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => hx x) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have e1 : (Finset.univ.filter fun x => x ∈ FX) = FX := by ext; simp
  rw [e1, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hZ : ∑ y : Y, ∑ x : X, (C.filter (owZ B y x)).card ≤ M * ((T + 1) * C.card) := by
    calc ∑ y : Y, ∑ x : X, (C.filter (owZ B y x)).card ≤ ∑ _y : Y, (T + 1) * C.card :=
          Finset.sum_le_sum fun y _ => ow_Zsum B hB f y
      _ = M * ((T + 1) * C.card) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hF : FX.card * (C.card * M) ≤ P * M * C.card := by
    calc FX.card * (C.card * M) ≤ P * (C.card * M) := Nat.mul_le_mul_right _ hFX
      _ = P * M * C.card := by ring
  have e2 : M * ((T + 1) * C.card) = (T + 1) * M * C.card := by ring
  have e3 : ∑ y : Y, Fintype.card X * (C.filter (owW B y)).card =
      Fintype.card X * ∑ y : Y, (C.filter (owW B y)).card := (Finset.mul_sum _ _ _).symm
  rw [add_mul]
  omega

theorem ow_bf' {T P : ℕ} (B : Y → OComp X Y X) (hB : ∀ y, (B y).QueryBounded T)
    (f : X → Option Y) (hf : fixedCard f ≤ P) :
    probBF f (fun H x => (owGame B x).eval H = true) ≤
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) +
        ((P + T + 1 : ℕ) : ℝ) / (Fintype.card Y : ℝ) := by
  classical
  rw [probBF_eq]
  have hRHS : 0 ≤ ((P + T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) +
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card Y : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos ((cons f).card * Fintype.card X) with h0 | hpos
  · have : (((cons f).card : ℝ) * (Fintype.card X : ℝ)) = 0 := by exact_mod_cast h0
    rw [this, div_zero]; exact hRHS
  have hCpos : 0 < (cons f).card := Nat.pos_of_mul_pos_right hpos
  have hNpos : 0 < Fintype.card X := Nat.pos_of_mul_pos_left hpos
  obtain ⟨H0, -⟩ := Finset.card_pos.mp hCpos
  have hMpos : 0 < Fintype.card Y := by
    obtain ⟨x0⟩ := Fintype.card_pos_iff.mp hNpos
    exact Fintype.card_pos_iff.mpr ⟨H0 x0⟩
  have ht := ow_total B hB f hf H0
  have hw := ow_Wsum B hB f hf H0
  -- divide hw by M
  have hw' : (∑ y : Y, ((cons f).filter (owW B y)).card) ≤ (P + T + 1) * (cons f).card := by
    have : (∑ y : Y, ((cons f).filter (owW B y)).card) * Fintype.card Y ≤
        ((P + T + 1) * (cons f).card) * Fintype.card Y := by
      calc _ ≤ _ := hw
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hMpos
  have hreal : ((∑ x : X, ((cons f).filter fun H => (owGame B x).eval H = true).card : ℕ) : ℝ) *
      (Fintype.card Y : ℝ) ≤ ((P + T + 1 : ℕ) : ℝ) * (cons f).card * Fintype.card Y +
        (Fintype.card X : ℝ) * (((P + T + 1 : ℕ) : ℝ) * (cons f).card) := by
    have h1 := Nat.mul_le_mul_left (Fintype.card X) hw'
    have h2 : (∑ x : X, ((cons f).filter fun H => (owGame B x).eval H = true).card) *
        Fintype.card Y ≤ (P + T + 1) * (cons f).card * Fintype.card Y +
          Fintype.card X * ((P + T + 1) * (cons f).card) := by
      calc _ ≤ _ := ht
        _ ≤ (P * Fintype.card Y + (T + 1) * Fintype.card Y) * (cons f).card +
            Fintype.card X * ((P + T + 1) * (cons f).card) := Nat.add_le_add_left h1 _
        _ = _ := by ring
    exact_mod_cast h2
  push_cast at hreal
  have hC' : (0 : ℝ) < (cons f).card := by exact_mod_cast hCpos
  have hN' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hNpos
  have hM' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hMpos
  rw [div_le_iff₀ (by positivity)]
  have e : ((P + T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) +
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card Y : ℝ) =
      (((P + T + 1 : ℕ) : ℝ) * Fintype.card Y + ((P + T + 1 : ℕ) : ℝ) * Fintype.card X) /
        ((Fintype.card X : ℝ) * Fintype.card Y) := by
    field_simp
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith [hreal]

end CityAIROM.PSol

-- ===== OwAI =====
namespace CityAIROM.PSol

theorem ow_ai' {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {S T : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X) (hA : ∀ s y, (A s y).QueryBounded T)
    (adv : (X → Y) → Fin (2 ^ S)) (g : ℕ) :
    prob (fun p : (X → Y) × X => (owGame (A (adv p.1)) p.2).eval p.1 = true) ≤
      2 * (((S + g) * (T + 2) + T + 1 : ℕ) : ℝ) *
          (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card Y : ℝ)) + 1 / 2 ^ g := by
  have h := presampling' (X := X) (Y := Y) (Ω := X) (S := S) (T := T + 2)
    (P := (S + g) * (T + 2)) (g := g) (fun s x => owGame (A s) x)
    (fun s x => owGame_queryBounded (A s) (hA s) x) adv le_rfl
    ((((S + g) * (T + 2) + T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) +
        (((S + g) * (T + 2) + T + 1 : ℕ) : ℝ) / (Fintype.card Y : ℝ))
    (fun s f hf => ow_bf' (A s) (hA s) f hf)
  refine le_trans h (le_of_eq ?_)
  ring

end CityAIROM.PSol

open CityAIROM in
theorem solution {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {S T : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X) (hA : ∀ s y, (A s y).QueryBounded T)
    (adv : (X → Y) → Fin (2 ^ S)) (g : ℕ) :
    prob (fun p : (X → Y) × X => (owGame (A (adv p.1)) p.2).eval p.1 = true) ≤
      2 * (((S + g) * (T + 2) + T + 1 : ℕ) : ℝ) *
          (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card Y : ℝ)) + 1 / 2 ^ g := by
  exact CityAIROM.PSol.ow_ai' A hA adv g
