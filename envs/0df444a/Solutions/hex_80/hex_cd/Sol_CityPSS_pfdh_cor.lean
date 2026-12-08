-- Prove2me | solution 1 for CityPSS.pfdh_cor
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:51.91467+00:00
-- url     : https://prove2.me/submissions/32ca9bb3-6988-481f-bc17-3da47f1f5ba4

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS.Sol

/-! ### from Basic -/
open Classical in
lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  unfold prob
  have : (Finset.univ.filter E) = Finset.univ := by
    ext w; simp [h w]
  rw [this, Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  gcongr
  exact h _

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  classical
  unfold prob
  have hc : (Finset.univ.filter (fun w : A × B => E w.1)).card =
      (Finset.univ.filter E).card * Fintype.card B := by
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.filter_product_left,
      Finset.univ_product_univ]
  rw [hc, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma prob_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold prob; congr

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  congr 1; funext w; exact propext (h w)

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

lemma queryAll_length {Q R A S : Type} (O : S → Q → R × S) (tag : A → Q) (l : List A)
    (s : S) : ((queryAll tag l).run O s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih]

/-! ### from Prob -/
open Classical in
/-- Independence lower bound on a product space. -/
lemma prob_prod_ge {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop)
    (F : A → B → Prop) (α : ℝ) (h : ∀ a, E a → α ≤ prob (F a)) :
    α * prob E ≤ prob (fun w : A × B => E w.1 ∧ F w.1 w.2) := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rcases (Fintype.card A).eq_zero_or_pos with hA | hA
  · simp [hA]
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  rw [Nat.cast_mul, mul_div_assoc', div_le_div_iff₀ hA' (by positivity), Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases hE : E a
  · have hb := h a hE
    rw [prob_eq_sum, le_div_iff₀ hB] at hb
    have : (∑ y, if F a y then (1 : ℝ) else 0) =
        ∑ y, if (E (a, y).1 ∧ F (a, y).1 (a, y).2) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun y _ => by simp [hE])
    have h2 : (α * 1) * ((Fintype.card A : ℝ) * Fintype.card B) ≤
        (∑ y, if F a y then (1 : ℝ) else 0) * Fintype.card A := by nlinarith
    calc _ = α * 1 * ((Fintype.card A : ℝ) * Fintype.card B) := by rw [if_pos hE]
      _ ≤ _ := h2
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by by_cases hF : F a y <;> simp [hE, hF])
  · simp [hE]

lemma sum_count_eq_length {M : Type*} [Fintype M] [DecidableEq M] (L : List M) :
    ∑ m, L.count m = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
    simp

/-- Counting functions with a forbidden value on `S` and a forced value at `m0 ∉ S`. -/
lemma prob_typed {M : Type*} [Fintype M] [DecidableEq M] {N : ℕ} [NeZero N] (S : Finset M)
    (m0 : M) (hm0 : m0 ∉ S) :
    prob (fun c : M → Fin N => (∀ m ∈ S, (c m).val ≠ 0) ∧ (c m0).val = 0) =
      (1 / N : ℝ) * (1 - 1 / N) ^ S.card := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let T : M → Finset (Fin N) := fun m =>
    if m ∈ S then Finset.univ.erase 0
    else if m = m0 then {0} else Finset.univ
  have hset : Finset.univ.filter (fun c : M → Fin N => (∀ m ∈ S, (c m).val ≠ 0) ∧ (c m0).val = 0)
      = Fintype.piFinset T := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T,
      Fin.val_eq_zero_iff, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩ m
      by_cases hm : m ∈ S
      · simp [hm, h1 m hm]
      · by_cases hm' : m = m0
        · subst hm'; simp [hm, h2]
        · simp [hm, hm']
    · intro h
      refine ⟨fun m hm => by simpa [hm] using h m, ?_⟩
      simpa [hm0] using h m0
  have hcard : ∀ m, ((T m).card : ℝ) / N =
      if m ∈ S then (1 - 1 / (N : ℝ)) else if m = m0 then (1 / (N : ℝ)) else (1 : ℝ) := by
    intro m
    by_cases hm : m ∈ S
    · simp only [T, hm, if_true, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N))]
      field_simp
      ring
    · by_cases hm' : m = m0
      · subst hm'; simp [T, hm]
      · simp only [T, hm, hm', if_false, Finset.card_univ, Fintype.card_fin]
        field_simp
  rw [prob_eq_card_div, hset, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  simp only [Fintype.card_fin]
  rw [Finset.prod_congr rfl (fun m _ => hcard m)]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one]
  have hfS : (Finset.univ.filter (fun m => m ∈ S)) = S := by ext; simp
  rw [hfS]
  have hf2 : ((Finset.univ.filter (fun m => m ∉ S)).filter (fun m => m = m0)) = {m0} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hm0, rfl⟩
  rw [hf2, Finset.card_singleton, pow_one, mul_one, mul_comm]

/-- A salt row avoids a fixed salt in its first `t` entries with probability at least
`(1 - 1/|Rs|)^t`. -/
lemma prob_row {Rs : Type*} [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] (qS t : ℕ) (r : Rs) :
    (1 - 1 / Fintype.card Rs : ℝ) ^ t ≤
      prob (fun row : Fin qS → Rs => ∀ k : Fin qS, k.val < t → row k ≠ r) := by
  classical
  have hR : (0 : ℝ) < Fintype.card Rs := by exact_mod_cast Fintype.card_pos
  let T : Fin qS → Finset Rs := fun k => if k.val < t then Finset.univ.erase r else Finset.univ
  have hset : Finset.univ.filter (fun row : Fin qS → Rs => ∀ k : Fin qS, k.val < t → row k ≠ r)
      = Fintype.piFinset T := by
    ext row
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro h k; by_cases hk : k.val < t <;> simp [hk, h k]
    · intro h k hk; simpa [hk] using h k
  rw [prob_eq_card_div, hset, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hb : (0 : ℝ) ≤ 1 - 1 / Fintype.card Rs := by
    rw [sub_nonneg, div_le_one hR]; exact_mod_cast Fintype.card_pos
  have hcard : ∀ k : Fin qS, ((T k).card : ℝ) / Fintype.card Rs =
      if k.val < t then (1 - 1 / (Fintype.card Rs : ℝ)) else (1 : ℝ) := by
    intro k
    by_cases hk : k.val < t
    · simp only [T, hk, if_true, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      rw [Nat.cast_sub Fintype.card_pos]; field_simp; ring
    · simp only [T, hk, if_false, Finset.card_univ]; field_simp
  rw [Finset.prod_congr rfl (fun k _ => hcard k), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  apply pow_le_pow_of_le_one hb
    (by linarith [show (0:ℝ) ≤ 1 / (Fintype.card Rs : ℝ) by positivity])
  calc (Finset.univ.filter (fun k : Fin qS => k.val < t)).card
      ≤ (Finset.range t).card := by
        apply Finset.card_le_card_of_injOn (fun k => k.val)
        · intro k hk; simpa using hk
        · intro a _ b _ h; exact Fin.ext h
    _ = t := Finset.card_range t

/-- Resampling one coordinate of a function-valued coin. -/
lemma sum_resample {M Y Z : Type*} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (m0 : M) (E : (M → Y) → Prop) (r : (M → Y) → Z) (P : Z → Y → Prop) (α : ℝ)
    (hinv : ∀ ρ v, E ρ → E (Function.update ρ m0 v) ∧ r (Function.update ρ m0 v) = r ρ)
    (hP : ∀ z, α ≤ prob (P z)) :
    α * prob E ≤ prob (fun ρ => E ρ ∧ P (r ρ) (ρ m0)) := by
  classical
  let e := Equiv.funSplitAt m0 Y
  have hupd : ∀ (v v' : Y) (g : {j // j ≠ m0} → Y),
      e.symm (v, g) = Function.update (e.symm (v', g)) m0 v := by
    intro v v' g; funext j
    by_cases hj : j = m0
    · subst hj; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj, Function.update_of_ne hj]
  have hE : ∀ w : Y × ({j // j ≠ m0} → Y),
      E (e.symm w) ↔ E (e.symm (Classical.arbitrary Y, w.2)) := by
    intro w
    constructor
    · intro h
      rw [hupd _ w.1]; exact (hinv _ _ h).1
    · intro h
      have := (hinv _ w.1 h).1
      rwa [← hupd] at this
  have hr : ∀ w : Y × ({j // j ≠ m0} → Y), E (e.symm w) →
      r (e.symm w) = r (e.symm (Classical.arbitrary Y, w.2)) := by
    intro w h
    have h' := (hE w).1 h
    rw [show e.symm w = e.symm (w.1, w.2) from rfl, hupd w.1 (Classical.arbitrary Y)]
    exact (hinv _ _ h').2
  have h0 : ∀ w : Y × ({j // j ≠ m0} → Y), (e.symm w) m0 = w.1 := by
    intro w; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  rw [← prob_equiv e.symm E, ← prob_equiv e.symm (fun ρ => E ρ ∧ P (r ρ) (ρ m0))]
  -- swap the product so that the free coordinate is second
  let sw := Equiv.prodComm ({j // j ≠ m0} → Y) Y
  rw [← prob_equiv sw (fun w => E (e.symm w)),
    ← prob_equiv sw (fun w => E (e.symm w) ∧ P (r (e.symm w)) ((e.symm w) m0))]
  have := prob_prod_ge (A := {j // j ≠ m0} → Y) (B := Y)
    (fun a => E (e.symm (Classical.arbitrary Y, a)))
    (fun a v => P (r (e.symm (Classical.arbitrary Y, a))) v) α
    (fun a _ => hP _)
  have l1 : prob (fun w => E (e.symm (sw w))) =
      prob (fun w : ({j // j ≠ m0} → Y) × Y => E (e.symm (Classical.arbitrary Y, w.1))) := by
    congr 1; funext w; exact propext (hE (sw w))
  have l2 : prob (fun w => E (e.symm (sw w)) ∧ P (r (e.symm (sw w))) ((e.symm (sw w)) m0)) =
      prob (fun w : ({j // j ≠ m0} → Y) × Y => E (e.symm (Classical.arbitrary Y, w.1)) ∧
        P (r (e.symm (Classical.arbitrary Y, w.1))) w.2) := by
    congr 1; funext w
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hE (sw w)).1 h1, ?_⟩
      have := hr (sw w) h1
      rw [h0, this] at h2; exact h2
    · rintro ⟨h1, h2⟩
      have h1' := (hE (sw w)).2 h1
      refine ⟨h1', ?_⟩
      rw [hr _ h1', h0 (sw w)]; exact h2
  rw [l1, l2, prob_fst (fun a => E (e.symm (Classical.arbitrary Y, a)))]
  exact this

/-! ### from Pfdh -/
section PFDH
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
  [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]

omit [Fintype G] [DecidableEq G] [Fintype M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] in
lemma pf_prefix (f : G ≃* G) (qS : ℕ) (H : M × Rs → G) (ρ : M → Fin qS → Rs) {α : Type}
    (comp : OComp (PFQ M Rs) (PFR G Rs) α) (L0 : List M) :
    L0 <+: (comp.run (pfdhO f qS H ρ) L0).2 := by
  induction comp generalizing L0 with
  | ret a => exact List.prefix_refl _
  | query qq k ih =>
    rcases qq with p | m
    · exact ih _ L0
    · simp only [OComp.run, pfdhO]
      split_ifs with hL
      · exact (List.prefix_append L0 [m]).trans (ih _ _)
      · exact ih _ _

omit [Fintype G] [DecidableEq G] [Fintype M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] in
lemma pf_len (f : G ≃* G) (qS : ℕ) (H : M × Rs → G) (ρ : M → Fin qS → Rs) {α : Type}
    (comp : OComp (PFQ M Rs) (PFR G Rs) α) (L0 : List M) (h : L0.length ≤ qS) :
    (comp.run (pfdhO f qS H ρ) L0).2.length ≤ qS := by
  induction comp generalizing L0 with
  | ret a => exact h
  | query qq k ih =>
    rcases qq with p | m
    · exact ih _ L0 h
    · simp only [OComp.run, pfdhO]
      split_ifs with hL
      · exact ih _ _ (by simp; omega)
      · exact ih _ _ h

omit [Fintype G] [DecidableEq G] [Fintype M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] in
lemma pf_run_rho (f : G ≃* G) (qS : ℕ) (H : M × Rs → G) (ρ ρ' : M → Fin qS → Rs) {α : Type}
    (comp : OComp (PFQ M Rs) (PFR G Rs) α) (L0 : List M)
    (h : ∀ m ∈ (comp.run (pfdhO f qS H ρ) L0).2, ρ m = ρ' m) :
    comp.run (pfdhO f qS H ρ') L0 = comp.run (pfdhO f qS H ρ) L0 := by
  induction comp generalizing L0 with
  | ret a => rfl
  | query qq k ih =>
    rcases qq with p | m
    · exact ih _ L0 h
    · by_cases hL : L0.length < qS
      · have hm : ρ m = ρ' m := by
          apply h
          simp only [OComp.run, pfdhO, dif_pos hL] at h ⊢
          exact (pf_prefix f qS H ρ _ _).subset (by simp)
        simp only [OComp.run, pfdhO, dif_pos hL, pfSalt, ← hm] at h ⊢
        exact ih _ _ h
      · simp only [OComp.run, pfdhO, dif_neg hL] at h ⊢
        exact ih _ _ h

omit [Fintype G] [Fintype M] [Fintype Rs] [Nonempty Rs] in
lemma pf_sim_eq (f : G ≃* G) {N : ℕ} (qS t : ℕ) (y : G) (c : M → Fin N) (s : M × Rs → G)
    (ρ : M → Fin qS → Rs) {α : Type} (comp : OComp (PFQ M Rs) (PFR G Rs) α) (L0 : List M)
    (hgood : ∀ m, t < (comp.run (pfdhO f qS (pfdhSimH f t y c s ρ) ρ) L0).2.count m →
      (c m).val ≠ 0) :
    comp.run (pfdhSimO f qS t y c s ρ) L0 = comp.run (pfdhO f qS (pfdhSimH f t y c s ρ) ρ) L0 := by
  induction comp generalizing L0 with
  | ret a => rfl
  | query qq k ih =>
    rcases qq with p | m
    · exact ih _ L0 hgood
    · by_cases hL : L0.length < qS
      · have hna : ¬ ((c m).val = 0 ∧ t ≤ L0.count m) := by
          rintro ⟨hc, ht⟩
          apply hgood m _ hc
          simp only [OComp.run, pfdhO, dif_pos hL]
          have := (pf_prefix f qS (pfdhSimH f t y c s ρ) ρ
            (k (pfdhO f qS (pfdhSimH f t y c s ρ) ρ L0 (.inr m)).1) (L0 ++ [m])).sublist.count_le m
          simp only [List.count_append, List.count_singleton_self] at this
          simp only [pfdhO, dif_pos hL] at this
          omega
        have hsig : f.symm (pfdhSimH f t y c s ρ (m, pfSalt ρ L0 m hL)) = s (m, pfSalt ρ L0 m hL) := by
          have hcond : ¬ ((c m).val = 0 ∧ listed t ρ m (pfSalt ρ L0 m hL) = false) := by
            rintro ⟨hc, hl⟩
            have hlt : L0.count m < t := by
              by_contra hh; exact hna ⟨hc, by omega⟩
            have : listed t ρ m (pfSalt ρ L0 m hL) = true := by
              unfold listed pfSalt
              exact decide_eq_true ⟨_, hlt, rfl⟩
            rw [this] at hl; exact Bool.noConfusion hl
          simp only [pfdhSimH, if_neg hcond, MulEquiv.symm_apply_apply]
        simp only [OComp.run, pfdhSimO, pfdhO, dif_pos hL, if_neg hna, hsig] at hgood ⊢
        exact ih _ _ hgood
      · simp only [OComp.run, pfdhSimO, pfdhO, dif_neg hL] at hgood ⊢
        exact ih _ _ hgood

/-- The programmed oracle as a bijection of `s`. -/
def pfH (f : G ≃* G) {N qS : ℕ} (t : ℕ) (y : G) (c : M → Fin N) (ρ : M → Fin qS → Rs) :
    (M × Rs → G) ≃ (M × Rs → G) :=
  Equiv.piCongrRight fun p =>
    if (c p.1).val = 0 ∧ listed t ρ p.1 p.2 = false then f.toEquiv.trans (Equiv.mulLeft y)
    else f.toEquiv

omit [Fintype G] [DecidableEq G] [Fintype M] [Fintype Rs] [Nonempty Rs] in
lemma pfH_apply (f : G ≃* G) {N qS : ℕ} (t : ℕ) (y : G) (c : M → Fin N) (ρ : M → Fin qS → Rs)
    (s : M × Rs → G) : pfH f t y c ρ s = pfdhSimH f t y c s ρ := by
  funext p
  unfold pfH pfdhSimH
  by_cases h : (c p.1).val = 0 ∧ listed t ρ p.1 p.2 = false
  · simp [h]
  · simp only [Equiv.piCongrRight_apply, Pi.map_apply, if_neg h]; rfl

lemma heavy_card (L : List M) (t : ℕ) :
    (Finset.univ.filter (fun m => t < L.count m)).card * (t + 1) ≤ L.length := by
  rw [← sum_count_eq_length L]
  calc (Finset.univ.filter (fun m => t < L.count m)).card * (t + 1)
      = ∑ m ∈ Finset.univ.filter (fun m => t < L.count m), (t + 1) := by simp
    _ ≤ ∑ m ∈ Finset.univ.filter (fun m => t < L.count m), L.count m :=
        Finset.sum_le_sum (fun m hm => by simp at hm; omega)
    _ ≤ ∑ m, L.count m := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def pfOut (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G))
    (w : A.Ω × (M × Rs → G) × (M → Fin qS → Rs)) : (M × Rs × G) × List M :=
  (A.comp w.1).run (pfdhO f qS w.2.1 w.2.2) []

omit [Fintype G] [Fintype M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] in
lemma pfdhWins_iff (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) w :
    pfdhWins f qS A w ↔ f (pfOut f qS A w).1.2.2 = w.2.1 ((pfOut f qS A w).1.1,
      (pfOut f qS A w).1.2.1) ∧ (pfOut f qS A w).1.1 ∉ (pfOut f qS A w).2 := Iff.rfl

lemma prob_prod_avg {A B : Type*} [Fintype A] [Fintype B] (E : A → B → Prop) :
    prob (fun w : A × B => E w.1 w.2) = (∑ a, prob (E a)) / Fintype.card A := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, Nat.cast_mul, div_div, mul_comm (Fintype.card A : ℝ)]

lemma prob_partition {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z] (E : Ω → Prop)
    (g : Ω → Z) : prob E = ∑ z, prob (fun w => E w ∧ g w = z) := by
  classical
  simp only [prob_eq_sum]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hE : E w
  · simp [hE]
  · simp [hE]

/-- Step A: the forged message's salt list is independent of the run. -/
lemma pf_salt_bound (f : G ≃* G) (qS t : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    (1 - 1 / Fintype.card Rs : ℝ) ^ t * advPFDH f qS A ≤
      prob (fun w => pfdhWins f qS A w ∧
        listed t w.2.2 (pfOut f qS A w).1.1 (pfOut f qS A w).1.2.1 = false) := by
  classical
  set α := (1 - 1 / Fintype.card Rs : ℝ) ^ t
  have hα : 0 ≤ α := by
    have hR : (0 : ℝ) < Fintype.card Rs := by exact_mod_cast Fintype.card_pos
    apply pow_nonneg
    rw [sub_nonneg, div_le_one hR]; exact_mod_cast Fintype.card_pos
  let e := (Equiv.prodAssoc A.Ω (M × Rs → G) (M → Fin qS → Rs))
  unfold advPFDH
  rw [← prob_equiv e, ← prob_equiv e (fun w => pfdhWins f qS A w ∧ _)]
  rw [prob_prod_avg (fun a ρ => pfdhWins f qS A (e (a, ρ))),
    prob_prod_avg (fun a ρ => pfdhWins f qS A (e (a, ρ)) ∧
      listed t (e (a, ρ)).2.2 (pfOut f qS A (e (a, ρ))).1.1 (pfOut f qS A (e (a, ρ))).1.2.1 = false)]
  rw [mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  rintro ⟨ω, H⟩ _
  rw [prob_partition _ (fun ρ => (pfOut f qS A (e ((ω, H), ρ))).1.1),
    prob_partition (fun ρ => pfdhWins f qS A (e ((ω, H), ρ)) ∧ _)
      (fun ρ => (pfOut f qS A (e ((ω, H), ρ))).1.1), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m0 _
  have := sum_resample m0 (fun ρ => pfdhWins f qS A (e ((ω, H), ρ)) ∧
      (pfOut f qS A (e ((ω, H), ρ))).1.1 = m0)
    (fun ρ => (pfOut f qS A (e ((ω, H), ρ))).1.2.1)
    (fun r row => ∀ k : Fin qS, k.val < t → row k ≠ r) α ?_ (fun z => prob_row qS t z)
  · refine this.trans (prob_mono ?_)
    rintro ρ ⟨⟨hw, hm⟩, hP⟩
    refine ⟨⟨hw, ?_⟩, hm⟩
    simp only [listed, decide_eq_false_iff_not, not_exists, not_and]
    show ∀ k : Fin qS, k.val < t → ¬ ρ (pfOut f qS A (e ((ω, H), ρ))).1.1 k = _
    rw [hm]; exact hP
  · rintro ρ v ⟨hw, hm⟩
    have hrun : pfOut f qS A (e ((ω, H), Function.update ρ m0 v)) = pfOut f qS A (e ((ω, H), ρ)) := by
      apply pf_run_rho
      intro m hmL
      have hne : m ≠ m0 := by
        rintro rfl; exact ((pfdhWins_iff f qS A _).1 hw).2 (hm ▸ hmL)
      exact (Function.update_of_ne hne _ _).symm
    refine ⟨⟨?_, by rw [hrun]; exact hm⟩, by rw [hrun]⟩
    rw [pfdhWins_iff] at hw ⊢
    rw [hrun]; exact hw

theorem pfdh_tight' (f : G ≃* G) (qS t N : ℕ) [NeZero N]
    (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    (1 / N : ℝ) * (1 - 1 / N) ^ (qS / (t + 1)) * (1 - 1 / Fintype.card Rs) ^ t *
        advPFDH f qS A ≤ advOW f (pfdhRed f qS t N A) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hb : (0 : ℝ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hb1 : (1 : ℝ) - 1 / N ≤ 1 := by linarith [show (0:ℝ) ≤ 1 / (N:ℝ) by positivity]
  set αc : ℝ := (1 / N : ℝ) * (1 - 1 / N) ^ (qS / (t + 1)) with hαc
  have hαc0 : 0 ≤ αc := by positivity
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pf_salt_bound f qS t A) hαc0).trans ?_
  -- Step B
  let Hv : List M → Finset M := fun L => Finset.univ.filter (fun m => t < L.count m)
  let e : (A.Ω × (M → Fin N) × (M × Rs → G) × (M → Fin qS → Rs)) × G ≃
      (A.Ω × (M × Rs → G) × (M → Fin qS → Rs)) × ((M → Fin N) × G) :=
    { toFun := fun w => ((w.1.1, pfH f t (f w.2) w.1.2.1 w.1.2.2.2 w.1.2.2.1, w.1.2.2.2),
        (w.1.2.1, w.2))
      invFun := fun w => ((w.1.1, w.2.1, (pfH f t (f w.2.2) w.2.1 w.1.2.2).symm w.1.2.1, w.1.2.2),
        w.2.2)
      left_inv := by intro w; simp
      right_inv := by intro w; simp }
  have step := prob_prod_ge
    (fun a : A.Ω × (M × Rs → G) × (M → Fin qS → Rs) => pfdhWins f qS A a ∧
      listed t a.2.2 (pfOut f qS A a).1.1 (pfOut f qS A a).1.2.1 = false)
    (fun a (b : (M → Fin N) × G) => (∀ m ∈ Hv (pfOut f qS A a).2, (b.1 m).val ≠ 0) ∧
      (b.1 (pfOut f qS A a).1.1).val = 0) αc ?_
  · refine step.trans ?_
    rw [← prob_equiv e]
    unfold advOW
    apply prob_mono
    rintro ⟨⟨ω, c, s, ρ⟩, x⟩ ⟨⟨hw, hl⟩, hgood, hc⟩
    simp only [e, Equiv.coe_fn_mk, pfH_apply] at hw hl hgood hc
    -- the simulated run equals the real run
    have hsim := pf_sim_eq f qS t (f x) c s ρ (A.comp ω) []
      (fun m hm => hgood m (by simp [Hv, pfOut]; exact hm))
    show (pfdhRed f qS t N A).run (ω, c, s, ρ) (f x) = x
    simp only [pfdhRed]
    rw [hsim]
    have h1 := ((pfdhWins_iff f qS A _).1 hw).1
    change f (pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.2.2 = pfdhSimH f t (f x) c s ρ _ at h1
    change (pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.2.2 *
      (s ((pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.1,
        (pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.2.1))⁻¹ = x
    have h2 : pfdhSimH f t (f x) c s ρ ((pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.1,
        (pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.2.1) =
        f x * f (s ((pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.1,
        (pfOut f qS A (ω, pfdhSimH f t (f x) c s ρ, ρ)).1.2.1)) := if_pos ⟨hc, hl⟩
    rw [h2] at h1
    apply f.injective
    rw [map_mul, map_inv, h1]
    group
  · intro a ha
    rw [prob_fst (fun c : M → Fin N => (∀ m ∈ Hv (pfOut f qS A a).2, (c m).val ≠ 0) ∧
      (c (pfOut f qS A a).1.1).val = 0)]
    have hm0 : (pfOut f qS A a).1.1 ∉ Hv (pfOut f qS A a).2 := by
      simp only [Hv, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [List.count_eq_zero_of_not_mem ((pfdhWins_iff f qS A a).1 ha.1).2]
      exact Nat.zero_le _
    rw [prob_typed _ _ hm0, hαc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one hb hb1
    have hc := heavy_card (pfOut f qS A a).2 t
    have hl := pf_len f qS a.2.1 a.2.2 (A.comp a.1) [] (by simp)
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos t)]
    exact hc.trans hl

end PFDH

/-! ### from Cor -/
lemma prob_nonneg' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma exp_neg_one_le_pow (k : ℕ) (hk : 1 ≤ k) :
    Real.exp (-1) ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.exp_le_one_iff]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 - 1 / ((m + 1 : ℕ) : ℝ)) = 1 / (1 + 1 / (m : ℝ)) := by
    push_cast; field_simp; ring
  rw [h1, div_pow, one_pow]
  have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / m)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  rw [Real.exp_neg]
  exact one_div_le_one_div_of_le (by positivity) h2 |>.trans_eq' (by simp)

theorem pfdh_cor_of_tight {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G))
    (tight : ∀ (t N : ℕ) [NeZero N],
      (1 / N : ℝ) * (1 - 1 / N) ^ (qS / (t + 1)) * (1 - 1 / Fintype.card Rs) ^ t *
        advPFDH f qS A ≤ advOW f (pfdhRed f qS t N A)) :
    advPFDH f qS A ≤ Real.exp 2 * (1 + (qS : ℝ) / Fintype.card Rs) *
      advOW f (pfdhRed f qS (Fintype.card Rs - 1) (qS / Fintype.card Rs + 1) A) := by
  set n := Fintype.card Rs with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  set N := qS / n + 1 with hN
  have h := tight (n - 1) N
  have ht : qS / (n - 1 + 1) = N - 1 := by rw [Nat.sub_add_cancel hn1, hN, Nat.add_sub_cancel]
  rw [ht] at h
  have hNpos : (0 : ℝ) < N := by positivity
  have e1 := exp_neg_one_le_pow N (Nat.le_add_left 1 _)
  have e2 := exp_neg_one_le_pow n hn1
  have hadv : 0 ≤ advPFDH f qS A := prob_nonneg' _
  have how : 0 ≤ advOW f (pfdhRed f qS (n - 1) N A) := prob_nonneg' _
  have hc : Real.exp (-1) * Real.exp (-1) / N * advPFDH f qS A ≤
      (1 / N : ℝ) * (1 - 1 / N) ^ (N - 1) * (1 - 1 / n) ^ (n - 1) * advPFDH f qS A := by
    apply mul_le_mul_of_nonneg_right _ hadv
    rw [div_eq_mul_one_div, mul_comm (Real.exp (-1) * Real.exp (-1)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul e1 e2 (Real.exp_pos _).le (by
      have : (0:ℝ) ≤ 1 - 1 / (N:ℝ) := by
        rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ N)
      positivity)
  have hNle : (N : ℝ) ≤ 1 + (qS : ℝ) / n := by
    rw [hN]; push_cast
    linarith [Nat.cast_div_le (m := qS) (n := n) (α := ℝ)]
  have key : advPFDH f qS A ≤ Real.exp 2 * N * advOW f (pfdhRed f qS (n - 1) N A) := by
    have := hc.trans h
    rw [← Real.exp_add] at this
    have h2 : Real.exp (-1 + -1) = (Real.exp 2)⁻¹ := by rw [← Real.exp_neg]; norm_num
    rw [h2] at this
    have hp : 0 < Real.exp 2 * N := by positivity
    calc advPFDH f qS A = (Real.exp 2 * N) * ((Real.exp 2)⁻¹ / N * advPFDH f qS A) := by
          field_simp
      _ ≤ (Real.exp 2 * N) * advOW f (pfdhRed f qS (n - 1) N A) := by gcongr
  calc advPFDH f qS A ≤ Real.exp 2 * N * advOW f (pfdhRed f qS (n - 1) N A) := key
    _ ≤ Real.exp 2 * (1 + (qS : ℝ) / n) * advOW f (pfdhRed f qS (n - 1) N A) := by gcongr

/-! ### from PfdhCor -/
theorem pfdh_log_salt' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS : ℕ) (hRs : 2 * qS ≤ Fintype.card Rs)
    (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    advPFDH f qS A ≤ 2 * advOW f (pfdhRed f qS qS 1 A) := by
  have h := pfdh_tight' f qS qS 1 A
  have hdiv : qS / (qS + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self qS)
  rw [hdiv, pow_zero] at h
  have hR : (0 : ℝ) < Fintype.card Rs := by exact_mod_cast Fintype.card_pos
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / Fintype.card Rs : ℝ) ^ qS := by
    have h1 := one_add_mul_le_pow (a := -(1 / (Fintype.card Rs : ℝ))) (by
      have : (1 : ℝ) / Fintype.card Rs ≤ 1 := by
        rw [div_le_one hR]; exact_mod_cast Fintype.card_pos
      linarith) qS
    have h2 : (qS : ℝ) / Fintype.card Rs ≤ 1 / 2 := by
      rw [div_le_iff₀ hR]
      have : (2 * qS : ℝ) ≤ Fintype.card Rs := by exact_mod_cast hRs
      linarith
    rw [← sub_eq_add_neg] at h1
    calc (1 : ℝ) / 2 ≤ 1 - qS / Fintype.card Rs := by linarith
      _ = 1 + qS * -(1 / (Fintype.card Rs : ℝ)) := by ring
      _ ≤ _ := h1
  have hadv : 0 ≤ advPFDH f qS A := prob_nonneg _
  simp only [Nat.cast_one, div_one, sub_self, one_mul, mul_one] at h
  nlinarith

theorem pfdh_cor' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    advPFDH f qS A ≤ Real.exp 2 * (1 + (qS : ℝ) / Fintype.card Rs) *
      advOW f (pfdhRed f qS (Fintype.card Rs - 1) (qS / Fintype.card Rs + 1) A) :=
  pfdh_cor_of_tight f qS A (fun t N _ => pfdh_tight' f qS t N A)

end CityPSS.Sol

open CityPSS CityPSS.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M Rs : Type}
    [Fintype M] [DecidableEq M] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (f : G ≃* G) (qS : ℕ) (A : OAdv (PFQ M Rs) (PFR G Rs) (M × Rs × G)) :
    advPFDH f qS A ≤ Real.exp 2 * (1 + (qS : ℝ) / Fintype.card Rs) *
      advOW f (pfdhRed f qS (Fintype.card Rs - 1) (qS / Fintype.card Rs + 1) A) :=
  pfdh_cor' f qS A
