-- Prove2me | solution 1 for CityPairing.bf_pub_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:57.218828+00:00
-- url     : https://prove2.me/submissions/b7328aba-17e6-45a0-a1f6-7a1725f06121

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

-- ===== Prob =====
namespace CityPairing

open Finset

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  unfold prob
  rw [Finset.filter_true_of_mem (fun w _ => h w), Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β) (E : β → Prop) :
    prob (fun a => E (f a)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr f]
  congr 1
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

lemma prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx : ∀ x : α, (∑ _y : β, if E x then (1:ℝ) else 0) =
      (Fintype.card β : ℝ) * (if E x then 1 else 0) := fun x => by simp
  simp only [hx, Nat.cast_mul]
  rw [← Finset.mul_sum]
  rw [mul_comm (Fintype.card α : ℝ), mul_div_mul_left _ _ hb]

lemma prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) :
    prob (fun w : α × β => E w.2) = prob E := by
  have := prob_equiv (Equiv.prodComm α β) (fun w : β × α => E w.1)
  simp only [Equiv.prodComm_apply, Prod.fst_swap] at this
  rw [this, prob_fst]

lemma prob_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
  rw [div_eq_one_iff_eq this]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro w _; by_cases h : E w <;> simp [h]

lemma prob_prod_eq_avg {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / (Fintype.card α : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ)]

lemma prob_prod_ge {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (W : α → Prop)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, W a → c ≤ prob (fun b => E (a, b))) :
    c * prob W ≤ prob E := by
  classical
  rw [prob_prod_eq_avg, prob_eq_sum, mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases hW : W a
  · simp only [hW, if_true, mul_one]; exact h a hW
  · simp only [hW, if_false, mul_zero]; exact prob_nonneg _

/-- pointwise equality of the inner probabilities. -/
lemma prob_prod_congr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : α × β → Prop) (F : α × γ → Prop)
    (h : ∀ a, prob (fun b => E (a, b)) = prob (fun c => F (a, c))) : prob E = prob F := by
  rw [prob_prod_eq_avg, prob_prod_eq_avg F]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => h a)

lemma prob_pi_forall {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → α → Prop) :
    prob (fun w : ι → α => ∀ i, P i (w i)) = ∏ i, prob (P i) := by
  classical
  have hc : (Finset.univ.filter (fun w : ι → α => ∀ i, P i (w i))).card =
      ∏ i, (Finset.univ.filter (P i)).card := by
    have h1 : (Finset.univ.filter (fun w : ι → α => ∀ i, P i (w i))) =
        Fintype.piFinset (fun i => Finset.univ.filter (P i)) := by
      ext w; simp [Fintype.mem_piFinset]
    rw [h1, Fintype.card_piFinset]
  rw [prob_eq_sum, Finset.sum_boole, Fintype.card_pi]
  simp only [prob_eq_sum, Finset.sum_boole]
  rw [Finset.prod_div_distrib]
  push_cast
  congr 1
  rw [← Nat.cast_prod]
  exact_mod_cast hc

/-- Probability that a coordinate of a uniform `c : M → Fin N` pattern holds. -/
lemma coin_pattern_prob {M : Type} [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (T : Finset M) (m0 : M) (hm0 : m0 ∉ T) :
    prob (fun c : M → Fin N => (∀ m ∈ T, (c m).val ≠ 0) ∧ (c m0).val = 0) =
      (1 / N) * (1 - 1 / N) ^ T.card := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 : prob (fun v : Fin N => v.val = 0) = 1 / N := by
    unfold prob
    rw [Fintype.card_fin]
    congr 1
    norm_cast
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h1 : prob (fun v : Fin N => v.val ≠ 0) = 1 - 1 / N := by
    rw [prob_compl, h0]
  have htrue : prob (fun _ : Fin N => True) = 1 := by
    unfold prob; simp
  rw [prob_congr (F := fun c : M → Fin N => ∀ m, (fun m (v : Fin N) =>
      (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0)) m (c m))]
  · rw [prob_pi_forall (fun m (v : Fin N) => (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0))]
    have hf : ∀ m, prob (fun v : Fin N => (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0)) =
        (if m = m0 then (1 / (N : ℝ)) else if m ∈ T then 1 - 1 / (N : ℝ) else (1 : ℝ)) := by
      intro m
      by_cases hm : m = m0
      · subst hm; simp only [hm0, false_imp_iff, true_and, if_true]; rw [← h0]
        exact prob_congr (fun v => by simp)
      · by_cases hT : m ∈ T
        · simp only [hm, hT, if_false, if_true]; rw [← h1]
          exact prob_congr (fun v => by simp [hm])
        · simp only [hm, hT, if_false]; rw [← htrue]
          exact prob_congr (fun v => by simp [hm, hT])
    simp only [hf]
    rw [Finset.prod_ite, Finset.prod_ite_mem]
    have hs : (Finset.univ.filter (fun m => m = m0)) = {m0} := by ext; simp
    rw [hs, Finset.prod_singleton]
    congr 1
    have : (Finset.univ.filter (fun m => ¬ m = m0)) ∩ T = T := by
      ext m; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun h' => hm0 (h' ▸ h), h⟩
    rw [this, Finset.prod_const]
  · intro c
    constructor
    · rintro ⟨hT, h0⟩ m
      exact ⟨hT m, fun h => h ▸ h0⟩
    · intro h
      exact ⟨fun m hm => (h m).1 hm, (h m0).2 rfl⟩

lemma exp_neg_one_le (q : ℕ) : Real.exp (-1) ≤ (1 - 1 / ((q : ℝ) + 1)) ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : 1 - 1 / ((q : ℝ) + 1) = (1 / (q : ℝ) + 1)⁻¹ := by field_simp; ring
    have h4 : Real.exp (-(1 / (q : ℝ))) ≤ 1 - 1 / ((q : ℝ) + 1) := by
      rw [Real.exp_neg, h1]
      exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
    calc Real.exp (-1) = Real.exp (-(1 / (q : ℝ))) ^ q := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h4 q

/-- The Coron pattern bound: with `N = q + 1` and `|T| ≤ q`, the pattern has probability
at least `1 / (e N)`. -/
lemma coin_pattern_ge {M : Type} [Fintype M] [DecidableEq M] (q : ℕ) (N : ℕ) [NeZero N]
    (hN : N = q + 1) (T : Finset M) (hT : T.card ≤ q) (m0 : M) (hm0 : m0 ∉ T) :
    Real.exp (-1) / N ≤
      prob (fun c : M → Fin N => (∀ m ∈ T, (c m).val ≠ 0) ∧ (c m0).val = 0) := by
  rw [coin_pattern_prob N T m0 hm0]
  have hNr : (N : ℝ) = (q : ℝ) + 1 := by rw [hN]; push_cast; ring
  have hNpos : (0 : ℝ) < N := by rw [hNr]; positivity
  have hle : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hNpos, hNr]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have h0 : (0 : ℝ) ≤ 1 - 1 / N := by linarith
  have h1 : (1 : ℝ) - 1 / N ≤ 1 := by have : (0 : ℝ) < 1 / N := by positivity
                                      linarith
  calc Real.exp (-1) / N = (1 / N) * Real.exp (-1) := by ring
    _ ≤ (1 / N) * (1 - 1 / N) ^ q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hNr]; exact exp_neg_one_le q
    _ ≤ (1 / N) * (1 - 1 / N) ^ T.card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one h0 h1 hT

/-- an event ignoring the last coordinate. -/
lemma prob_drop_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    (Q : α × β → Prop) :
    prob (fun p : α × β × γ => Q (p.1, p.2.1)) = prob Q := by
  rw [← prob_fst (β := γ) Q]
  exact (prob_equiv (Equiv.prodAssoc α β γ).symm (fun w : (α × β) × γ => Q w.1))

/-- resampling a function at one point. -/
lemma prob_update {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty Y] (z : Ω → X) (Q : Ω × (X → Y) → Prop) :
    prob (fun p : Ω × (X → Y) × Y => Q (p.1, Function.update p.2.1 (z p.1) p.2.2)) =
      prob Q := by
  let e : Ω × (X → Y) × Y ≃ Ω × (X → Y) × Y :=
    { toFun := fun p => (p.1, Function.update p.2.1 (z p.1) p.2.2, p.2.1 (z p.1))
      invFun := fun p => (p.1, Function.update p.2.1 (z p.1) p.2.2, p.2.1 (z p.1))
      left_inv := fun p => by
        rcases p with ⟨o, h, a⟩
        simp
      right_inv := fun p => by
        rcases p with ⟨o, h, a⟩
        simp }
  rw [← prob_drop_last (γ := Y) Q]
  exact prob_equiv e (fun p => Q (p.1, p.2.1))

/-- union bound over a guessed index. -/
lemma prob_guess_ge {Ω : Type*} [Fintype Ω] (q : ℕ) [NeZero q] (E : Ω → Prop)
    (F : Ω × Fin q → Prop) (h : ∀ w, E w → ∃ j, F (w, j)) :
    prob E ≤ q * prob F := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have key : (1 / (q : ℝ)) * prob E ≤ prob F := by
    apply prob_prod_ge F E _ (by positivity)
    intro w hw
    obtain ⟨j, hj⟩ := h w hw
    unfold prob
    rw [Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ hq.le
    have : 1 ≤ (Finset.univ.filter (fun b : Fin q => F (w, b))).card :=
      Finset.card_pos.2 ⟨j, by simp [hj]⟩
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_left key hq.le
  rwa [← mul_assoc, mul_one_div_cancel hq.ne', one_mul] at this

/-- partition by the value of a function. -/
lemma prob_partition {Ω Y : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y] (f : Ω → Y)
    (E : Ω → Prop) : prob E = ∑ y, prob (fun w => E w ∧ f w = y) := by
  classical
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases hE : E w
  · simp [hE]
  · simp [hE]

end CityPairing

-- ===== Grp =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]

omit [DecidableEq G] in
lemma BilinGroup.P_ne_zero (B : BilinGroup p G GT) : B.P ≠ 0 := by
  intro h; apply B.nondeg; simp [h]

omit [DecidableEq G] in
lemma BilinGroup.smul_bijective (B : BilinGroup p G GT) :
    Function.Bijective (fun a : ZMod p => a • B.P) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by rw [ZMod.card, B.card_eq]⟩
  intro a b hab
  have h : (a - b) • B.P = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hab
  rcases smul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h B.P_ne_zero

omit [DecidableEq G] in
lemma BilinGroup.exists_smul (B : BilinGroup p G GT) (y : G) : ∃ c : ZMod p, c • B.P = y :=
  B.smul_bijective.2 y

omit [DecidableEq G] in
lemma BilinGroup.e_right_inj (B : BilinGroup p G GT) {y z : G} (h : B.e y B.P = B.e z B.P) :
    y = z := by
  obtain ⟨c, hc⟩ := B.exists_smul (y - z)
  have h2 : c • B.e B.P B.P = 0 := by
    rw [← LinearMap.map_smul₂, hc, map_sub, LinearMap.sub_apply, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · rw [h3, zero_smul] at hc; exact sub_eq_zero.1 hc.symm
  · exact absurd h3 B.nondeg

omit [DecidableEq G] in
lemma BilinGroup.e_symm_P (B : BilinGroup p G GT) (v : G) : B.e B.P v = B.e v B.P := by
  obtain ⟨c, rfl⟩ := B.exists_smul v
  simp

omit [DecidableEq G] in
lemma BilinGroup.smul_ePP_inj (B : BilinGroup p G GT) {a b : ZMod p}
    (h : a • B.e B.P B.P = b • B.e B.P B.P) : a = b := by
  have h2 : (a - b) • B.e B.P B.P = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 B.nondeg

/-- the generator bijection as an equivalence. -/
noncomputable def BilinGroup.eP (B : BilinGroup p G GT) : ZMod p ≃ G :=
  Equiv.ofBijective _ B.smul_bijective

omit [DecidableEq G] in
@[simp] lemma BilinGroup.eP_apply (B : BilinGroup p G GT) (a : ZMod p) : B.eP a = a • B.P := rfl

omit [DecidableEq G] in
theorem bls_verify_iff' (B : BilinGroup p G GT) (x : ZMod p) (h σ : G) :
    blsVerify B (x • B.P) h σ ↔ σ = x • h := by
  unfold blsVerify
  constructor
  · intro hv
    apply B.e_right_inj
    rw [hv]; simp
  · rintro rfl; simp

omit [DecidableEq G] in
theorem bf_correct' {W : Type} [AddCommGroup W] (B : BilinGroup p G GT) (H2 : GT → W)
    (s r : ZMod p) (Q : G) (m : W) :
    bfDec B H2 (s • Q) (bfEnc B (s • B.P) Q H2 m r) = m := by
  simp [bfDec, bfEnc, smul_comm r s]

theorem rogue_key' {M : Type} [Fintype M] [DecidableEq M] (B : BilinGroup p G GT)
    (n qS : ℕ) (hn : 1 ≤ n) (m : M) :
    advAgg B false n qS (rogueForger B m) = 1 := by
  have : Nonempty M := ⟨m⟩
  apply prob_true
  rintro ⟨ω, x, H⟩
  simp [aggWins, rogueForger, OComp.run, blsO, aggVerify, hn]

lemma prob_const_inner {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (E : α × β → Prop)
    (t : ℝ) (h : ∀ a, prob (fun b => E (a, b)) = t) : prob E = t := by
  rw [prob_prod_eq_avg]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma prob_eq_point (x : ZMod p) : prob (fun c : ZMod p => x = c) = 1 / (p : ℝ) := by
  classical
  unfold prob
  rw [ZMod.card]
  congr 1
  norm_cast
  rw [Finset.card_eq_one]
  exact ⟨x, by ext v; simp [eq_comm]⟩

theorem ddh_pairing' [DecidableEq GT] (B : BilinGroup p G GT) :
    advDDH B (pairDDH B) = 1 - 1 / (p : ℝ) := by
  have h1 : prob (fun w : (pairDDH B).Ω × ZMod p × ZMod p =>
      (pairDDH B).run w.1 (w.2.1 • B.P, w.2.2 • B.P, (w.2.1 * w.2.2) • B.P) = true) = 1 := by
    apply prob_true
    rintro ⟨ω, a, b⟩
    simp [pairDDH, mul_smul, smul_comm a b]
  have h2 : prob (fun w : (pairDDH B).Ω × ZMod p × ZMod p × ZMod p =>
      (pairDDH B).run w.1 (w.2.1 • B.P, w.2.2.1 • B.P, w.2.2.2 • B.P) = true) = 1 / (p : ℝ) := by
    apply prob_const_inner
    intro ω
    apply prob_const_inner
    intro a
    apply prob_const_inner
    intro b
    rw [← prob_eq_point (a * b)]
    apply prob_congr
    intro c
    simp only [pairDDH, decide_eq_true_eq, map_smul, LinearMap.smul_apply]
    rw [smul_smul, mul_comm b a]
    constructor
    · intro h; exact B.smul_ePP_inj h
    · intro h; rw [h]
  unfold advDDH
  rw [h1, h2, abs_of_nonneg]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
  linarith

theorem bdh_cdh' (B : BilinGroup p G GT) (A : Adv (G × G) G) :
    advCDH B A ≤ advBDH B (bdhOfCdh B A) := by
  let e : A.Ω × ZMod p × ZMod p × ZMod p ≃ (A.Ω × ZMod p × ZMod p) × ZMod p :=
    { toFun := fun w => ((w.1, w.2.1, w.2.2.1), w.2.2.2)
      invFun := fun w => (w.1.1, w.1.2.1, w.1.2.2, w.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : advCDH B A = prob (fun w : A.Ω × ZMod p × ZMod p × ZMod p =>
      A.run w.1 (w.2.1 • B.P, w.2.2.1 • B.P) = (w.2.1 * w.2.2.1) • B.P) := by
    unfold advCDH
    rw [← prob_fst (β := ZMod p)]
    exact (prob_equiv e _).symm
  rw [h1]
  apply prob_mono
  rintro ⟨ω, a, b, c⟩ h
  simp only [bdhOfCdh] at h ⊢
  rw [h]
  simp [smul_smul, mul_comm]

end CityPairing

-- ===== Pub =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
  {W : Type} [AddCommGroup W]

lemma prob_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (E : (α × β) × γ → Prop) :
    prob (fun w : α × β × γ => E ((w.1, w.2.1), w.2.2)) = prob E :=
  prob_equiv (Equiv.prodAssoc α β γ).symm E

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w _
  by_cases hE : E w <;> by_cases hF : F w <;> simp [hE, hF]

/-- sandwich: two events that agree outside a bad event. -/
lemma prob_sandwich {Ω : Type*} [Fintype Ω] (E I Bd : Ω → Prop)
    (h : ∀ w, ¬ Bd w → (E w ↔ I w)) :
    prob (fun w => I w ∧ ¬ Bd w) ≤ prob E ∧
      prob E ≤ prob (fun w => I w ∧ ¬ Bd w) + prob Bd := by
  classical
  constructor
  · exact prob_mono (fun w hw => (h w hw.2).2 hw.1)
  · refine (prob_mono (F := fun w => (I w ∧ ¬ Bd w) ∨ Bd w) (fun w hw => ?_)).trans
      (prob_or_le _ _)
    by_cases hb : Bd w
    · exact Or.inr hb
    · exact Or.inl ⟨(h w hb).1 hw, hb⟩

/-- logging oracle with a challenge pad function `f`. -/
def uO (qH : ℕ) (U : G) (h : GT → W) (f : W × W → W) :
    Bool × List GT → PubQ GT W → (G × W) × (Bool × List GT)
  | (false, L), .inl mm => ((U, f mm), (true, L))
  | (true, L), .inl _ => ((0, 0), (true, L))
  | (s, L), .inr x => if L.length < qH then ((0, h x), (s, L ++ [x])) else ((0, 0), (s, L))

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma pubSimO_eq (qH : ℕ) (Z : G) (V : W) (h : GT → W) :
    pubSimO qH Z V h = uO qH Z h (fun _ => V) := by
  funext s q
  rcases s with ⟨_ | _, L⟩ <;> rcases q with mm | x <;> rfl

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_after {α : Type} (qH : ℕ) (U : G) (h : GT → W) (f f' : W × W → W)
    (c : OComp (PubQ GT W) (G × W) α) (L : List GT) :
    c.run (uO qH U h f) (true, L) = c.run (uO qH U h f') (true, L) := by
  induction c generalizing L with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | x
    · exact ih _ _
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _
      · exact ih _ _

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_chal [Fintype W] {α : Type} (qH : ℕ) (U : G) (h : GT → W) (m : W × W → W)
    (P : α × (Bool × List GT) → Prop)
    (c : OComp (PubQ GT W) (G × W) α) (L : List GT) :
    prob (fun ρ : W => P (c.run (uO qH U h (fun mm => m mm + ρ)) (false, L))) =
      prob (fun V : W => P (c.run (uO qH U h (fun _ => V)) (false, L))) := by
  induction c generalizing L with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | x
    · simp only [OComp.run, uO]
      simp_rw [uO_after qH U h _ (fun _ => (0 : W))]
      exact prob_equiv (Equiv.addLeft (m mm))
        (fun V : W => P ((k (U, V)).run (uO qH U h (fun _ => (0 : W))) (true, L)))
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _
      · exact ih _ _

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_mono {α : Type} (qH : ℕ) (U : G) (h : GT → W) (f : W × W → W)
    (c : OComp (PubQ GT W) (G × W) α) (s : Bool) (L : List GT) (z : GT) (hz : z ∈ L) :
    z ∈ (c.run (uO qH U h f) (s, L)).2.2 := by
  induction c generalizing s L with
  | ret a => exact hz
  | query q k ih =>
    rcases s with _ | _ <;> rcases q with mm | x
    · exact ih _ _ _ hz
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _ (List.mem_append_left _ hz)
      · exact ih _ _ _ hz
    · exact ih _ _ _ hz
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _ (List.mem_append_left _ hz)
      · exact ih _ _ _ hz

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_len {α : Type} (qH : ℕ) (U : G) (h : GT → W) (f : W × W → W)
    (c : OComp (PubQ GT W) (G × W) α) (s : Bool) (L : List GT) (h1 : L.length ≤ qH) :
    (c.run (uO qH U h f) (s, L)).2.2.length ≤ qH := by
  induction c generalizing s L with
  | ret a => exact h1
  | query q k ih =>
    rcases s with _ | _ <;> rcases q with mm | x
    · exact ih _ _ _ h1
    · simp only [OComp.run, uO]
      split_ifs with hv
      · exact ih _ _ _ (by simp; omega)
      · exact ih _ _ _ h1
    · exact ih _ _ _ h1
    · simp only [OComp.run, uO]
      split_ifs with hv
      · exact ih _ _ _ (by simp; omega)
      · exact ih _ _ _ h1

/-- identical until the ideal run queries `D = r • e(Q, Ppub)`. -/
lemma pub_couple [DecidableEq GT] {α : Type} (B : BilinGroup p G GT) (qH : ℕ) (Ppub Q : G)
    (h : GT → W) (r : ZMod p) (b : Bool) (ρ : W) (c : OComp (PubQ GT W) (G × W) α)
    (s : Bool) (L : List GT) :
    (c.run (pubO B qH Ppub Q (Function.update h (r • B.e Q Ppub) ρ) r b) (s, L)).1 =
        (c.run (uO qH (r • B.P) h (fun mm => (if b then mm.2 else mm.1) + ρ)) (s, L)).1 ∨
      r • B.e Q Ppub ∈
        (c.run (uO qH (r • B.P) h (fun mm => (if b then mm.2 else mm.1) + ρ)) (s, L)).2.2 := by
  induction c generalizing s L with
  | ret a => exact Or.inl rfl
  | query q k ih =>
    rcases q with mm | x
    · rcases s with _ | _
      · simp only [OComp.run, pubO, uO, bfEnc, Function.update_self]
        exact ih _ _ _
      · exact ih _ _ _
    · simp only [OComp.run, pubO, uO]
      by_cases hv : L.length < qH
      · simp only [hv, if_true]
        by_cases hX : x = r • B.e Q Ppub
        · subst hX
          exact Or.inr (uO_mono qH _ h _ _ _ _ _
            (List.mem_append_right _ (List.mem_singleton_self _)))
        · rw [Function.update_of_ne hX]
          exact ih _ _ _
      · simp only [hv, if_false]
        exact ih _ _ _

section Main

variable [Fintype GT] [DecidableEq GT] [Fintype W] [DecidableEq W]

abbrev PPre (G : Type) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) :=
  A.Ω × ZMod p × G × ZMod p

/-- ideal run: hash answers by `h`, challenge pad `m_b + ρ`. -/
def iRun (B : BilinGroup p G GT) (qH : ℕ) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) (b : Bool)
    (a : PPre (p := p) G A × (GT → W)) (ρ : W) : Bool × (Bool × List GT) :=
  (A.comp a.1.1 (a.1.2.1 • B.P, a.1.2.2.1)).run
    (uO qH (a.1.2.2.2 • B.P) a.2 (fun mm => (if b then mm.2 else mm.1) + ρ)) (false, [])

/-- the reduction's run. -/
def sRun (B : BilinGroup p G GT) (qH : ℕ) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool)
    (a : PPre (p := p) G A × (GT → W)) (V : W) : Bool × (Bool × List GT) :=
  (A.comp a.1.1 (a.1.2.1 • B.P, a.1.2.2.1)).run
    (uO qH (a.1.2.2.2 • B.P) a.2 (fun _ => V)) (false, [])

lemma pub_ideal_sim (B : BilinGroup p G GT) (qH : ℕ)
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) (b : Bool)
    (P : PPre (p := p) G A × (GT → W) → Bool × (Bool × List GT) → Prop) :
    prob (fun w : PPre (p := p) G A × (GT → W) × W =>
        P (w.1, w.2.1) (iRun B qH A b (w.1, w.2.1) w.2.2)) =
      prob (fun w : PPre (p := p) G A × (GT → W) × W =>
        P (w.1, w.2.1) (sRun B qH A (w.1, w.2.1) w.2.2)) := by
  have h1 := prob_assoc (fun w : (PPre (p := p) G A × (GT → W)) × W =>
    P w.1 (iRun B qH A b w.1 w.2))
  have h2 := prob_assoc (fun w : (PPre (p := p) G A × (GT → W)) × W =>
    P w.1 (sRun B qH A w.1 w.2))
  refine h1.trans (Eq.trans ?_ h2.symm)
  apply prob_prod_congr
  intro a
  exact uO_chal qH (a.1.2.2.2 • B.P) a.2 (fun mm => if b then mm.2 else mm.1) (P a)
    (A.comp a.1.1 (a.1.2.1 • B.P, a.1.2.2.1)) []

theorem bf_pub_cpa' (B : BilinGroup p G GT) (qH : ℕ) [NeZero qH]
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) :
    advPub B qH A ≤ qH * advBDH B (pubRed qH A) := by
  let D : PPre (p := p) G A → GT := fun a => a.2.2.2 • B.e a.2.2.1 (a.2.1 • B.P)
  let Bs : ℝ := prob (fun w : PPre (p := p) G A × (GT → W) × W =>
    D w.1 ∈ (sRun B qH A (w.1, w.2.1) w.2.2).2.2)
  let J : ℝ := prob (fun w : PPre (p := p) G A × (GT → W) × W =>
    (sRun B qH A (w.1, w.2.1) w.2.2).1 = true ∧ ¬ D w.1 ∈ (sRun B qH A (w.1, w.2.1) w.2.2).2.2)
  -- each real game is sandwiched
  have hsand : ∀ b, J ≤ prob (fun w => pubOut B qH A b w = true) ∧
      prob (fun w => pubOut B qH A b w = true) ≤ J + Bs := by
    intro b
    let Q : PPre (p := p) G A × (GT → W) → Prop := fun q =>
      ((A.comp q.1.1 (q.1.2.1 • B.P, q.1.2.2.1)).run
        (pubO B qH (q.1.2.1 • B.P) q.1.2.2.1 q.2 q.1.2.2.2 b) (false, [])).1 = true
    let e : A.Ω × ZMod p × G × ZMod p × (GT → W) ≃ PPre (p := p) G A × (GT → W) :=
      { toFun := fun w => ((w.1, w.2.1, w.2.2.1, w.2.2.2.1), w.2.2.2.2)
        invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hreal : prob (fun w => pubOut B qH A b w = true) =
        prob (fun w : PPre (p := p) G A × (GT → W) × W =>
          Q (w.1, Function.update w.2.1 (D w.1) w.2.2)) :=
      (prob_equiv e Q).trans (prob_update D Q).symm
    rw [hreal]
    have hs := prob_sandwich
      (fun w : PPre (p := p) G A × (GT → W) × W => Q (w.1, Function.update w.2.1 (D w.1) w.2.2))
      (fun w => (iRun B qH A b (w.1, w.2.1) w.2.2).1 = true)
      (fun w => D w.1 ∈ (iRun B qH A b (w.1, w.2.1) w.2.2).2.2)
      (by
        intro w hw
        rcases pub_couple B qH (w.1.2.1 • B.P) w.1.2.2.1 w.2.1 w.1.2.2.2 b w.2.2
          (A.comp w.1.1 (w.1.2.1 • B.P, w.1.2.2.1)) false [] with h | h
        · simp only [Q, iRun, D]
          rw [h]
        · exact absurd h hw)
    have hJ := pub_ideal_sim B qH A b (fun a r => r.1 = true ∧ ¬ D a.1 ∈ r.2.2)
    have hBs := pub_ideal_sim B qH A b (fun a r => D a.1 ∈ r.2.2)
    rw [hJ, hBs] at hs
    exact hs
  -- guessing the query
  have hguess : Bs ≤ qH * advBDH B (pubRed qH A) := by
    let F : (PPre (p := p) G A × (GT → W) × W) × Fin qH → Prop := fun w =>
      ((sRun B qH A (w.1.1, w.1.2.1) w.1.2.2).2.2[w.2.val]?).getD 0 = D w.1.1
    have h1 : Bs ≤ qH * prob F := by
      apply prob_guess_ge qH _ F
      intro w hw
      have hlen := uO_len qH (w.1.2.2.2 • B.P) w.2.1 (fun _ => w.2.2)
        (A.comp w.1.1 (w.1.2.1 • B.P, w.1.2.2.1)) false [] (by simp)
      obtain ⟨n, hn, hZ⟩ := List.getElem_of_mem hw
      refine ⟨⟨n, lt_of_lt_of_le hn hlen⟩, ?_⟩
      simp only [F]
      rw [List.getElem?_eq_getElem hn, hZ]
      rfl
    let e : (PPre (p := p) G A × (GT → W) × W) × Fin qH ≃
        (pubRed qH A).Ω × ZMod p × ZMod p × ZMod p :=
      { toFun := fun w => ((w.1.1.1, w.1.2.1, w.1.2.2, w.2), w.1.1.2.1, B.eP.symm w.1.1.2.2.1,
          w.1.1.2.2.2)
        invFun := fun q => (((q.1.1, q.2.1, B.eP q.2.2.1, q.2.2.2), q.1.2.1, q.1.2.2.1), q.1.2.2.2)
        left_inv := fun w => by
          rcases w with ⟨⟨⟨ω, s, Q, r⟩, h, V⟩, j⟩
          simp only [Equiv.apply_symm_apply]
        right_inv := fun q => by
          rcases q with ⟨⟨ω, h, V, j⟩, a, b, c⟩
          simp only [Equiv.symm_apply_apply] }
    have h2 : prob F = advBDH B (pubRed qH A) := by
      unfold advBDH
      rw [← prob_equiv e]
      apply prob_congr
      rintro ⟨⟨⟨ω, s, Q, r⟩, h, V⟩, j⟩
      have hQ : (B.eP.symm Q) • B.P = Q := B.eP.apply_symm_apply Q
      have hD : r • B.e Q (s • B.P) = (s * B.eP.symm Q * r) • B.e B.P B.P := by
        conv_lhs => rw [← hQ]
        simp only [map_smul, LinearMap.smul_apply, smul_smul]
        congr 1; ring
      change F (((ω, s, Q, r), h, V), j) ↔
        (((A.comp ω (s • B.P, (B.eP.symm Q) • B.P)).run (pubSimO qH (r • B.P) V h)
          (false, [])).2.2[j.val]?).getD 0 = (s * B.eP.symm Q * r) • B.e B.P B.P
      rw [hQ, pubSimO_eq, ← hD]
      rfl
    rw [h2] at h1
    exact h1
  unfold advPub
  have h0 := hsand false
  have h1 := hsand true
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

end Main

end CityPairing

open CityPairing in
/-- Solution for `CityPairing.bf_pub_cpa`. -/
theorem solution {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    [Fintype GT] [DecidableEq GT] {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (B : BilinGroup p G GT) (qH : ℕ) [NeZero qH]
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) :
    advPub B qH A ≤ qH * advBDH B (pubRed qH A) :=
  CityPairing.bf_pub_cpa' B qH A
