-- Prove2me | solution 1 for StationaryBipMatching.cmp_slot_test_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:37:39.328815+00:00
-- url     : https://prove2.me/submissions/f913ccd3-b78a-453c-b718-5b290985d336

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot


open Finset

namespace T1

set_option linter.unusedSectionVars false
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Bernoulli product weight. -/
noncomputable def bprod (π : α → ℝ) (x : α → Bool) : ℝ :=
  ∏ a, (if x a then π a else 1 - π a)

lemma bprod_nonneg (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a ∧ π a ≤ 1) (x : α → Bool) :
    0 ≤ bprod π x := by
  unfold bprod
  apply prod_nonneg
  intro a _
  split_ifs <;> linarith [hπ a]

lemma bprod_sum (π : α → ℝ) : ∑ x, bprod π x = 1 := by
  unfold bprod
  rw [← Fintype.prod_sum (fun a (b : Bool) => if b then π a else 1 - π a)]
  apply prod_eq_one
  intro a _
  simp

/-- Splitting the sum over configurations at coordinate `a`. -/
lemma sum_split (a : α) (F : (α → Bool) → ℝ) :
    ∑ x, F x = ∑ x ∈ univ.filter (fun x => x a = false),
      (F x + F (Function.update x a true)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun x : α → Bool => x a = false)]
  congr 1
  apply sum_nbij' (fun x => Function.update x a false) (fun x => Function.update x a true)
  · intro x hx; simp
  · intro x hx; simp
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false] at hx
    funext b
    by_cases hb : b = a
    · subst hb; simp [hx]
    · simp [Function.update_of_ne hb]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    funext b
    by_cases hb : b = a
    · subst hb; simp [hx]
    · simp [Function.update_of_ne hb]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false] at hx
    rw [Function.update_idem]
    congr 1
    exact (Function.update_eq_self_iff.mpr hx.symm).symm

lemma bprod_split (π : α → ℝ) (a : α) (x : α → Bool) :
    bprod π x = (if x a then π a else 1 - π a) *
      ∏ b ∈ univ.erase a, (if x b then π b else 1 - π b) := by
  unfold bprod
  exact (mul_prod_erase univ (fun b => if x b then π b else 1 - π b) (mem_univ a)).symm

lemma rest_update (π : α → ℝ) (a : α) (x : α → Bool) (v : Bool) :
    ∏ b ∈ univ.erase a, (if Function.update x a v b then π b else 1 - π b) =
      ∏ b ∈ univ.erase a, (if x b then π b else 1 - π b) := by
  apply prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (ne_of_mem_erase hb)]

/-- Expectation under the Bernoulli product. -/
noncomputable def bE (π : α → ℝ) (g : (α → Bool) → ℝ) : ℝ := ∑ x, bprod π x * g x

lemma bE_coord (π : α → ℝ) (a : α) (g : (α → Bool) → ℝ) :
    bE π g = ∑ x ∈ univ.filter (fun x => x a = false),
      (∏ b ∈ univ.erase a, (if x b then π b else 1 - π b)) *
        ((1 - π a) * g x + π a * g (Function.update x a true)) := by
  unfold bE
  rw [sum_split a]
  apply sum_congr rfl
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [bprod_split π a x, bprod_split π a (Function.update x a true), rest_update]
  simp [hx]
  ring

lemma rest_nonneg (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a ∧ π a ≤ 1) (a : α) (x : α → Bool) :
    0 ≤ ∏ b ∈ univ.erase a, (if x b then π b else 1 - π b) := by
  apply prod_nonneg
  intro b _
  split_ifs <;> linarith [hπ b]

lemma rest_congr (π π' : α → ℝ) (a : α) (h : ∀ b, b ≠ a → π b = π' b) (x : α → Bool) :
    ∏ b ∈ univ.erase a, (if x b then π b else 1 - π b) =
      ∏ b ∈ univ.erase a, (if x b then π' b else 1 - π' b) := by
  apply prod_congr rfl
  intro b hb
  rw [h b (ne_of_mem_erase hb)]

lemma bE_mono_coord (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a ∧ π a ≤ 1) (g : (α → Bool) → ℝ)
    (hg : Monotone g) (a : α) (t : ℝ) (ht : π a ≤ t) :
    bE π g ≤ bE (Function.update π a t) g := by
  rw [bE_coord π a, bE_coord (Function.update π a t) a]
  apply sum_le_sum
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [rest_congr (Function.update π a t) π a (fun b hb => Function.update_of_ne hb _ _) x]
  apply mul_le_mul_of_nonneg_left _ (rest_nonneg π hπ a x)
  simp only [Function.update_self]
  have hle : g x ≤ g (Function.update x a true) := by
    apply hg
    intro b
    by_cases hb : b = a
    · subst hb; simp [hx]
    · simp [Function.update_of_ne hb]
  nlinarith

lemma bE_mono (π π' : α → ℝ) (hπ : ∀ a, 0 ≤ π a ∧ π a ≤ 1) (hπ' : ∀ a, 0 ≤ π' a ∧ π' a ≤ 1)
    (hle : ∀ a, π a ≤ π' a) (g : (α → Bool) → ℝ) (hg : Monotone g) : bE π g ≤ bE π' g := by
  have key : ∀ s : Finset α, bE π g ≤ bE (fun b => if b ∈ s then π' b else π b) g := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine ih.trans ?_
      have hmix : ∀ b, 0 ≤ (fun b => if b ∈ s then π' b else π b) b ∧
          (fun b => if b ∈ s then π' b else π b) b ≤ 1 := by
        intro b; dsimp only; split_ifs; exacts [hπ' b, hπ b]
      have := bE_mono_coord _ hmix g hg a (π' a) (by simp [ha, hle a])
      have heq : Function.update (fun b => if b ∈ s then π' b else π b) a (π' a) =
          fun b => if b ∈ insert a s then π' b else π b := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [Function.update_of_ne hb, hb]
      rw [heq] at this
      exact this
  simpa using key univ

lemma bE_nonneg (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a ∧ π a ≤ 1) (g : (α → Bool) → ℝ)
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ bE π g :=
  sum_nonneg fun x _ => mul_nonneg (bprod_nonneg π hπ x) (hg x)

lemma bE_le (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a ∧ π a ≤ 1) (g : (α → Bool) → ℝ) (c : ℝ)
    (hg : ∀ x, g x ≤ c) : bE π g ≤ c := by
  unfold bE
  calc ∑ x, bprod π x * g x ≤ ∑ x, bprod π x * c :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (bprod_nonneg π hπ x)
    _ = c := by rw [← sum_mul, bprod_sum, one_mul]

/-! ### Weierstrass product inequality -/

lemma one_sub_sum_le_prod (s : Finset α) (q : α → ℝ) (hq : ∀ a, 0 ≤ q a ∧ q a ≤ 1) :
    1 - ∑ a ∈ s, q a ≤ ∏ a ∈ s, (1 - q a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h0 : 0 ≤ ∑ b ∈ s, q b := sum_nonneg fun b _ => (hq b).1
    have h1 : 0 ≤ 1 - q a := by linarith [hq a]
    nlinarith [hq a, mul_le_mul_of_nonneg_left ih h1]

lemma prod_le_one' (s : Finset α) (q : α → ℝ) (hq : ∀ a, 0 ≤ q a ∧ q a ≤ 1) :
    ∏ a ∈ s, (1 - q a) ≤ 1 :=
  prod_le_one (fun a _ => by linarith [hq a]) (fun a _ => by linarith [hq a])

/-! ### The single-flip expansion -/

/-- Flip coordinate `a`. -/
def flipAt (σ : α → Bool) (a : α) : α → Bool := Function.update σ a (!σ a)

/-- Weight of a transition from `σ` with flip probabilities `q`. -/
noncomputable def kw (σ : α → Bool) (q : α → ℝ) (x : α → Bool) : ℝ :=
  ∏ a, (if x a = σ a then 1 - q a else q a)

lemma kw_eq_bprod (σ : α → Bool) (q : α → ℝ) (x : α → Bool) :
    kw σ q x = bprod (fun a => if σ a then 1 - q a else q a) x := by
  unfold kw bprod
  apply prod_congr rfl
  intro a _
  cases hx : x a <;> cases hs : σ a <;> simp [hx, hs]

lemma kw_self (σ : α → Bool) (q : α → ℝ) : kw σ q σ = ∏ a, (1 - q a) := by
  unfold kw; simp

lemma kw_flip (σ : α → Bool) (q : α → ℝ) (a : α) :
    kw σ q (flipAt σ a) = q a * ∏ b ∈ univ.erase a, (1 - q b) := by
  unfold kw flipAt
  rw [← mul_prod_erase univ (fun b => if Function.update σ a (!σ a) b = σ b then 1 - q b else q b)
    (mem_univ a)]
  congr 1
  · simp
  · apply prod_congr rfl
    intro b hb
    rw [Function.update_of_ne (ne_of_mem_erase hb)]
    simp

lemma flipAt_injective (σ : α → Bool) : Function.Injective (flipAt σ) := by
  intro a b hab
  by_contra hne
  have := congrFun hab a
  simp [flipAt, Function.update_of_ne hne] at this

lemma flipAt_ne (σ : α → Bool) (a : α) : flipAt σ a ≠ σ := by
  intro h
  have := congrFun h a
  simp [flipAt] at this

lemma kw_sum (σ : α → Bool) (q : α → ℝ) : ∑ x, kw σ q x = 1 := by
  simp_rw [kw_eq_bprod]; exact bprod_sum _

lemma kw_nonneg (σ : α → Bool) (q : α → ℝ) (hq : ∀ a, 0 ≤ q a ∧ q a ≤ 1) (x : α → Bool) :
    0 ≤ kw σ q x := by
  unfold kw
  apply prod_nonneg
  intro a _
  split_ifs <;> linarith [hq a]

/-- The single-flip expansion with a quadratic error. -/
theorem kw_expand (σ : α → Bool) (q : α → ℝ) (hq : ∀ a, 0 ≤ q a ∧ q a ≤ 1)
    (g : (α → Bool) → ℝ) (B : ℝ) (hB : ∀ x, |g x| ≤ B) :
    ∑ x, kw σ q x * g x - g σ ≤
      ∑ a, q a * (g (flipAt σ a) - g σ) + 4 * B * (∑ a, q a) ^ 2 := by
  set Q := ∑ a, q a with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun a _ => (hq a).1
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB σ)
  have hdiff : ∀ x, g x - g σ ≤ 2 * B := by
    intro x; have := hB x; have := hB σ
    rw [abs_le] at *; linarith
  have hdiff' : ∀ x, |g x - g σ| ≤ 2 * B := by
    intro x; have h1 := hB x; have h2 := hB σ
    rw [abs_le] at *; constructor <;> linarith
  -- rewrite as a sum of differences
  have e1 : ∑ x, kw σ q x * g x - g σ = ∑ x, kw σ q x * (g x - g σ) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, kw_sum, one_mul]
  rw [e1]
  set T := univ.image (flipAt σ) with hT
  rw [← sum_add_sum_compl T]
  have hTsum : ∑ x ∈ T, kw σ q x * (g x - g σ) =
      ∑ a, kw σ q (flipAt σ a) * (g (flipAt σ a) - g σ) := by
    rw [hT, sum_image (fun a _ b _ h => flipAt_injective σ h)]
  have hTk : ∑ x ∈ T, kw σ q x = ∑ a, kw σ q (flipAt σ a) := by
    rw [hT, sum_image (fun a _ b _ h => flipAt_injective σ h)]
  -- single flips
  have hsingle : ∀ a, kw σ q (flipAt σ a) * (g (flipAt σ a) - g σ) ≤
      q a * (g (flipAt σ a) - g σ) + q a * Q * (2 * B) := by
    intro a
    rw [kw_flip]
    have hp1 := prod_le_one' (univ.erase a) q hq
    have hp0 := one_sub_sum_le_prod (univ.erase a) q hq
    have hsub : ∑ b ∈ univ.erase a, q b ≤ Q :=
      sum_le_sum_of_subset_of_nonneg (erase_subset a univ) (fun b _ _ => (hq b).1)
    set P := ∏ b ∈ univ.erase a, (1 - q b)
    have habs : |q a * P - q a| ≤ q a * Q := by
      rw [show q a * P - q a = q a * (P - 1) by ring, abs_mul, abs_of_nonneg (hq a).1]
      apply mul_le_mul_of_nonneg_left _ (hq a).1
      rw [abs_le]; constructor <;> linarith
    have := abs_mul (q a * P - q a) (g (flipAt σ a) - g σ)
    have h2 : |(q a * P - q a) * (g (flipAt σ a) - g σ)| ≤ q a * Q * (2 * B) := by
      rw [this]
      exact mul_le_mul habs (hdiff' _) (abs_nonneg _) (by have := (hq a).1; positivity)
    have h3 := (abs_le.mp h2).2
    nlinarith
  have hpart1 : ∑ x ∈ T, kw σ q x * (g x - g σ) ≤
      ∑ a, q a * (g (flipAt σ a) - g σ) + Q * Q * (2 * B) := by
    rw [hTsum]
    calc ∑ a, kw σ q (flipAt σ a) * (g (flipAt σ a) - g σ)
        ≤ ∑ a, (q a * (g (flipAt σ a) - g σ) + q a * Q * (2 * B)) := sum_le_sum fun a _ => hsingle a
      _ = ∑ a, q a * (g (flipAt σ a) - g σ) + Q * Q * (2 * B) := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  -- the rest
  have hσT : σ ∈ Tᶜ := by
    rw [mem_compl, hT, mem_image]
    rintro ⟨a, _, ha⟩; exact flipAt_ne σ a ha
  have hrest : ∑ x ∈ Tᶜ, kw σ q x * (g x - g σ) ≤ (∑ x ∈ Tᶜ.erase σ, kw σ q x) * (2 * B) := by
    rw [← add_sum_erase _ _ hσT, sub_self, mul_zero, zero_add, sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdiff x) (kw_nonneg σ q hq x)
  have hmass : ∑ x ∈ Tᶜ.erase σ, kw σ q x ≤ Q * Q := by
    have htot : ∑ x ∈ T, kw σ q x + (kw σ q σ + ∑ x ∈ Tᶜ.erase σ, kw σ q x) = 1 := by
      rw [add_sum_erase _ _ hσT, sum_add_sum_compl, kw_sum]
    rw [hTk, kw_self] at htot
    have hself := one_sub_sum_le_prod univ q hq
    have hfl : ∀ a, q a * (1 - Q) ≤ kw σ q (flipAt σ a) := by
      intro a
      rw [kw_flip]
      have hp0 := one_sub_sum_le_prod (univ.erase a) q hq
      have hsub : ∑ b ∈ univ.erase a, q b ≤ Q :=
        sum_le_sum_of_subset_of_nonneg (erase_subset a univ) (fun b _ _ => (hq b).1)
      exact mul_le_mul_of_nonneg_left (by linarith) (hq a).1
    have hfs : Q * (1 - Q) ≤ ∑ a, kw σ q (flipAt σ a) := by
      rw [hQ, sum_mul]; exact sum_le_sum fun a _ => hfl a
    rw [← hQ] at hself
    nlinarith
  have : (∑ x ∈ Tᶜ.erase σ, kw σ q x) * (2 * B) ≤ Q * Q * (2 * B) :=
    mul_le_mul_of_nonneg_right hmass (by positivity)
  nlinarith

end T1


open Finset StationaryBipMatching
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace T1

variable {m k : ℕ}

/-- Slot index type: `TOP` slots on the left, `BOT` slots on the right. -/
abbrev SA (m L : ℕ) := (Fin m × Fin L) ⊕ (Fin m × Fin L)

def toA {L : ℕ} (σ : SlotCfg m L) : SA m L → Bool :=
  Sum.elim (fun p => σ.1 p.1 p.2) (fun p => σ.2 p.1 p.2)

def ofA {L : ℕ} (x : SA m L → Bool) : SlotCfg m L :=
  (fun i l => x (Sum.inl (i, l)), fun i l => x (Sum.inr (i, l)))

lemma ofA_toA {L : ℕ} (σ : SlotCfg m L) : ofA (toA σ) = σ := rfl

lemma toA_ofA {L : ℕ} (x : SA m L → Bool) : toA (ofA x) = x := by
  funext a; rcases a with ⟨i, l⟩ | ⟨i, l⟩ <;> rfl

def eA {L : ℕ} : SlotCfg m L ≃ (SA m L → Bool) where
  toFun := toA
  invFun := ofA
  left_inv := ofA_toA
  right_inv := toA_ofA

lemma ofA_mono {L : ℕ} : Monotone (ofA : (SA m L → Bool) → SlotCfg m L) := by
  intro x y hxy
  refine ⟨fun i l => hxy _, fun i l => hxy _⟩

lemma toA_mono {L : ℕ} : Monotone (toA : SlotCfg m L → (SA m L → Bool)) := by
  intro σ τ h a
  rcases a with ⟨i, l⟩ | ⟨i, l⟩
  · exact h.1 i l
  · exact h.2 i l

lemma flipProb_eq (p q : ℝ) (b b' : Bool) :
    flipProb p q b b' = if b' = b then 1 - (if b then q else p) else (if b then q else p) := by
  cases b <;> cases b' <;> simp [flipProb]

variable (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)

/-- Flip probabilities of the slots. -/
noncomputable def qA (σ : SlotCfg m L) : SA m L → ℝ :=
  Sum.elim (fun p => if σ.1 p.1 p.2 then h * cmpNu mu gam E p.1 else h * lam p.1 / (2 * L))
    (fun p => if σ.2 p.1 p.2 then h * (mu p.1 + cmpDepl gam E (slotCount σ.1) p.1)
      else h * lam p.1 / (2 * L))

lemma slotStep_eq (g : SlotCfg m L → ℝ) (σ : SlotCfg m L) :
    slotStep lam mu gam E L h g σ = ∑ x, kw (toA σ) (qA lam mu gam E L h σ) x * g (ofA x) := by
  unfold slotStep
  rw [← Equiv.sum_comp eA.symm]
  apply sum_congr rfl
  intro x _
  congr 1
  change topKernel lam mu gam E L h σ.1 (ofA x).1 * botKernel lam mu gam E L h σ.1 σ.2 (ofA x).2 = _
  unfold kw topKernel botKernel
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · apply prod_congr rfl; intro i _; apply prod_congr rfl; intro l _
    rw [flipProb_eq]; simp only [ofA, toA, qA, Sum.elim_inl]
    exact if_congr Iff.rfl rfl rfl
  · apply prod_congr rfl; intro i _; apply prod_congr rfl; intro l _
    rw [flipProb_eq]; simp only [ofA, toA, qA, Sum.elim_inr]
    exact if_congr Iff.rfl rfl rfl

/-! ### Elementary facts on the rates -/

lemma cmpTE_le (t : Fin m → ℕ) (j : Fin k) : 0 ≤ cmpTE E t j ∧ cmpTE E t j ≤ 1 := by
  unfold cmpTE; split_ifs <;> norm_num

lemma cmpDepl_nonneg (hgam : ∀ j, 0 < gam j) (t : Fin m → ℕ) (i : Fin m) :
    0 ≤ cmpDepl gam E t i :=
  sum_nonneg fun j _ => mul_nonneg (hgam j).le (cmpTE_le E t j).1

lemma cmpDepl_le (hgam : ∀ j, 0 < gam j) (t : Fin m → ℕ) (i : Fin m) :
    cmpDepl gam E t i ≤ cmpGamma gam E i := by
  unfold cmpDepl cmpGamma
  apply sum_le_sum; intro j _
  have := cmpTE_le E t j
  nlinarith [hgam j]

lemma cmpTE_anti (t t' : Fin m → ℕ) (htt : ∀ i, t i ≤ t' i) (j : Fin k) :
    cmpTE E t' j ≤ cmpTE E t j := by
  unfold cmpTE
  by_cases h1 : ∀ i, E i j → t' i = 0
  · have h2 : ∀ i, E i j → t i = 0 := fun i hi => by have := h1 i hi; have := htt i; omega
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]; split_ifs <;> norm_num

lemma cmpDepl_anti (hgam : ∀ j, 0 < gam j) (t t' : Fin m → ℕ) (htt : ∀ i, t i ≤ t' i)
    (i : Fin m) : cmpDepl gam E t' i ≤ cmpDepl gam E t i := by
  unfold cmpDepl
  apply sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_left (cmpTE_anti E t t' htt j) (hgam j).le

lemma cmpNu_pos (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (i : Fin m) :
    0 < cmpNu mu gam E i := by
  unfold cmpNu cmpGamma
  have : 0 ≤ ∑ j ∈ univ.filter (fun j => E i j), gam j := sum_nonneg fun j _ => (hgam j).le
  linarith [hmu i]

lemma slotCount_mono (x x' : Fin m → Fin L → Bool) (hx : x ≤ x') (i : Fin m) :
    slotCount x i ≤ slotCount x' i := by
  unfold slotCount
  apply card_le_card
  intro l hl
  simp only [mem_filter, mem_univ, true_and] at hl ⊢
  have := hx i l
  rw [hl] at this
  revert this; cases x' i l <;> simp

/-! ### Validity and monotonicity of the step for small `h` -/

structure Small : Prop where
  hL : 1 ≤ L
  hh : 0 ≤ h
  hlam : ∀ i, 0 < lam i
  hmu : ∀ i, 0 < mu i
  hgam : ∀ j, 0 < gam j
  hsm : ∀ i, h * (lam i + cmpNu mu gam E i) ≤ 1

variable {lam mu gam E L h}

lemma lamL_le (hs : Small lam mu gam E L h) (i : Fin m) : h * lam i / (2 * L) ≤ h * lam i := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hs.hL
  have : 0 ≤ h * lam i := mul_nonneg hs.hh (hs.hlam i).le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma lamL_nonneg (hs : Small lam mu gam E L h) (i : Fin m) : 0 ≤ h * lam i / (2 * L) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hs.hL
  have : 0 ≤ h * lam i := mul_nonneg hs.hh (hs.hlam i).le
  positivity

lemma qA_bounds (hs : Small lam mu gam E L h) (σ : SlotCfg m L) (a : SA m L) :
    0 ≤ qA lam mu gam E L h σ a ∧ qA lam mu gam E L h σ a ≤ 1 := by
  have hnu := fun i => cmpNu_pos mu gam E hs.hmu hs.hgam i
  rcases a with ⟨i, l⟩ | ⟨i, l⟩
  · simp only [qA, Sum.elim_inl]
    have h1 := hs.hsm i; have h2 := lamL_le hs i; have h3 := lamL_nonneg hs i
    have := mul_nonneg hs.hh (hs.hlam i).le
    have := mul_nonneg hs.hh (hnu i).le
    split_ifs <;> constructor <;> nlinarith
  · simp only [qA, Sum.elim_inr]
    have h1 := hs.hsm i; have h2 := lamL_le hs i; have h3 := lamL_nonneg hs i
    have hD0 := cmpDepl_nonneg gam E hs.hgam (slotCount σ.1) i
    have hD1 := cmpDepl_le gam E hs.hgam (slotCount σ.1) i
    have hmu := hs.hmu i
    have : h * (mu i + cmpDepl gam E (slotCount σ.1) i) ≤ h * cmpNu mu gam E i := by
      unfold cmpNu; exact mul_le_mul_of_nonneg_left (by linarith) hs.hh
    have := mul_nonneg hs.hh (show 0 ≤ mu i + cmpDepl gam E (slotCount σ.1) i by linarith)
    have := mul_nonneg hs.hh (hs.hlam i).le
    split_ifs <;> constructor <;> nlinarith

/-- The Bernoulli parameters of the step. -/
noncomputable def piA (σ : SlotCfg m L) (a : SA m L) : ℝ :=
  if toA σ a then 1 - qA lam mu gam E L h σ a else qA lam mu gam E L h σ a

lemma slotStep_eq_bE (g : SlotCfg m L → ℝ) (σ : SlotCfg m L) :
    slotStep lam mu gam E L h g σ = bE (piA (lam := lam) (mu := mu) (gam := gam) (E := E) (L := L) (h := h) σ)
      (g ∘ ofA) := by
  rw [slotStep_eq]
  unfold bE
  apply sum_congr rfl
  intro x _
  rw [kw_eq_bprod]; rfl

lemma piA_bounds (hs : Small lam mu gam E L h) (σ : SlotCfg m L) (a : SA m L) :
    0 ≤ piA (lam := lam) (mu := mu) (gam := gam) (E := E) (L := L) (h := h) σ a ∧
      piA (lam := lam) (mu := mu) (gam := gam) (E := E) (L := L) (h := h) σ a ≤ 1 := by
  have := qA_bounds hs σ a
  unfold piA; split_ifs <;> constructor <;> linarith

lemma bool_le_cases {b c : Bool} (h : b ≤ c) : b = c ∨ (b = false ∧ c = true) := by
  cases b <;> cases c <;> simp_all
  exact absurd h (by decide)

lemma piA_mono (hs : Small lam mu gam E L h) (σ τ : SlotCfg m L) (hst : σ ≤ τ) (a : SA m L) :
    piA (lam := lam) (mu := mu) (gam := gam) (E := E) (L := L) (h := h) σ a ≤
      piA (lam := lam) (mu := mu) (gam := gam) (E := E) (L := L) (h := h) τ a := by
  have hnu := fun i => cmpNu_pos mu gam E hs.hmu hs.hgam i
  rcases a with ⟨i, l⟩ | ⟨i, l⟩
  · simp only [piA, qA, toA, Sum.elim_inl]
    have h1 := hs.hsm i; have h2 := lamL_le hs i; have h3 := lamL_nonneg hs i
    rcases bool_le_cases (hst.1 i l) with he | ⟨hb, hc⟩
    · rw [he]
    · rw [hb, hc]; simp only [Bool.false_eq_true, if_false, if_true]; nlinarith
  · simp only [piA, qA, toA, Sum.elim_inr]
    have h1 := hs.hsm i; have h2 := lamL_le hs i; have h3 := lamL_nonneg hs i
    have hcnt : ∀ i', slotCount σ.1 i' ≤ slotCount τ.1 i' :=
      slotCount_mono L σ.1 τ.1 hst.1
    have hanti := cmpDepl_anti gam E hs.hgam _ _ hcnt i
    have hD1 := cmpDepl_le gam E hs.hgam (slotCount τ.1) i
    have hnu' : cmpNu mu gam E i = mu i + cmpGamma gam E i := rfl
    have hhD : h * cmpDepl gam E (slotCount τ.1) i ≤ h * cmpDepl gam E (slotCount σ.1) i :=
      mul_le_mul_of_nonneg_left hanti hs.hh
    have hhG : h * cmpDepl gam E (slotCount τ.1) i ≤ h * cmpGamma gam E i :=
      mul_le_mul_of_nonneg_left hD1 hs.hh
    rcases bool_le_cases (hst.2 i l) with he | ⟨hb, hc⟩
    · rw [he]
      cases τ.2 i l
      · simp
      · simp only [if_true]; nlinarith
    · rw [hb, hc]; simp only [Bool.false_eq_true, if_false, if_true]
      have e1 : h * (mu i + cmpDepl gam E (slotCount τ.1) i) =
          h * mu i + h * cmpDepl gam E (slotCount τ.1) i := by ring
      have e2 : h * (lam i + cmpNu mu gam E i) = h * lam i + h * mu i + h * cmpGamma gam E i := by
        rw [hnu']; ring
      linarith

theorem slotStep_mono (hs : Small lam mu gam E L h) (g : SlotCfg m L → ℝ) (hg : Monotone g) :
    Monotone (slotStep lam mu gam E L h g) := by
  intro σ τ hst
  rw [slotStep_eq_bE, slotStep_eq_bE]
  exact bE_mono _ _ (piA_bounds hs σ) (piA_bounds hs τ) (piA_mono hs σ τ hst) _
    (hg.comp ofA_mono)

theorem slotStep_nonneg (hs : Small lam mu gam E L h) (g : SlotCfg m L → ℝ) (hg : ∀ σ, 0 ≤ g σ)
    (σ : SlotCfg m L) : 0 ≤ slotStep lam mu gam E L h g σ := by
  rw [slotStep_eq_bE]; exact bE_nonneg _ (piA_bounds hs σ) _ (fun x => hg _)

theorem slotStep_le (hs : Small lam mu gam E L h) (g : SlotCfg m L → ℝ) (c : ℝ)
    (hg : ∀ σ, g σ ≤ c) (σ : SlotCfg m L) : slotStep lam mu gam E L h g σ ≤ c := by
  rw [slotStep_eq_bE]; exact bE_le _ (piA_bounds hs σ) _ c (fun x => hg _)

/-! ### Linearity -/

variable (lam mu gam E L h)

theorem slotStep_smul_sum (c : ℝ) (s : Finset ℕ) (g : ℕ → SlotCfg m L → ℝ) (σ : SlotCfg m L) :
    slotStep lam mu gam E L h (fun τ => c * ∑ n ∈ s, g n τ) σ =
      c * ∑ n ∈ s, slotStep lam mu gam E L h (g n) σ := by
  unfold slotStep
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro n _
  apply sum_congr rfl; intro τ _
  ring

end T1


open Finset StationaryBipMatching
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace T1

variable {m k : ℕ}

lemma exists_perm {L : ℕ} (p p' : Fin L → Bool)
    (hc : (univ.filter fun l => p l = true).card = (univ.filter fun l => p' l = true).card) :
    ∃ e : Equiv.Perm (Fin L), ∀ l, p (e l) = p' l := by
  have h1 : Fintype.card {l // p' l = true} = Fintype.card {l // p l = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hc]
  have h2 : Fintype.card {l // ¬ p' l = true} = Fintype.card {l // ¬ p l = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let eT := Fintype.equivOfCardEq h1
  let eF := Fintype.equivOfCardEq h2
  refine ⟨(Equiv.sumCompl (fun l => p' l = true)).symm.trans
    ((eT.sumCongr eF).trans (Equiv.sumCompl (fun l => p l = true))), fun l => ?_⟩
  by_cases hl : p' l = true
  · have hs : (Equiv.sumCompl fun l => p' l = true).symm l = Sum.inl ⟨l, hl⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := fun l => p' l = true) (a := l) hl
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    rw [hs, Sum.map_inl, Equiv.sumCompl_apply_inl, hl]
    exact (eT ⟨l, hl⟩).2
  · have hs : (Equiv.sumCompl fun l => p' l = true).symm l = Sum.inr ⟨l, hl⟩ :=
      Equiv.sumCompl_symm_apply_of_neg (p := fun l => p' l = true) (a := l) hl
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    rw [hs, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have := (eF ⟨l, hl⟩).2
    simp only [Bool.not_eq_true] at this hl
    rw [this, hl]

/-- Permuting the slots inside every type. -/
def actP {L : ℕ} (Et Eb : Fin m → Equiv.Perm (Fin L)) (σ : SlotCfg m L) : SlotCfg m L :=
  (fun i l => σ.1 i (Et i l), fun i l => σ.2 i (Eb i l))

def actE {L : ℕ} (Et Eb : Fin m → Equiv.Perm (Fin L)) : SlotCfg m L ≃ SlotCfg m L where
  toFun := actP Et Eb
  invFun := actP (fun i => (Et i).symm) (fun i => (Eb i).symm)
  left_inv σ := by simp [actP]
  right_inv σ := by simp [actP]

lemma slotCount_act {L : ℕ} (x : Fin m → Fin L → Bool) (e : Fin m → Equiv.Perm (Fin L)) :
    slotCount (fun i l => x i (e i l)) = slotCount x := by
  funext i
  unfold slotCount
  apply card_nbij' (fun l => e i l) (fun l => (e i).symm l)
  · intro l hl; simpa using hl
  · intro l hl; simpa using hl
  · intro l _; simp
  · intro l _; simp

variable (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)

lemma topKernel_act (e : Fin m → Equiv.Perm (Fin L)) (x x' : Fin m → Fin L → Bool) :
    topKernel lam mu gam E L h (fun i l => x i (e i l)) (fun i l => x' i (e i l)) =
      topKernel lam mu gam E L h x x' := by
  unfold topKernel
  apply prod_congr rfl; intro i _
  exact Equiv.prod_comp (e i) (fun l => flipProb (h * lam i / (2 * L)) (h * cmpNu mu gam E i)
    (x i l) (x' i l))

lemma botKernel_act (Et Eb : Fin m → Equiv.Perm (Fin L)) (x z z' : Fin m → Fin L → Bool) :
    botKernel lam mu gam E L h (fun i l => x i (Et i l)) (fun i l => z i (Eb i l))
      (fun i l => z' i (Eb i l)) = botKernel lam mu gam E L h x z z' := by
  unfold botKernel
  rw [slotCount_act]
  apply prod_congr rfl; intro i _
  exact Equiv.prod_comp (Eb i) (fun l => flipProb (h * lam i / (2 * L))
    (h * (mu i + cmpDepl gam E (slotCount x) i)) (z i l) (z' i l))

lemma slotStep_act (Et Eb : Fin m → Equiv.Perm (Fin L)) (g : SlotCfg m L → ℝ)
    (σ : SlotCfg m L) :
    slotStep lam mu gam E L h g (actP Et Eb σ) = slotStep lam mu gam E L h (g ∘ actP Et Eb) σ := by
  unfold slotStep
  rw [← Equiv.sum_comp (actE Et Eb)]
  apply sum_congr rfl; intro τ _
  change topKernel lam mu gam E L h (actP Et Eb σ).1 (actP Et Eb τ).1 *
      botKernel lam mu gam E L h (actP Et Eb σ).1 (actP Et Eb σ).2 (actP Et Eb τ).2 *
      g (actP Et Eb τ) = _
  simp only [actP]
  rw [topKernel_act, botKernel_act]
  rfl

/-- Invariance under permutations of slots within types. -/
def Sym {L : ℕ} (g : SlotCfg m L → ℝ) : Prop := ∀ Et Eb σ, g (actP Et Eb σ) = g σ

lemma sym_step {g : SlotCfg m L → ℝ} (hg : Sym g) : Sym (slotStep lam mu gam E L h g) := by
  intro Et Eb σ
  rw [slotStep_act]
  congr 1
  funext τ
  exact hg Et Eb τ

lemma sym_iter {g : SlotCfg m L → ℝ} (hg : Sym g) (n : ℕ) :
    Sym ((slotStep lam mu gam E L h)^[n] g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact sym_step lam mu gam E L h ih

lemma sym_avail (w : Fin k → ℝ) : Sym (slotAvail (L := L) w E) := by
  intro Et Eb σ
  unfold slotAvail actP
  simp only
  rw [slotCount_act σ.1 Et, slotCount_act σ.2 Eb]

variable {L}

lemma sym_count {g : SlotCfg m L → ℝ} (hg : Sym g) (σ τ : SlotCfg m L)
    (h1 : ∀ i, slotCount σ.1 i = slotCount τ.1 i) (h2 : ∀ i, slotCount σ.2 i = slotCount τ.2 i) :
    g σ = g τ := by
  choose Et hEt using fun i => exists_perm (σ.1 i) (τ.1 i) (h1 i)
  choose Eb hEb using fun i => exists_perm (σ.2 i) (τ.2 i) (h2 i)
  have : actP Et Eb σ = τ :=
    Prod.ext (funext fun i => funext fun l => hEt i l) (funext fun i => funext fun l => hEb i l)
  rw [← this, hg]

/-! ### Canonical configurations and slot counts -/

/-- The canonical slot configuration of a comparison state (automatically clamped at `L`). -/
def canonY (L : ℕ) (y : CmpState m 0) : SlotCfg m L :=
  (fun i l => decide (l.val < y.1 i), fun i l => decide (l.val < y.2 i 0))

lemma card_lt (L c : ℕ) : (univ.filter (fun l : Fin L => l.val < c)).card = min c L := by
  rw [← card_map Fin.valEmbedding]
  have : (univ.filter (fun l : Fin L => l.val < c)).map Fin.valEmbedding = range (min c L) := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨l, hl, rfl⟩; have := l.2; omega
    · intro hn; exact ⟨⟨n, by omega⟩, by simp; omega, rfl⟩
  rw [this, card_range]

lemma slotCount_canon (c : Fin m → ℕ) (i : Fin m) :
    slotCount (fun i (l : Fin L) => decide (l.val < c i)) i = min (c i) L := by
  unfold slotCount
  simp only [decide_eq_true_eq]
  exact card_lt L (c i)

lemma cnt_flip (p : Fin L → Bool) (l : Fin L) :
    (univ.filter fun l' => Function.update p l (!p l) l' = true).card =
      if p l then (univ.filter fun l' => p l' = true).card - 1
      else (univ.filter fun l' => p l' = true).card + 1 := by
  cases hp : p l
  · simp only [Bool.not_false, Bool.false_eq_true, if_false]
    have : (univ.filter fun l' => Function.update p l true l' = true) =
        insert l (univ.filter fun l' => p l' = true) := by
      ext l'
      by_cases hl : l' = l
      · subst hl; simp
      · simp [Function.update_of_ne hl, hl]
    rw [this, card_insert_of_notMem (by simp [hp])]
  · simp only [Bool.not_true, if_true]
    have : (univ.filter fun l' => Function.update p l false l' = true) =
        (univ.filter fun l' => p l' = true).erase l := by
      ext l'
      by_cases hl : l' = l
      · subst hl; simp
      · simp [Function.update_of_ne hl, hl]
    rw [this, card_erase_of_mem (by simp [hp])]

lemma ofA_flip_inl (σ : SlotCfg m L) (i : Fin m) (l : Fin L) :
    ofA (flipAt (toA σ) (Sum.inl (i, l))) =
      (Function.update σ.1 i (Function.update (σ.1 i) l (!σ.1 i l)), σ.2) := by
  refine Prod.ext (funext fun i' => funext fun l' => ?_) (funext fun i' => funext fun l' => ?_)
  · simp only [ofA, flipAt, toA]
    by_cases hi : i' = i
    · subst hi
      by_cases hl : l' = l
      · subst hl; simp
      · rw [Function.update_of_ne (by simp [hl])]; simp [Function.update_of_ne hl]
    · rw [Function.update_of_ne (by simp [hi])]; simp [Function.update_of_ne hi]
  · simp only [ofA, flipAt, toA]
    rw [Function.update_of_ne (by simp)]; simp

lemma ofA_flip_inr (σ : SlotCfg m L) (i : Fin m) (l : Fin L) :
    ofA (flipAt (toA σ) (Sum.inr (i, l))) =
      (σ.1, Function.update σ.2 i (Function.update (σ.2 i) l (!σ.2 i l))) := by
  refine Prod.ext (funext fun i' => funext fun l' => ?_) (funext fun i' => funext fun l' => ?_)
  · simp only [ofA, flipAt, toA]
    rw [Function.update_of_ne (by simp)]; simp
  · simp only [ofA, flipAt, toA]
    by_cases hi : i' = i
    · subst hi
      by_cases hl : l' = l
      · subst hl; simp
      · rw [Function.update_of_ne (by simp [hl])]; simp [Function.update_of_ne hl]
    · rw [Function.update_of_ne (by simp [hi])]; simp [Function.update_of_ne hi]

lemma slotCount_update (x : Fin m → Fin L → Bool) (i : Fin m) (l : Fin L) (i' : Fin m) :
    slotCount (Function.update x i (Function.update (x i) l (!x i l))) i' =
      if i' = i then (if x i l then slotCount x i - 1 else slotCount x i + 1)
      else slotCount x i' := by
  by_cases hi : i' = i
  · subst hi
    simp only [if_true]
    unfold slotCount
    simp only [Function.update_self]
    exact cnt_flip (x i') l
  · simp only [hi, if_false]
    unfold slotCount
    rw [Function.update_of_ne hi]

end T1


open Finset StationaryBipMatching
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace T1

variable {m k : ℕ}

lemma half_bound (L c : ℕ) (qf qe Gσ Wup Wdn : ℝ) (Gfl : Fin L → ℝ) (hqf : 0 ≤ qf)
    (hqe : 0 ≤ qe)
    (hfull_eq : c ≤ L → ∀ l : Fin L, l.val < c → Gfl l = Wdn)
    (hfull_le : ∀ l : Fin L, l.val < c → Gfl l ≤ Gσ)
    (hemp : ∀ l : Fin L, ¬ l.val < c → Gfl l = Wup)
    (hdn : L < c → Wdn = Gσ) (hup : Gσ ≤ Wup) :
    ∑ l : Fin L, (if l.val < c then qf else qe) * (Gfl l - Gσ) ≤
      qe * L * (Wup - Gσ) + c * qf * (Wdn - Gσ) := by
  rw [← sum_filter_add_sum_filter_not univ (fun l : Fin L => l.val < c)]
  have h2 : ∑ l ∈ univ.filter (fun l : Fin L => ¬ l.val < c),
      (if l.val < c then qf else qe) * (Gfl l - Gσ) ≤ qe * L * (Wup - Gσ) := by
    rw [sum_congr rfl (g := fun _ => qe * (Wup - Gσ)) (fun l hl => by
      simp only [mem_filter, mem_univ, true_and] at hl
      rw [if_neg hl, hemp l hl])]
    rw [sum_const, nsmul_eq_mul]
    have hc : ((univ.filter (fun l : Fin L => ¬ l.val < c)).card : ℝ) ≤ L := by
      have := card_filter_le (univ : Finset (Fin L)) (fun l : Fin L => ¬ l.val < c)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have : 0 ≤ qe * (Wup - Gσ) := mul_nonneg hqe (by linarith)
    nlinarith
  have h1 : ∑ l ∈ univ.filter (fun l : Fin L => l.val < c),
      (if l.val < c then qf else qe) * (Gfl l - Gσ) ≤ c * qf * (Wdn - Gσ) := by
    by_cases hcL : c ≤ L
    · rw [sum_congr rfl (g := fun _ => qf * (Wdn - Gσ)) (fun l hl => by
        simp only [mem_filter, mem_univ, true_and] at hl
        rw [if_pos hl, hfull_eq hcL l hl])]
      rw [sum_const, nsmul_eq_mul, card_lt, min_eq_left hcL]
      ring_nf; rfl
    · rw [hdn (by omega), sub_self, mul_zero]
      apply sum_nonpos
      intro l hl
      simp only [mem_filter, mem_univ, true_and] at hl
      rw [if_pos hl]
      exact mul_nonpos_of_nonneg_of_nonpos hqf (by linarith [hfull_le l hl])
  linarith

lemma flipAt_le {α : Type*} [DecidableEq α] (x : α → Bool) (a : α) (hx : x a = true) :
    flipAt x a ≤ x := by
  intro b
  by_cases hb : b = a
  · subst hb; simp [flipAt, hx]
  · simp [flipAt, Function.update_of_ne hb]

lemma decide_le_decide {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    decide p ≤ decide q := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

lemma canonY_mono (L : ℕ) : Monotone (canonY (m := m) L) := by
  intro y y' hy
  refine ⟨fun i l => decide_le_decide fun h => lt_of_lt_of_le h (hy.1 i),
    fun i l => decide_le_decide fun h => lt_of_lt_of_le h (hy.2 i 0)⟩

lemma canonY_count1 (L : ℕ) (y : CmpState m 0) (i : Fin m) :
    slotCount (canonY L y).1 i = min (y.1 i) L := slotCount_canon y.1 i

lemma canonY_count2 (L : ℕ) (y : CmpState m 0) (i : Fin m) :
    slotCount (canonY L y).2 i = min (y.2 i 0) L := slotCount_canon (fun i => y.2 i 0) i

lemma cmpTE_min (E : Fin m → Fin k → Prop) (L : ℕ) (hL : 1 ≤ L) (t : Fin m → ℕ) (j : Fin k) :
    cmpTE E (fun i => min (t i) L) j = cmpTE E t j := by
  unfold cmpTE
  apply if_congr _ rfl rfl
  constructor
  · intro h i hi; have := h i hi; beta_reduce at this; omega
  · intro h i hi; have := h i hi; beta_reduce; omega

lemma cmpDepl_min (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (hL : 1 ≤ L)
    (t : Fin m → ℕ) (i : Fin m) :
    cmpDepl gam E (fun i => min (t i) L) i = cmpDepl gam E t i := by
  unfold cmpDepl
  apply sum_congr rfl; intro j _
  rw [cmpTE_min E L hL]

lemma cmpAvail_congr (w : Fin k → ℝ) (E : Fin m → Fin k → Prop) (y y' : CmpState m 0)
    (h1 : ∀ i, (y.1 i = 0 ↔ y'.1 i = 0)) (h2 : ∀ i s, (y.2 i s = 0 ↔ y'.2 i s = 0)) :
    cmpAvail w E y = cmpAvail w E y' := by
  unfold cmpAvail
  apply sum_congr rfl; intro j _
  congr 1
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨i, hi, hh | ⟨s, hh⟩⟩
    · exact ⟨i, hi, Or.inl (Nat.pos_of_ne_zero fun h0 => (Nat.pos_iff_ne_zero.mp hh) ((h1 i).mpr h0))⟩
    · exact ⟨i, hi, Or.inr ⟨s, Nat.pos_of_ne_zero fun h0 =>
        (Nat.pos_iff_ne_zero.mp hh) ((h2 i s).mpr h0)⟩⟩
  · rintro ⟨i, hi, hh | ⟨s, hh⟩⟩
    · exact ⟨i, hi, Or.inl (Nat.pos_of_ne_zero fun h0 => (Nat.pos_iff_ne_zero.mp hh) ((h1 i).mp h0))⟩
    · exact ⟨i, hi, Or.inr ⟨s, Nat.pos_of_ne_zero fun h0 =>
        (Nat.pos_iff_ne_zero.mp hh) ((h2 i s).mp h0)⟩⟩

lemma avail_canon (w : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (hL : 1 ≤ L)
    (y : CmpState m 0) : slotAvail w E (canonY L y) = cmpAvail w E y := by
  unfold slotAvail
  apply cmpAvail_congr
  · intro i
    change slotCount (canonY L y).1 i = 0 ↔ _
    rw [canonY_count1]; omega
  · intro i s
    change slotCount (canonY L y).2 i = 0 ↔ _
    rw [canonY_count2, Fin.fin_one_eq_zero s]; omega

lemma avail_mono (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (E : Fin m → Fin k → Prop) (L : ℕ) :
    Monotone (slotAvail (L := L) w E) := by
  intro σ τ hst
  unfold slotAvail cmpAvail
  apply sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have h1 := slotCount_mono L σ.1 τ.1 hst.1
  have h2 := slotCount_mono L σ.2 τ.2 hst.2
  split_ifs with ha hb
  · rfl
  · exfalso; apply hb
    obtain ⟨i, hi, h⟩ := ha
    refine ⟨i, hi, ?_⟩
    rcases h with h | ⟨s, h⟩
    · left; exact lt_of_lt_of_le h (h1 i)
    · right; exact ⟨s, lt_of_lt_of_le h (h2 i)⟩
  · norm_num
  · rfl

lemma avail_bounds (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (E : Fin m → Fin k → Prop) (L : ℕ)
    (σ : SlotCfg m L) : 0 ≤ slotAvail w E σ ∧ slotAvail w E σ ≤ ∑ j, w j := by
  unfold slotAvail cmpAvail
  constructor
  · apply sum_nonneg; intro j _; apply mul_nonneg (hw j); split_ifs <;> norm_num
  · apply sum_le_sum; intro j _
    split_ifs <;> simp [hw j]

variable (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)

/-! ### The per-type comparison with `cmpGen` -/

variable {lam mu gam E L h}

lemma top_part (hs : Small lam mu gam E L h) (G : SlotCfg m L → ℝ) (hGm : Monotone G)
    (hGs : Sym G) (y : CmpState m 0) (i : Fin m) :
    ∑ l : Fin L, qA lam mu gam E L h (canonY L y) (Sum.inl (i, l)) *
        (G (ofA (flipAt (toA (canonY L y)) (Sum.inl (i, l)))) - G (canonY L y)) ≤
      h * (lam i / 2 * (G (canonY L (Function.update y.1 i (y.1 i + 1), y.2)) - G (canonY L y)) +
        (y.1 i : ℝ) * (mu i + cmpGamma gam E i) *
          (G (canonY L (Function.update y.1 i (y.1 i - 1), y.2)) - G (canonY L y))) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hs.hL
  have hnu := cmpNu_pos mu gam E hs.hmu hs.hgam i
  set σ := canonY L y with hσ
  have hW := hGm.comp (canonY_mono (m := m) L)
  have e1 : ∀ l : Fin L, qA lam mu gam E L h σ (Sum.inl (i, l)) =
      if l.val < y.1 i then h * cmpNu mu gam E i else h * lam i / (2 * L) := by
    intro l; simp [qA, hσ, canonY]
  simp_rw [e1]
  have hb := half_bound L (y.1 i) (h * cmpNu mu gam E i) (h * lam i / (2 * L)) (G σ)
    (G (canonY L (Function.update y.1 i (y.1 i + 1), y.2)))
    (G (canonY L (Function.update y.1 i (y.1 i - 1), y.2)))
    (fun l => G (ofA (flipAt (toA σ) (Sum.inl (i, l)))))
    (mul_nonneg hs.hh hnu.le) (lamL_nonneg hs i) ?_ ?_ ?_ ?_ ?_
  · refine hb.trans (le_of_eq ?_)
    unfold cmpNu
    field_simp
  · -- full slots, y ≤ L
    intro hcL l hl
    apply sym_count hGs
    · intro i'
      rw [ofA_flip_inl, slotCount_update, canonY_count1]
      have hσl : σ.1 i l = true := by simp [hσ, canonY, hl]
      by_cases hi : i' = i
      · subst hi; simp [hσl, canonY_count1]; omega
      · simp [hi, canonY_count1, Function.update_of_ne hi, hσ]
    · intro i'
      rw [ofA_flip_inl]; simp [hσ, canonY]
  · intro l hl
    apply hGm
    exact (ofA_mono (flipAt_le _ _ (by simp [toA, hσ, canonY, hl]))).trans (le_of_eq rfl)
  · intro l hl
    apply sym_count hGs
    · intro i'
      rw [ofA_flip_inl, slotCount_update, canonY_count1]
      have hσl : σ.1 i l = false := by simp [hσ, canonY, hl]
      have hlL := l.2
      by_cases hi : i' = i
      · subst hi; simp [hσl, canonY_count1]; omega
      · simp [hi, canonY_count1, Function.update_of_ne hi, hσ]
    · intro i'
      rw [ofA_flip_inl]; simp [hσ, canonY]
  · intro hLc
    congr 1
    rw [hσ]
    refine Prod.ext (funext fun i' => funext fun l => ?_) rfl
    simp only [canonY]
    by_cases hi : i' = i
    · subst hi; simp only [Function.update_self]; have := l.2
      simp only [decide_eq_decide]; omega
    · simp [Function.update_of_ne hi]
  · apply hW
    refine ⟨fun i' => ?_, le_rfl⟩
    by_cases hi : i' = i
    · subst hi; simp
    · simp [Function.update_of_ne hi]

lemma bot_part (hs : Small lam mu gam E L h) (G : SlotCfg m L → ℝ) (hGm : Monotone G)
    (hGs : Sym G) (y : CmpState m 0) (i : Fin m) :
    ∑ l : Fin L, qA lam mu gam E L h (canonY L y) (Sum.inr (i, l)) *
        (G (ofA (flipAt (toA (canonY L y)) (Sum.inr (i, l)))) - G (canonY L y)) ≤
      h * (lam i / 2 *
          (G (canonY L (y.1, Function.update y.2 i (Function.update (y.2 i) 0 (y.2 i 0 + 1)))) -
            G (canonY L y)) +
        ((y.2 i 0 : ℝ) * mu i + (if 0 < y.2 i 0 then cmpDepl gam E y.1 i else 0)) *
          (G (canonY L (y.1, Function.update y.2 i (Function.update (y.2 i) 0 (y.2 i 0 - 1)))) -
            G (canonY L y))) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hs.hL
  set σ := canonY L y with hσ
  have hW := hGm.comp (canonY_mono (m := m) L)
  set D := cmpDepl gam E y.1 i with hD
  have hD0 : 0 ≤ D := cmpDepl_nonneg gam E hs.hgam _ i
  have hDσ : cmpDepl gam E (slotCount σ.1) i = D := by
    have : slotCount σ.1 = fun i => min (y.1 i) L := funext fun i => canonY_count1 L y i
    rw [this, cmpDepl_min gam E L hs.hL]
  have e1 : ∀ l : Fin L, qA lam mu gam E L h σ (Sum.inr (i, l)) =
      if l.val < y.2 i 0 then h * (mu i + D) else h * lam i / (2 * L) := by
    intro l
    simp only [qA, Sum.elim_inr]
    rw [hDσ]
    simp [hσ, canonY]
  simp_rw [e1]
  set Wup := G (canonY L (y.1, Function.update y.2 i (Function.update (y.2 i) 0 (y.2 i 0 + 1))))
  set Wdn := G (canonY L (y.1, Function.update y.2 i (Function.update (y.2 i) 0 (y.2 i 0 - 1))))
  have hdnle : Wdn ≤ G σ := by
    apply hW
    refine ⟨le_rfl, fun i' s => ?_⟩
    by_cases hi : i' = i
    · subst hi
      have hs0 : s = 0 := Fin.fin_one_eq_zero s
      subst hs0; simp
    · simp [Function.update_of_ne hi]
  have hb := half_bound L (y.2 i 0) (h * (mu i + D)) (h * lam i / (2 * L)) (G σ) Wup Wdn
    (fun l => G (ofA (flipAt (toA σ) (Sum.inr (i, l)))))
    (mul_nonneg hs.hh (by linarith [hs.hmu i])) (lamL_nonneg hs i) ?_ ?_ ?_ ?_ ?_
  · refine hb.trans ?_
    have hlam : h * lam i / (2 * L) * L = h * (lam i / 2) := by field_simp
    rw [hlam]
    have hΔ : Wdn - G σ ≤ 0 := by linarith
    have hc : (y.2 i 0 : ℝ) * mu i + (if 0 < y.2 i 0 then D else 0) ≤
        (y.2 i 0 : ℝ) * (mu i + D) := by
      split_ifs with hp
      · have : (1 : ℝ) ≤ y.2 i 0 := by exact_mod_cast hp
        nlinarith
      · have : y.2 i 0 = 0 := by omega
        simp [this]
    have := mul_le_mul_of_nonpos_right hc hΔ
    have hh := hs.hh
    nlinarith [mul_le_mul_of_nonneg_left this hh]
  · intro hcL l hl
    apply sym_count hGs
    · intro i'
      rw [ofA_flip_inr]; simp [hσ, canonY]
    · intro i'
      rw [ofA_flip_inr, slotCount_update, canonY_count2]
      have hσl : σ.2 i l = true := by simp [hσ, canonY, hl]
      by_cases hi : i' = i
      · subst hi; simp [hσl, canonY_count2]; omega
      · simp [hi, canonY_count2, Function.update_of_ne hi, hσ]
  · intro l hl
    apply hGm
    exact ofA_mono (flipAt_le _ _ (by simp [toA, hσ, canonY, hl]))
  · intro l hl
    apply sym_count hGs
    · intro i'
      rw [ofA_flip_inr]; simp [hσ, canonY]
    · intro i'
      rw [ofA_flip_inr, slotCount_update, canonY_count2]
      have hσl : σ.2 i l = false := by simp [hσ, canonY, hl]
      have hlL := l.2
      by_cases hi : i' = i
      · subst hi; simp [hσl, canonY_count2]; omega
      · simp [hi, canonY_count2, Function.update_of_ne hi, hσ]
  · intro hLc
    show G (canonY L (y.1, Function.update y.2 i (Function.update (y.2 i) 0 (y.2 i 0 - 1)))) =
      G (canonY L y)
    congr 1
    apply Prod.ext
    · rfl
    funext i' l
    simp only [canonY]
    by_cases hi : i' = i
    · subst hi; simp only [Function.update_self]; have := l.2
      simp only [decide_eq_decide]; omega
    · simp [Function.update_of_ne hi]
  · apply hW
    refine ⟨le_rfl, fun i' s => ?_⟩
    by_cases hi : i' = i
    · subst hi
      have hs0 : s = 0 := Fin.fin_one_eq_zero s
      subst hs0; simp
    · simp [Function.update_of_ne hi]

theorem comp (hs : Small lam mu gam E L h) (G : SlotCfg m L → ℝ) (hGm : Monotone G)
    (hGs : Sym G) (y : CmpState m 0) :
    ∑ a, qA lam mu gam E L h (canonY L y) a *
        (G (ofA (flipAt (toA (canonY L y)) a)) - G (canonY L y)) ≤
      h * cmpGen lam mu gam E 0 (fun y => G (canonY L y)) y := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  unfold cmpGen
  rw [mul_sum]
  apply sum_le_sum; intro i _
  have ht := top_part hs G hGm hGs y i
  have hb := bot_part hs G hGm hGs y i
  rw [Fin.sum_univ_one]
  simp only [Nat.cast_zero, zero_add, mul_one]
  linarith

end T1


open Finset StationaryBipMatching
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace T1

variable {m k : ℕ}
variable {lam mu : Fin m → ℝ} {gam : Fin k → ℝ} {E : Fin m → Fin k → Prop} {L : ℕ} {h : ℝ}

lemma qA_le_R (hs : Small lam mu gam E L h) (R : ℝ) (hR : ∀ i, lam i + cmpNu mu gam E i ≤ R)
    (σ : SlotCfg m L) (a : SA m L) : qA lam mu gam E L h σ a ≤ h * R := by
  have hnu := fun i => cmpNu_pos mu gam E hs.hmu hs.hgam i
  rcases a with ⟨i, l⟩ | ⟨i, l⟩
  · simp only [qA, Sum.elim_inl]
    have h2 := lamL_le hs i
    have h4 := mul_le_mul_of_nonneg_left (hR i) hs.hh
    have := mul_nonneg hs.hh (hs.hlam i).le
    have := mul_nonneg hs.hh (hnu i).le
    split_ifs <;> nlinarith
  · simp only [qA, Sum.elim_inr]
    have h2 := lamL_le hs i
    have h4 := mul_le_mul_of_nonneg_left (hR i) hs.hh
    have hD1 := cmpDepl_le gam E hs.hgam (slotCount σ.1) i
    have hnu' : cmpNu mu gam E i = mu i + cmpGamma gam E i := rfl
    have := mul_le_mul_of_nonneg_left hD1 hs.hh
    have := mul_nonneg hs.hh (hs.hlam i).le
    have := mul_nonneg hs.hh (hnu i).le
    have e1 : h * (mu i + cmpDepl gam E (slotCount σ.1) i) =
        h * mu i + h * cmpDepl gam E (slotCount σ.1) i := by ring
    have e2 : h * (lam i + cmpNu mu gam E i) = h * lam i + h * mu i + h * cmpGamma gam E i := by
      rw [hnu']; ring
    have e3 : h * (lam i + cmpNu mu gam E i) = h * lam i + h * cmpNu mu gam E i := by ring
    split_ifs <;> linarith

theorem iter_props (hs : Small lam mu gam E L h) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (n : ℕ) :
    Monotone ((slotStep lam mu gam E L h)^[n] (slotAvail w E)) ∧
    (∀ σ, 0 ≤ (slotStep lam mu gam E L h)^[n] (slotAvail w E) σ ∧
      (slotStep lam mu gam E L h)^[n] (slotAvail w E) σ ≤ ∑ j, w j) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id]
    exact ⟨avail_mono w hw E L, avail_bounds w hw E L⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨slotStep_mono hs _ ih.1, fun σ => ⟨slotStep_nonneg hs _ (fun τ => (ih.2 τ).1) σ,
      slotStep_le hs _ _ (fun τ => (ih.2 τ).2) σ⟩⟩

end T1

open T1 in
theorem solution {m k : ℕ} (lam mu : Fin m → ℝ) (gam w : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (hgam : ∀ j, 0 < gam j) (hw : ∀ j, 0 ≤ w j) (L : ℕ) (hL : 1 ≤ L) (S : ℝ) (hS : 0 < S)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (W : CmpState m 0 → ℝ) (C : ℝ), Monotone W ∧
      (∀ y, |W y| ≤ C) ∧ ∀ y,
        (slotStep lam mu gam E L (S / N))^[N] (slotAvail w E) (slotEmpty m L) - η -
          cmpAvail w E y ≤ cmpGen lam mu gam E 0 W y := by
  set R : ℝ := ∑ i, (lam i + cmpNu mu gam E i) + 1 with hRdef
  have hnu := fun i => cmpNu_pos mu gam E hmu hgam i
  have hR : ∀ i, lam i + cmpNu mu gam E i ≤ R := by
    intro i
    have := single_le_sum (f := fun i => lam i + cmpNu mu gam E i)
      (fun i _ => by linarith [hlam i, hnu i]) (mem_univ i)
    linarith
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ i, (lam i + cmpNu mu gam E i) :=
      sum_nonneg fun i _ => by linarith [hlam i, hnu i]
    linarith
  set Sw : ℝ := ∑ j, w j with hSw
  have hSw0 : 0 ≤ Sw := sum_nonneg fun j _ => hw j
  set Kc : ℝ := (Fintype.card (SA m L) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := Nat.cast_nonneg _
  refine ⟨⌈S * R + 4 * S ^ 2 * Sw * Kc ^ 2 * R ^ 2 / η⌉₊ + 1, fun N hN => ?_⟩
  have hNr : S * R + 4 * S ^ 2 * Sw * Kc ^ 2 * R ^ 2 / η < N := by
    have h1 := Nat.le_ceil (S * R + 4 * S ^ 2 * Sw * Kc ^ 2 * R ^ 2 / η)
    have h2 : ((⌈S * R + 4 * S ^ 2 * Sw * Kc ^ 2 * R ^ 2 / η⌉₊ + 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast hN
    push_cast at h2
    linarith
  have hq0 : 0 ≤ 4 * S ^ 2 * Sw * Kc ^ 2 * R ^ 2 / η := by positivity
  have hNpos : (0 : ℝ) < N := by nlinarith [mul_pos hS hR0]
  set h := S / N with hhdef
  have hh : 0 < h := div_pos hS hNpos
  have hhR : h * R ≤ 1 := by
    rw [hhdef, div_mul_eq_mul_div, div_le_one hNpos]; linarith
  have hs : Small lam mu gam E L h :=
    { hL := hL, hh := hh.le, hlam := hlam, hmu := hmu, hgam := hgam,
      hsm := fun i => (mul_le_mul_of_nonneg_left (hR i) hh.le).trans hhR }
  set P := slotStep lam mu gam E L h with hP
  set f : SlotCfg m L → ℝ := slotAvail w E with hf
  have hit := iter_props hs w hw
  set G : SlotCfg m L → ℝ := fun σ => h * ∑ n ∈ range N, P^[n] f σ with hG
  have hGm : Monotone G := by
    intro σ τ hst
    apply mul_le_mul_of_nonneg_left _ hh.le
    exact sum_le_sum fun n _ => (hit n).1 hst
  have hGs : Sym G := by
    intro Et Eb σ
    simp only [hG]
    congr 1
    apply sum_congr rfl; intro n _
    exact sym_iter lam mu gam E L h (sym_avail E L w) n Et Eb σ
  have hGb : ∀ σ, |G σ| ≤ S * Sw := by
    intro σ
    have h0 : 0 ≤ ∑ n ∈ range N, P^[n] f σ := sum_nonneg fun n _ => ((hit n).2 σ).1
    have h1 : ∑ n ∈ range N, P^[n] f σ ≤ N * Sw := by
      calc ∑ n ∈ range N, P^[n] f σ ≤ ∑ n ∈ range N, Sw := sum_le_sum fun n _ => ((hit n).2 σ).2
        _ = N * Sw := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg hh.le h0)]
    calc h * ∑ n ∈ range N, P^[n] f σ ≤ h * (N * Sw) := mul_le_mul_of_nonneg_left h1 hh.le
      _ = S * Sw := by rw [hhdef]; field_simp
  refine ⟨fun y => G (canonY L y), S * Sw, hGm.comp (canonY_mono L), fun y => hGb _, fun y => ?_⟩
  set σ := canonY L y with hσ
  -- telescoping
  have htel : P G σ - G σ = h * (P^[N] f σ - f σ) := by
    have e1 : P G σ = h * ∑ n ∈ range N, P^[n + 1] f σ := by
      rw [hP, hG, slotStep_smul_sum]
      congr 1
      apply sum_congr rfl; intro n _
      rw [Function.iterate_succ_apply']
    rw [e1, hG]
    simp only
    rw [← mul_sub, ← sum_sub_distrib, sum_range_sub (fun n => P^[n] f σ)]
    simp
  -- expansion
  have hexp := kw_expand (toA σ) (qA lam mu gam E L h σ) (qA_bounds hs σ) (G ∘ ofA) (S * Sw)
    (fun x => hGb _)
  have hPG : P G σ = ∑ x, kw (toA σ) (qA lam mu gam E L h σ) x * (G ∘ ofA) x := by
    rw [hP, slotStep_eq]; rfl
  have hGσ : (G ∘ ofA) (toA σ) = G σ := rfl
  rw [hGσ, ← hPG] at hexp
  have hcomp := comp hs G hGm hGs y
  simp only [Function.comp] at hexp
  have hqsum : ∑ a, qA lam mu gam E L h σ a ≤ Kc * (h * R) := by
    calc ∑ a, qA lam mu gam E L h σ a ≤ ∑ a : SA m L, h * R :=
          sum_le_sum fun a _ => qA_le_R hs R hR σ a
      _ = Kc * (h * R) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hq0' : 0 ≤ ∑ a, qA lam mu gam E L h σ a := sum_nonneg fun a _ => (qA_bounds hs σ a).1
  have hsq : (∑ a, qA lam mu gam E L h σ a) ^ 2 ≤ (Kc * (h * R)) ^ 2 :=
    pow_le_pow_left₀ hq0' hqsum 2
  have hSSw : 0 ≤ 4 * (S * Sw) := by positivity
  have hmain : h * (P^[N] f σ - f σ) ≤
      h * cmpGen lam mu gam E 0 (fun y => G (canonY L y)) y + 4 * (S * Sw) * (Kc * (h * R)) ^ 2 := by
    rw [← htel]
    have := mul_le_mul_of_nonneg_left hsq hSSw
    linarith
  -- divide by h
  have herr : 4 * (S * Sw) * (Kc * (h * R)) ^ 2 ≤ h * η := by
    have e : 4 * (S * Sw) * (Kc * (h * R)) ^ 2 = h * (h * (4 * S * Sw * Kc ^ 2 * R ^ 2)) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hh.le
    have hlt : 4 * S ^ 2 * Sw * Kc ^ 2 * R ^ 2 / η ≤ N := by linarith [mul_pos hS hR0]
    rw [div_le_iff₀ hη] at hlt
    rw [hhdef, div_mul_eq_mul_div, div_le_iff₀ hNpos]
    nlinarith
  have hdiv : P^[N] f σ - f σ ≤ cmpGen lam mu gam E 0 (fun y => G (canonY L y)) y + η := by
    have : h * (P^[N] f σ - f σ) ≤ h * (cmpGen lam mu gam E 0 (fun y => G (canonY L y)) y + η) := by
      rw [mul_add]; linarith
    exact le_of_mul_le_mul_left this hh
  have hempty : P^[N] f (slotEmpty m L) ≤ P^[N] f σ := by
    apply (hit N).1
    refine ⟨fun i l => ?_, fun i l => ?_⟩ <;> simp [slotEmpty]
  have hfσ : f σ = cmpAvail w E y := avail_canon w E L hL y
  rw [hfσ] at hdiv
  linarith
