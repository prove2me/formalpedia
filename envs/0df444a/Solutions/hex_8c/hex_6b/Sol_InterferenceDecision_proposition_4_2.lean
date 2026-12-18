-- Prove2me | solution 1 for InterferenceDecision.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:33:11.71405+00:00
-- url     : https://prove2.me/submissions/8a6a0e9e-c102-45cf-8dfc-806c385eb86b

import Mathlib
import Definitions.hex_0f.hex_2e.Def_InterferenceDecision_AAGeneral

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace AA
open InterferenceDecision

variable {N : ℕ}

lemma zr_mul_self (b : Bool) : zr b * zr b = zr b := by cases b <;> simp [zr]

lemma sum_zr (ζ : Fin N → Bool) : ∑ i, zr (ζ i) = (nTreat ζ : ℝ) := by
  unfold nTreat zr
  rw [Finset.card_filter]; push_cast; rfl

lemma sum_one_sub_zr (ζ : Fin N → Bool) : ∑ i, (1 - zr (ζ i)) = (nCtrl ζ : ℝ) := by
  unfold nCtrl
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nTreat_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) :
    nTreat (fun i => ζ (σ i)) = nTreat ζ := by
  have h1 := sum_zr (fun i => ζ (σ i))
  have h2 := sum_zr ζ
  have : ∑ i, zr (ζ (σ i)) = ∑ i, zr (ζ i) := Equiv.sum_comp σ (fun i => zr (ζ i))
  exact_mod_cast h1.symm.trans (this.trans h2)

lemma nCtrl_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) :
    nCtrl (fun i => ζ (σ i)) = nCtrl ζ := by
  have h1 := sum_one_sub_zr (fun i => ζ (σ i))
  have h2 := sum_one_sub_zr ζ
  have : ∑ i, (1 - zr (ζ (σ i))) = ∑ i, (1 - zr (ζ i)) :=
    Equiv.sum_comp σ (fun i => 1 - zr (ζ i))
  exact_mod_cast h1.symm.trans (this.trans h2)

lemma bernWeight_comp (a : ℝ) (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) :
    bernWeight a (fun i => ζ (σ i)) = bernWeight a ζ := by
  unfold bernWeight
  exact Equiv.prod_comp σ (fun i => bernPmf a (ζ i))

/-- the precomposition equivalence -/
def compEquiv (σ : Equiv.Perm (Fin N)) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun ζ := fun i => ζ (σ i)
  invFun ζ := fun i => ζ (σ.symm i)
  left_inv ζ := by funext i; simp
  right_inv ζ := by funext i; simp

/-- an event invariant under permutations -/
def PermInv (A : (Fin N → Bool) → Prop) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) ζ, A (fun i => ζ (σ i)) ↔ A ζ

lemma permInv_bothArms : PermInv (N := N) BothArms := by
  intro σ ζ; simp [BothArms, nTreat_comp, nCtrl_comp]

lemma permInv_bothArms2 : PermInv (N := N) BothArms2 := by
  intro σ ζ; simp [BothArms2, nTreat_comp, nCtrl_comp]

open Classical in
lemma sum_perm_inv {M : Type*} [AddCommMonoid M] (A : (Fin N → Bool) → Prop) (hA : PermInv A)
    (σ : Equiv.Perm (Fin N)) (a : ℝ) (G : (Fin N → Bool) → ℝ) :
    ∑ ζ, (if A ζ then bernWeight a ζ * G (fun i => ζ (σ i)) else 0) =
      ∑ ζ, (if A ζ then bernWeight a ζ * G ζ else 0) := by
  have := Equiv.sum_comp (compEquiv σ) (fun ζ => if A ζ then bernWeight a ζ * G ζ else 0)
  rw [← this]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [compEquiv, Equiv.coe_fn_mk, hA σ ζ, bernWeight_comp]

/-- the coefficient of `y i` in `ĜTE` -/
noncomputable def c (ζ : Fin N → Bool) (i : Fin N) : ℝ :=
  zr (ζ i) / (nTreat ζ : ℝ) - (1 - zr (ζ i)) / (nCtrl ζ : ℝ)

lemma gte_eq (ζ : Fin N → Bool) (y : Fin N → ℝ) : gteHat ζ y = ∑ i, c ζ i * y i := by
  unfold gteHat ybar1 ybar0 c
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma c_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (i : Fin N) :
    c (fun k => ζ (σ k)) i = c ζ (σ i) := by
  unfold c; rw [nTreat_comp, nCtrl_comp]

lemma sum_c (ζ : Fin N → Bool) (h : BothArms ζ) : ∑ i, c ζ i = 0 := by
  unfold c
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_zr, sum_one_sub_zr]
  have h1 : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0 : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  rw [div_self h1, div_self h0]; ring

/-- swapping indices: transitivity of the permutation action on pairs -/
lemma exists_perm_pair (i j i' j' : Fin N) (h : i = j ↔ i' = j') :
    ∃ σ : Equiv.Perm (Fin N), σ i' = i ∧ σ j' = j := by
  by_cases hij : i = j
  · subst hij
    have : i' = j' := h.1 rfl
    subst this
    exact ⟨Equiv.swap i' i, by simp, by simp⟩
  · have hne : i' ≠ j' := fun e => hij (h.2 e)
    set k := Equiv.swap i' i j' with hk
    have hki : k ≠ i := by
      intro e
      have : Equiv.swap i' i j' = Equiv.swap i' i i' := by rw [← hk, e]; simp
      exact hne (Equiv.injective _ this).symm
    refine ⟨Equiv.swap k j * Equiv.swap i' i, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) hij
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, ← hk, Equiv.swap_apply_left]

open Classical in
/-- Pointwise unbiasedness: for every `y`, the `Z`-average of `ĜTE` over a permutation-invariant
event contained in `{N₁ > 0, N₀ > 0}` vanishes. -/
lemma sum_gte_eq_zero (A : (Fin N → Bool) → Prop) (hA : PermInv A) (hAB : ∀ ζ, A ζ → BothArms ζ)
    (a : ℝ) (y : Fin N → ℝ) :
    ∑ ζ, (if A ζ then bernWeight a ζ * gteHat ζ y else 0) = 0 := by
  set V : Fin N → ℝ := fun i => ∑ ζ, (if A ζ then bernWeight a ζ * c ζ i else 0) with hV
  have hVeq : ∀ i j, V i = V j := by
    intro i j
    have := sum_perm_inv (M := ℝ) A hA (Equiv.swap i j) a (fun ζ => c ζ i)
    simp only [c_comp, Equiv.swap_apply_left] at this
    simp only [hV]; rw [← this]
  have hsum : ∑ i, V i = 0 := by
    simp only [hV]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ζ _ => ?_
    split_ifs with h
    · rw [← Finset.mul_sum, sum_c ζ (hAB ζ h), mul_zero]
    · simp
  have hV0 : ∀ i, V i = 0 := by
    intro i
    have : ∑ j, V j = (N : ℝ) * V i := by
      rw [Finset.sum_congr rfl (fun j _ => hVeq j i)]; simp
    rw [hsum] at this
    have hN : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    exact (mul_eq_zero.1 this.symm).resolve_left hN
  have : ∑ ζ, (if A ζ then bernWeight a ζ * gteHat ζ y else 0) = ∑ i, V i * y i := by
    simp only [hV, gte_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  rw [this]; simp [hV0]

/-- diagonal coefficient of `V̂ar` -/
noncomputable def α (ζ : Fin N → Bool) (i : Fin N) : ℝ :=
  zr (ζ i) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1)) +
    (1 - zr (ζ i)) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1))

/-- rank-one coefficient of `V̂ar` -/
noncomputable def β (ζ : Fin N → Bool) (i j : Fin N) : ℝ :=
  zr (ζ i) * zr (ζ j) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1))) +
    (1 - zr (ζ i)) * (1 - zr (ζ j)) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1)))

/-- the coefficient matrix of `ĜTE² − V̂ar` -/
noncomputable def K (ζ : Fin N → Bool) (i j : Fin N) : ℝ :=
  c ζ i * c ζ j + β ζ i j - (if i = j then α ζ j else 0)

lemma sumsq (t y : Fin N → ℝ) (n : ℝ) (hn : n ≠ 0) (ht : ∑ i, t i = n) :
    ∑ i, t i * (y i - (∑ j, t j * y j) / n) ^ 2 =
      ∑ i, t i * y i ^ 2 - (∑ j, t j * y j) ^ 2 / n := by
  set S := ∑ j, t j * y j
  have : ∀ i, t i * (y i - S / n) ^ 2 = t i * y i ^ 2 - 2 * (S / n) * (t i * y i) + (S / n) ^ 2 * t i :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ht]
  field_simp; ring

lemma sum_sum_mul (u v y : Fin N → ℝ) (D : ℝ) :
    ∑ i, ∑ j, u i * v j / D * (y i * y j) = (∑ i, u i * y i) * (∑ j, v j * y j) / D := by
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma varHat_eq (ζ : Fin N → Bool) (h : BothArms ζ) (y : Fin N → ℝ) :
    varHat ζ y = ∑ i, ∑ j, ((if i = j then α ζ j else 0) - β ζ i j) * (y i * y j) := by
  have h1 : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0 : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  unfold varHat ybar1 ybar0
  rw [sumsq _ _ _ h1 (sum_zr ζ), sumsq _ _ _ h0 (sum_one_sub_zr ζ)]
  have hR : ∑ i, ∑ j, ((if i = j then α ζ j else 0) - β ζ i j) * (y i * y j) =
      ∑ i, α ζ i * (y i * y i) - ∑ i, ∑ j, β ζ i j * (y i * y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ j, (if i = j then α ζ j else 0) * (y i * y j) = α ζ i * (y i * y i) := by
      simp [ite_mul]
    rw [← e, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hR]
  have hb : ∑ i, ∑ j, β ζ i j * (y i * y j) =
      ∑ i, ∑ j, zr (ζ i) * zr (ζ j) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1))) * (y i * y j) +
      ∑ i, ∑ j, (1 - zr (ζ i)) * (1 - zr (ζ j)) /
        ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1))) * (y i * y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold β; ring
  have ha : ∑ i, α ζ i * (y i * y i) =
      (∑ i, zr (ζ i) * y i ^ 2) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1)) +
      (∑ i, (1 - zr (ζ i)) * y i ^ 2) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1)) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold α; ring
  rw [hb, ha, sum_sum_mul, sum_sum_mul]
  simp only [sub_div, div_div]
  ring

lemma gte_sq_eq (ζ : Fin N → Bool) (y : Fin N → ℝ) :
    gteHat ζ y ^ 2 = ∑ i, ∑ j, c ζ i * c ζ j * (y i * y j) := by
  rw [gte_eq, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_eq (ζ : Fin N → Bool) (h : BothArms ζ) (y : Fin N → ℝ) :
    gteHat ζ y ^ 2 - varHat ζ y = ∑ i, ∑ j, K ζ i j * (y i * y j) := by
  rw [gte_sq_eq, varHat_eq ζ h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold K; ring

lemma K_comp (σ : Equiv.Perm (Fin N)) (ζ : Fin N → Bool) (i j : Fin N) :
    K (fun k => ζ (σ k)) i j = K ζ (σ i) (σ j) := by
  unfold K α β
  rw [c_comp, c_comp, nTreat_comp, nCtrl_comp]
  simp [σ.injective.eq_iff]

lemma K_diag_sum (ζ : Fin N → Bool) (h : BothArms2 ζ) : ∑ i, K ζ i i = 0 := by
  have h1 : (nTreat ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nTreat ζ := by exact_mod_cast h.1
    linarith
  have h0 : (nCtrl ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nCtrl ζ := by exact_mod_cast h.2
    linarith
  have h1' : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0' : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  set n1 : ℝ := (nTreat ζ : ℝ)
  set n0 : ℝ := (nCtrl ζ : ℝ)
  have hK : ∀ i, K ζ i i = zr (ζ i) * (1 / n1 ^ 2 + 1 / (n1 * (n1 * (n1 - 1))) - 1 / (n1 * (n1 - 1))) +
      (1 - zr (ζ i)) * (1 / n0 ^ 2 + 1 / (n0 * (n0 * (n0 - 1))) - 1 / (n0 * (n0 - 1))) := by
    intro i
    unfold K c α β
    cases ζ i <;> simp [zr] <;> ring
  rw [Finset.sum_congr rfl (fun i _ => hK i), Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_zr, sum_one_sub_zr]
  field_simp
  ring

lemma K_total_sum (ζ : Fin N → Bool) (h : BothArms2 ζ) : ∑ i, ∑ j, K ζ i j = 0 := by
  have hB : BothArms ζ := ⟨by have := h.1; omega, by have := h.2; omega⟩
  have h1 : (nTreat ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nTreat ζ := by exact_mod_cast h.1
    linarith
  have h0 : (nCtrl ζ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < nCtrl ζ := by exact_mod_cast h.2
    linarith
  have h1' : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0' : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  have hc : ∑ i, ∑ j, c ζ i * c ζ j = 0 := by
    rw [← Finset.sum_mul_sum, sum_c ζ hB, zero_mul]
  have hb : ∑ i, ∑ j, β ζ i j =
      (∑ i, zr (ζ i)) * (∑ j, zr (ζ j)) /
          ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1))) +
      (∑ i, (1 - zr (ζ i))) * (∑ j, (1 - zr (ζ j))) /
          ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1))) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold β; ring
  have ha : ∑ i, ∑ j, (if i = j then α ζ j else 0) =
      (∑ i, zr (ζ i)) / ((nTreat ζ : ℝ) * ((nTreat ζ : ℝ) - 1)) +
      (∑ i, (1 - zr (ζ i))) / ((nCtrl ζ : ℝ) * ((nCtrl ζ : ℝ) - 1)) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold α; ring
  unfold K
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hc, hb, ha, sum_zr, sum_one_sub_zr]
  field_simp
  ring

open Classical in
/-- Pointwise Neyman identity: for every `y`, the `Z`-average of `ĜTE² − V̂ar` over a
permutation-invariant event contained in `{N₁ > 1, N₀ > 1}` vanishes. -/
lemma sum_quad_eq_zero (A : (Fin N → Bool) → Prop) (hA : PermInv A)
    (hAB : ∀ ζ, A ζ → BothArms2 ζ) (a : ℝ) (y : Fin N → ℝ) :
    ∑ ζ, (if A ζ then bernWeight a ζ * (gteHat ζ y ^ 2 - varHat ζ y) else 0) = 0 := by
  set W : Fin N → Fin N → ℝ := fun i j => ∑ ζ, (if A ζ then bernWeight a ζ * K ζ i j else 0)
    with hWdef
  have hW : ∀ i j i' j', (i = j ↔ i' = j') → W i j = W i' j' := by
    intro i j i' j' hij
    obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair i j i' j' hij
    have := sum_perm_inv (M := ℝ) A hA σ a (fun ζ => K ζ i' j')
    simp only [K_comp, hσi, hσj] at this
    simp only [hWdef]; rw [← this]
  have hdiag : ∀ i, W i i = 0 := by
    intro i
    have hs : ∑ k, W k k = 0 := by
      simp only [hWdef]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ζ _ => ?_
      split_ifs with h
      · rw [← Finset.mul_sum, K_diag_sum ζ (hAB ζ h), mul_zero]
      · simp
    have : ∑ k, W k k = (N : ℝ) * W i i := by
      rw [Finset.sum_congr rfl (fun k _ => hW k k i i (by simp))]; simp
    rw [hs] at this
    have hN : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    exact (mul_eq_zero.1 this.symm).resolve_left hN
  have hoff : ∀ i j, i ≠ j → W i j = 0 := by
    intro i j hij
    have hs : ∑ k, ∑ l, W k l = 0 := by
      simp only [hWdef]
      have e : ∀ k : Fin N, ∑ l, ∑ ζ, (if A ζ then bernWeight a ζ * K ζ k l else 0) =
          ∑ ζ, ∑ l, (if A ζ then bernWeight a ζ * K ζ k l else 0) := fun k => Finset.sum_comm
      rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_comm]
      refine Finset.sum_eq_zero fun ζ _ => ?_
      by_cases h : A ζ
      · simp only [h, if_true, ← Finset.mul_sum, K_total_sum ζ (hAB ζ h), mul_zero]
      · simp [h]
    have hWkl : ∀ k l, W k l = (if k = l then 0 else W i j) := by
      intro k l
      split_ifs with hkl
      · subst hkl; exact hdiag k
      · exact hW k l i j (by simp [hkl, hij])
    have : ∑ k, ∑ l, W k l = (N : ℝ) * ((N : ℝ) - 1) * W i j := by
      rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hWkl k l))]
      have : ∀ k : Fin N, ∑ l, (if k = l then (0 : ℝ) else W i j) = ((N : ℝ) - 1) * W i j := by
        intro k
        have e : ∀ l, (if k = l then (0 : ℝ) else W i j) = W i j - (if k = l then W i j else 0) := by
          intro l; split_ifs <;> ring
        simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp; ring
      simp only [this]; simp; ring
    rw [hs] at this
    have hN : (N : ℝ) ≠ 0 := by have := i.pos; positivity
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      intro e
      have : N = 1 := by exact_mod_cast (sub_eq_zero.1 e)
      subst this
      exact hij (Subsingleton.elim i j)
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (mul_ne_zero hN hN1)
    · exact h
  have : ∑ ζ, (if A ζ then bernWeight a ζ * (gteHat ζ y ^ 2 - varHat ζ y) else 0) =
      ∑ i, ∑ j, W i j * (y i * y j) := by
    have e : ∀ ζ, (if A ζ then bernWeight a ζ * (gteHat ζ y ^ 2 - varHat ζ y) else 0) =
        ∑ i, ∑ j, (if A ζ then bernWeight a ζ * K ζ i j else 0) * (y i * y j) := by
      intro ζ
      split_ifs with h
      · rw [quad_eq ζ ⟨by have := (hAB ζ h).1; omega, by have := (hAB ζ h).2; omega⟩ y,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp
    rw [Finset.sum_congr rfl (fun ζ _ => e ζ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hWdef, Finset.sum_mul]
  rw [this]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [hdiag, zero_mul]
  · rw [hoff i j hij, zero_mul]

lemma integrable_of_cont (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (F : (Fin N → ℝ) → ℝ) (hF : Continuous F) : Integrable F Q := by
  obtain ⟨M, hM⟩ := hQ
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [hM] with y hy
  apply hC
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i; exact abs_le.1 (hy i)

lemma continuous_gte (ζ : Fin N → Bool) : Continuous (fun y : Fin N → ℝ => gteHat ζ y) := by
  unfold gteHat ybar1 ybar0; fun_prop

lemma continuous_var (ζ : Fin N → Bool) : Continuous (fun y : Fin N → ℝ => varHat ζ y) := by
  unfold varHat ybar1 ybar0; fun_prop

open Classical in
lemma sum_int (Q : Measure (Fin N → ℝ)) (A : (Fin N → Bool) → Prop) (a : ℝ)
    (F : (Fin N → Bool) → (Fin N → ℝ) → ℝ) (hF : ∀ ζ, Integrable (F ζ) Q) :
    ∑ ζ, (if A ζ then bernWeight a ζ * ∫ y, F ζ y ∂Q else 0) =
      ∫ y, ∑ ζ, (if A ζ then bernWeight a ζ * F ζ y else 0) ∂Q := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs
    · rw [integral_const_mul]
    · simp
  · intro ζ _
    split_ifs
    · exact (hF ζ).const_mul _
    · exact integrable_zero _ _ _

open Classical in
lemma condExp_gte_zero (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (A : (Fin N → Bool) → Prop) (hA : PermInv A) (hAB : ∀ ζ, A ζ → BothArms ζ) (a : ℝ) :
    aaCondExp Q a A (fun ζ y => gteHat ζ y) = 0 := by
  unfold aaCondExp
  rw [sum_int Q A a _ (fun ζ => integrable_of_cont Q hQ _ (continuous_gte ζ))]
  have : (fun y => ∑ ζ, (if A ζ then bernWeight a ζ * gteHat ζ y else 0)) = fun _ => 0 :=
    funext (sum_gte_eq_zero A hA hAB a)
  rw [this]; simp

open Classical in
lemma condExp_var_eq (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (A : (Fin N → Bool) → Prop) (hA : PermInv A) (hAB : ∀ ζ, A ζ → BothArms2 ζ) (a : ℝ) :
    aaCondExp Q a A (fun ζ y => varHat ζ y) = aaCondVar Q a A (fun ζ y => gteHat ζ y) := by
  have hAB1 : ∀ ζ, A ζ → BothArms ζ := fun ζ h =>
    ⟨by have := (hAB ζ h).1; omega, by have := (hAB ζ h).2; omega⟩
  unfold aaCondVar
  rw [condExp_gte_zero Q hQ A hA hAB1 a]
  simp only [sub_zero]
  unfold aaCondExp
  congr 1
  rw [sum_int Q A a _ (fun ζ => integrable_of_cont Q hQ _ (continuous_var ζ)),
    sum_int Q A a (fun ζ y => gteHat ζ y ^ 2)
      (fun ζ => integrable_of_cont Q hQ _ ((continuous_gte ζ).pow 2))]
  congr 1
  funext y
  have h := sum_quad_eq_zero A hA hAB a y
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  split_ifs <;> ring

end AA


namespace AA
open InterferenceDecision

variable {N : ℕ}

lemma sum_c_sq (ζ : Fin N → Bool) (h : BothArms ζ) :
    ∑ i, c ζ i * c ζ i = 1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ) := by
  have h1 : (nTreat ζ : ℝ) ≠ 0 := by have := h.1; positivity
  have h0 : (nCtrl ζ : ℝ) ≠ 0 := by have := h.2; positivity
  have e : ∀ i, c ζ i * c ζ i = zr (ζ i) * (1 / (nTreat ζ : ℝ) ^ 2) +
      (1 - zr (ζ i)) * (1 / (nCtrl ζ : ℝ) ^ 2) := by
    intro i; unfold c; cases ζ i <;> simp [zr] <;> ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_zr, sum_one_sub_zr]
  field_simp

lemma integral_quad (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (L : Fin N → Fin N → ℝ) :
    ∫ y, ∑ i, ∑ j, L i j * (y i * y j) ∂Q = ∑ i, ∑ j, L i j * ∫ y, y i * y j ∂Q := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · intro j _
      exact (integrable_of_cont Q hQ _ (by fun_prop)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      (integrable_of_cont Q hQ _ (by fun_prop)).const_mul _

lemma exch_integral (Q : Measure (Fin N → ℝ)) (hex : Exchangeable Q) (σ : Equiv.Perm (Fin N))
    (g : (Fin N → ℝ) → ℝ) (hg : Continuous g) :
    ∫ y, g (fun i => y (σ i)) ∂Q = ∫ y, g y ∂Q := by
  have hm : Measurable (fun y : Fin N → ℝ => fun i => y (σ i)) := by fun_prop
  conv_rhs => rw [← hex σ]
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]

lemma exch_moment (Q : Measure (Fin N → ℝ)) (hex : Exchangeable Q) (i j i' j' : Fin N)
    (h : i = j ↔ i' = j') : ∫ y, y i * y j ∂Q = ∫ y, y i' * y j' ∂Q := by
  obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair i j i' j' h
  have := exch_integral Q hex σ (fun y => y i' * y j') (by fun_prop)
  simp only [hσi, hσj] at this
  exact this

lemma exch_mean (Q : Measure (Fin N → ℝ)) (hex : Exchangeable Q) (i j : Fin N) :
    ∫ y, y i ∂Q = ∫ y, y j ∂Q := by
  have := exch_integral Q hex (Equiv.swap j i) (fun y => y j) (by fun_prop)
  simp only [Equiv.swap_apply_left] at this
  exact this

lemma quad_moment (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (hex : Exchangeable Q) (i₀ j₀ : Fin N) (hij : i₀ ≠ j₀) (L : Fin N → Fin N → ℝ) :
    ∫ y, ∑ i, ∑ j, L i j * (y i * y j) ∂Q =
      (∫ y, y i₀ * y i₀ ∂Q - ∫ y, y i₀ * y j₀ ∂Q) * ∑ i, L i i +
        (∫ y, y i₀ * y j₀ ∂Q) * ∑ i, ∑ j, L i j := by
  rw [integral_quad Q hQ]
  set s := ∫ y, y i₀ * y i₀ ∂Q
  set t := ∫ y, y i₀ * y j₀ ∂Q
  have hS : ∀ i j, ∫ y, y i * y j ∂Q = t + (if i = j then s - t else 0) := by
    intro i j
    split_ifs with h
    · subst h; rw [exch_moment Q hex i i i₀ i₀ (by simp)]; ring
    · rw [exch_moment Q hex i j i₀ j₀ (by simp [h, hij])]; ring
  simp only [hS, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma var_sub_cov (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q] (hQ : BoundedObs Q)
    (hex : Exchangeable Q) (i j : Fin N) :
    obsVar Q i - obsCov Q i j = ∫ y, y i * y i ∂Q - ∫ y, y i * y j ∂Q := by
  have hint : ∀ k l : Fin N, Integrable (fun y : Fin N → ℝ => y k * y l) Q :=
    fun k l => integrable_of_cont Q hQ _ (by fun_prop)
  have hint1 : ∀ k : Fin N, Integrable (fun y : Fin N → ℝ => y k) Q :=
    fun k => integrable_of_cont Q hQ _ (by fun_prop)
  have hμ : obsMean Q j = obsMean Q i := exch_mean Q hex j i
  unfold obsVar obsCov
  rw [hμ]
  set μ := obsMean Q i with hμdef
  have e1 : ∀ y : Fin N → ℝ, (y i - μ) ^ 2 = y i * y i - (2 * μ) * y i + μ ^ 2 := fun y => by ring
  have e2 : ∀ y : Fin N → ℝ, (y i - μ) * (y j - μ) = y i * y j - μ * y i - μ * y j + μ ^ 2 :=
    fun y => by ring
  simp only [e1, e2]
  rw [integral_add, integral_sub, integral_add, integral_sub, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul]
  all_goals try exact integrable_of_cont Q hQ _ (by fun_prop)
  have hj : ∫ y, y j ∂Q = μ := by rw [hμdef]; exact exch_mean Q hex j i
  rw [hj]
  have hi : ∫ y, y i ∂Q = μ := rfl
  rw [hi]
  ring

open Classical in
lemma integral_ite_const (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q]
    (A : (Fin N → Bool) → Prop) (a : ℝ) (r : (Fin N → Bool) → ℝ) :
    aaCondExp Q a A (fun ζ _ => r ζ) =
      (∑ ζ, (if A ζ then bernWeight a ζ * r ζ else 0)) / assignProb a A := by
  unfold aaCondExp
  congr 1
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp

end AA

open InterferenceDecision in
theorem solution {N : ℕ} (Q : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q]
    (hQ : BoundedObs Q) (hex : Exchangeable Q) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ ζ : Fin N → Bool, BothArms ζ → ∫ y, gteHat ζ y ∂Q = 0) ∧
    aaCondExp Q a BothArms (fun ζ y => gteHat ζ y) = 0 ∧
    ∀ i j : Fin N, i ≠ j →
      (∀ ζ : Fin N → Bool, BothArms ζ →
        ∫ y, (gteHat ζ y - ∫ y', gteHat ζ y' ∂Q) ^ 2 ∂Q =
          (1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) * (obsVar Q i - obsCov Q i j)) ∧
      (∀ ζ : Fin N → Bool, BothArms2 ζ →
        ∫ y, varHat ζ y ∂Q =
          (1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) * (obsVar Q i - obsCov Q i j)) ∧
      aaCondExp Q a BothArms2 (fun ζ y => varHat ζ y) =
        aaCondVar Q a BothArms2 (fun ζ y => gteHat ζ y) ∧
      aaCondVar Q a BothArms2 (fun ζ y => gteHat ζ y) =
        aaCondExp Q a BothArms2 (fun ζ _ => 1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) *
          (obsVar Q i - obsCov Q i j) := by
  classical
  -- unbiasedness for each ζ
  have hmean : ∀ ζ : Fin N → Bool, BothArms ζ → ∫ y, gteHat ζ y ∂Q = 0 := by
    intro ζ h
    simp only [AA.gte_eq]
    rw [integral_finsetSum _ (fun i _ =>
      (AA.integrable_of_cont Q hQ (fun y : Fin N → ℝ => y i) (by fun_prop)).const_mul _)]
    simp only [integral_const_mul]
    rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i₀⟩⟩
    · simp
    · have : ∀ i, ∫ y, y i ∂Q = ∫ y, y i₀ ∂Q := fun i => AA.exch_mean Q hex i i₀
      simp only [this, ← Finset.sum_mul, AA.sum_c ζ h, zero_mul]
  -- second moment of ĜTE
  have hsq : ∀ i j : Fin N, i ≠ j → ∀ ζ : Fin N → Bool, BothArms ζ →
      ∫ y, gteHat ζ y ^ 2 ∂Q =
        (1 / (nTreat ζ : ℝ) + 1 / (nCtrl ζ : ℝ)) * (obsVar Q i - obsCov Q i j) := by
    intro i j hij ζ h
    simp only [AA.gte_sq_eq]
    rw [AA.quad_moment Q hQ hex i j hij, AA.var_sub_cov Q hQ hex i j, AA.sum_c_sq ζ h]
    rw [← Finset.sum_mul_sum, AA.sum_c ζ h]
    ring
  refine ⟨hmean, AA.condExp_gte_zero Q hQ BothArms AA.permInv_bothArms (fun _ h => h) a,
    fun i j hij => ⟨fun ζ h => ?_, fun ζ h => ?_, ?_, ?_⟩⟩
  · rw [hmean ζ h]; simp only [sub_zero]; exact hsq i j hij ζ h
  · have hB : BothArms ζ := ⟨by have := h.1; omega, by have := h.2; omega⟩
    have e : ∀ y, varHat ζ y = gteHat ζ y ^ 2 - ∑ k, ∑ l, AA.K ζ k l * (y k * y l) := by
      intro y; rw [← AA.quad_eq ζ hB y]; ring
    simp only [e]
    rw [integral_sub, hsq i j hij ζ hB, AA.quad_moment Q hQ hex i j hij, AA.K_diag_sum ζ h,
      AA.K_total_sum ζ h]
    · ring
    · exact AA.integrable_of_cont Q hQ _ ((AA.continuous_gte ζ).pow 2)
    · exact AA.integrable_of_cont Q hQ _ (by
        refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
        fun_prop)
  · exact AA.condExp_var_eq Q hQ BothArms2 AA.permInv_bothArms2 (fun _ h => h) a
  · have hAB1 : ∀ ζ : Fin N → Bool, BothArms2 ζ → BothArms ζ := fun ζ h =>
      ⟨by have := h.1; omega, by have := h.2; omega⟩
    unfold aaCondVar
    rw [AA.condExp_gte_zero Q hQ BothArms2 AA.permInv_bothArms2 hAB1 a, AA.integral_ite_const]
    simp only [sub_zero]
    unfold aaCondExp
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ζ _ => ?_
    split_ifs with h
    · rw [hsq i j hij ζ (hAB1 ζ h)]; ring
    · simp
