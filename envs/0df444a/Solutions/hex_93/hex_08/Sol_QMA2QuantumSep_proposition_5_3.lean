-- Prove2me | solution 1 for QMA2QuantumSep.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:26:50.103506+00:00
-- url     : https://prove2.me/submissions/ed80703a-1b2c-4487-97ab-82d4d94f2043

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel

set_option autoImplicit false

open QMA2QuantumSep Matrix
open scoped ComplexOrder

open Equiv

namespace C53

variable {N : ℕ}

abbrev Ix (N : ℕ) := (Fin N × Fin N) × (Fin N × Fin N)

def sp (p : Ix N) : Fin 4 → Fin N := ![p.1.1, p.1.2, p.2.1, p.2.2]

def un (x : Fin 4 → Fin N) : Ix N := ((x 0, x 1), (x 2, x 3))

lemma sp_un (x : Fin 4 → Fin N) : sp (un x) = x := by
  funext k; fin_cases k <;> rfl

lemma un_sp (p : Ix N) : un (sp p) = p := rfl

def spE (N : ℕ) : Ix N ≃ (Fin 4 → Fin N) where
  toFun := sp
  invFun := un
  left_inv := un_sp
  right_inv := sp_un

lemma sum4 {M : Type*} [AddCommMonoid M] (F : (Fin 4 → Fin N) → M) :
    ∑ x, F x = ∑ x0, ∑ x1, ∑ x2, ∑ x3, F ![x0, x1, x2, x3] := by
  rw [← (spE N).sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def permE (κ : Perm (Fin 4)) : (Fin 4 → Fin N) ≃ (Fin 4 → Fin N) where
  toFun := fun x => x ∘ κ
  invFun := fun x => x ∘ κ.symm
  left_inv := fun x => by funext i; simp
  right_inv := fun x => by funext i; simp

lemma sum_perm {M : Type*} [AddCommMonoid M] (κ : Perm (Fin 4)) (F : (Fin 4 → Fin N) → M) :
    ∑ x, F (x ∘ κ) = ∑ x, F x :=
  (permE κ).sum_comp F

noncomputable def sg (π : Perm (Fin 4)) : ℂ := ((Perm.sign π : ℤ) : ℂ)

lemma sg_mul (π σ : Perm (Fin 4)) : sg (π * σ) = sg π * sg σ := by
  simp [sg, Perm.sign_mul]

lemma sg_sq (σ : Perm (Fin 4)) : sg σ * sg σ = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

lemma sg_inv (σ : Perm (Fin 4)) : sg σ⁻¹ = sg σ := by
  simp [sg, Perm.sign_inv]

noncomputable def G (u w : (Fin 4 → Fin N) → ℂ) (π : Perm (Fin 4)) : ℂ :=
  ∑ x, star (u x) * w (x ∘ π)

noncomputable def T (u w : (Fin 4 → Fin N) → ℂ) : ℂ :=
  ∑ π : Perm (Fin 4), sg π * G u w π

lemma T_right (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) :
    T u (fun x => w (x ∘ σ)) = sg σ * T u w := by
  unfold T
  have key : ∀ π : Perm (Fin 4), sg π * G u (fun x => w (x ∘ σ)) π
      = (fun ρ : Perm (Fin 4) => sg (ρ * σ⁻¹) * G u w ρ) (π * σ) := by
    intro π
    simp only [mul_inv_cancel_right]
    rfl
  rw [Finset.sum_congr rfl (fun π _ => key π)]
  rw [Fintype.sum_equiv (Equiv.mulRight σ) (fun π => (fun ρ => sg (ρ * σ⁻¹) * G u w ρ) (π * σ))
    (fun ρ => sg (ρ * σ⁻¹) * G u w ρ) (fun π => rfl)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [sg_mul, sg_inv]
  ring

lemma T_left (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) :
    T (fun x => u (x ∘ σ)) w = sg σ * T u w := by
  unfold T
  have hG : ∀ π : Perm (Fin 4), G (fun x => u (x ∘ σ)) w π = G u w (σ⁻¹ * π) := by
    intro π
    unfold G
    rw [← sum_perm σ⁻¹]
    apply Finset.sum_congr rfl
    intro x _
    have e1 : (x ∘ ⇑σ⁻¹) ∘ ⇑σ = x := by funext i; simp
    have e2 : (x ∘ ⇑σ⁻¹) ∘ ⇑π = x ∘ ⇑(σ⁻¹ * π) := by funext i; simp
    show star (u ((x ∘ ⇑σ⁻¹) ∘ ⇑σ)) * w ((x ∘ ⇑σ⁻¹) ∘ ⇑π) = _
    rw [e1, e2]
  have key : ∀ π : Perm (Fin 4), sg π * G (fun x => u (x ∘ σ)) w π
      = (fun ρ : Perm (Fin 4) => sg (σ * ρ) * G u w ρ) (σ⁻¹ * π) := by
    intro π
    simp only [hG, mul_inv_cancel_left]
  rw [Finset.sum_congr rfl (fun π _ => key π)]
  rw [Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) (fun π => (fun ρ => sg (σ * ρ) * G u w ρ) (σ⁻¹ * π))
    (fun ρ => sg (σ * ρ) * G u w ρ) (fun π => rfl)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [sg_mul]
  ring


lemma T_lin_left (u1 u2 w : (Fin 4 → Fin N) → ℂ) :
    T (fun x => (u1 x - u2 x) / 2) w = (T u1 w - T u2 w) / 2 := by
  unfold T G
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro π _
  rw [← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [star_div₀, star_sub]
  simp only [star_ofNat]
  ring

lemma T_lin_right (u w1 w2 : (Fin 4 → Fin N) → ℂ) :
    T u (fun x => (w1 x - w2 x) / 2) = (T u w1 - T u w2) / 2 := by
  unfold T G
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro π _
  rw [← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma T_anti_left (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) (hσ : sg σ = -1) :
    T (fun x => (u x - u (x ∘ σ)) / 2) w = T u w := by
  rw [T_lin_left u (fun x => u (x ∘ σ)) w, T_left, hσ]
  ring

lemma T_anti_right (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) (hσ : sg σ = -1) :
    T u (fun x => (w x - w (x ∘ σ)) / 2) = T u w := by
  rw [T_lin_right u w (fun x => w (x ∘ σ)), T_right, hσ]
  ring

def reps : Fin 6 → Perm (Fin 4) :=
  ![1, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 0 2 * swap 1 3]

def hs : Fin 4 → Perm (Fin 4) :=
  ![1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3]

set_option maxRecDepth 10000 in
lemma phi_inj : Function.Injective (fun p : Fin 6 × Fin 4 => reps p.1 * hs p.2) := by
  decide

lemma phi_bij : Function.Bijective (fun p : Fin 6 × Fin 4 => reps p.1 * hs p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨phi_inj, ?_⟩
  simp [Fintype.card_perm]
  decide

lemma sg_swap {i j : Fin 4} (h : i ≠ j) : sg (swap i j) = -1 := by
  simp [sg, Perm.sign_swap h]

lemma coset (w : (Fin 4 → Fin N) → ℂ) (h01 : ∀ x, w (x ∘ swap 0 1) = - w x)
    (h23 : ∀ x, w (x ∘ swap 2 3) = - w x) :
    T w w = 4 * ∑ g : Fin 6, sg (reps g) * G w w (reps g) := by
  have hh : ∀ (h : Fin 4) (x : Fin 4 → Fin N), w (x ∘ hs h) = sg (hs h) * w x := by
    intro h x
    fin_cases h
    · simp [hs, sg]
    · simp only [hs]
      show w (x ∘ ⇑(swap (0 : Fin 4) 1)) = sg (swap 0 1) * w x
      rw [h01, sg_swap (by decide)]; ring
    · simp only [hs]
      show w (x ∘ ⇑(swap (2 : Fin 4) 3)) = sg (swap 2 3) * w x
      rw [h23, sg_swap (by decide)]; ring
    · simp only [hs]
      show w (x ∘ ⇑((swap (0 : Fin 4) 1 * swap 2 3 : Perm (Fin 4)))) = sg (swap 0 1 * swap 2 3) * w x
      have : x ∘ ⇑((swap (0 : Fin 4) 1 * swap 2 3 : Perm (Fin 4))) =
          (x ∘ ⇑(swap (0 : Fin 4) 1)) ∘ ⇑(swap (2 : Fin 4) 3) := by
        funext i; simp
      rw [this, h23, h01, sg_mul, sg_swap (by decide), sg_swap (by decide)]; ring
  have hG : ∀ (g : Fin 6) (h : Fin 4),
      sg (reps g * hs h) * G w w (reps g * hs h) = sg (reps g) * G w w (reps g) := by
    intro g h
    have : G w w (reps g * hs h) = sg (hs h) * G w w (reps g) := by
      unfold G
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have e : x ∘ ⇑(reps g * hs h) = (x ∘ ⇑(reps g)) ∘ ⇑(hs h) := by funext i; simp
      rw [e, hh]; ring
    rw [this, sg_mul]
    have := sg_sq (hs h)
    linear_combination (sg (reps g) * G w w (reps g)) * this
  unfold T
  rw [← phi_bij.sum_comp (fun π => sg π * G w w π)]
  rw [Fintype.sum_prod_type]
  simp only [hG]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp [Finset.sum_const]


def W (f g : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) : ℂ := f (x 0, x 1) * g (x 2, x 3)

lemma reorder (κv : Fin 4 → Fin 4) (hκ : Function.Bijective κv) (F : (Fin 4 → Fin N) → ℂ) :
    ∑ x, F x = ∑ y0, ∑ y1, ∑ y2, ∑ y3, F (![y0, y1, y2, y3] ∘ κv) := by
  rw [← sum_perm (Equiv.ofBijective κv hκ) F, sum4]
  rfl

lemma sos_nonneg (K : Fin N → Fin N → Fin N → ℂ) :
    0 ≤ (∑ o1, ∑ o2, ∑ i, ∑ j, K o1 o2 i * star (K o1 o2 j)).re := by
  have h : ∀ o1 o2, ∑ i, ∑ j, K o1 o2 i * star (K o1 o2 j) =
      (∑ i, K o1 o2 i) * star (∑ j, K o1 o2 j) := by
    intro o1 o2
    rw [star_sum, Finset.sum_mul_sum]
  simp only [h, Complex.re_sum]
  apply Finset.sum_nonneg; intro o1 _
  apply Finset.sum_nonneg; intro o2 _
  rw [Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

lemma cross02 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 0 2)).re := by
  unfold G
  rw [reorder ![2, 0, 3, 1] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![2, 0, 3, 1])) *
        W f g ((![y0, y1, y2, y3] ∘ ![2, 0, 3, 1]) ∘ ⇑(swap (0 : Fin 4) 2)) =
      (star (f (y2, y0)) * g (y2, y1)) * star (star (f (y3, y0)) * g (y3, y1)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (i, o1)) * g (i, o2))


lemma cross03 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 0 3)).re := by
  unfold G
  rw [reorder ![2, 0, 1, 3] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![2, 0, 1, 3])) *
        W f g ((![y0, y1, y2, y3] ∘ ![2, 0, 1, 3]) ∘ ⇑(swap (0 : Fin 4) 3)) =
      (star (f (y2, y0)) * g (y1, y2)) * star (star (f (y3, y0)) * g (y1, y3)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (i, o1)) * g (o2, i))

lemma cross12 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 1 2)).re := by
  unfold G
  rw [reorder ![0, 2, 3, 1] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![0, 2, 3, 1])) *
        W f g ((![y0, y1, y2, y3] ∘ ![0, 2, 3, 1]) ∘ ⇑(swap (1 : Fin 4) 2)) =
      (star (f (y0, y2)) * g (y2, y1)) * star (star (f (y0, y3)) * g (y3, y1)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (o1, i)) * g (i, o2))

lemma cross13 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 1 3)).re := by
  unfold G
  rw [reorder ![0, 2, 1, 3] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![0, 2, 1, 3])) *
        W f g ((![y0, y1, y2, y3] ∘ ![0, 2, 1, 3]) ∘ ⇑(swap (1 : Fin 4) 3)) =
      (star (f (y0, y2)) * g (y1, y2)) * star (star (f (y0, y3)) * g (y1, y3)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (o1, i)) * g (o2, i))

lemma G_le (w : (Fin 4 → Fin N) → ℂ) (π : Perm (Fin 4)) :
    (G w w π).re ≤ ∑ x, Complex.normSq (w x) := by
  unfold G
  rw [Complex.re_sum]
  have h1 : ∀ x, (star (w x) * w (x ∘ π)).re ≤
      (Complex.normSq (w x) + Complex.normSq (w (x ∘ π))) / 2 := by
    intro x
    have := Complex.normSq_nonneg (w x - w (x ∘ π))
    rw [Complex.normSq_sub] at this
    have e : (star (w x) * w (x ∘ π)).re = (w x * (starRingEnd ℂ) (w (x ∘ π))).re := by
      rw [Complex.star_def]
      simp [Complex.mul_re]
    rw [e]
    linarith
  calc ∑ x, (star (w x) * w (x ∘ π)).re
      ≤ ∑ x, (Complex.normSq (w x) + Complex.normSq (w (x ∘ π))) / 2 :=
        Finset.sum_le_sum (fun x _ => h1 x)
    _ = ∑ x, Complex.normSq (w x) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib,
          sum_perm π (fun x => Complex.normSq (w x))]
        ring

lemma G_one (w : (Fin 4 → Fin N) → ℂ) :
    (G w w 1).re = ∑ x, Complex.normSq (w x) := by
  unfold G
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Perm.coe_one, Function.comp_id]
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp


noncomputable def asym (f : Fin N × Fin N → ℂ) : Fin N × Fin N → ℂ := fun q => (f q - f q.swap) / 2

lemma asym_swap (f : Fin N × Fin N → ℂ) (q : Fin N × Fin N) : asym f q.swap = - asym f q := by
  simp only [asym, Prod.swap_swap]; ring

lemma normSq_asym_le (f : Fin N × Fin N → ℂ) :
    ∑ q, Complex.normSq (asym f q) ≤ ∑ q, Complex.normSq (f q) := by
  have h1 : ∀ q, Complex.normSq (asym f q) ≤
      (Complex.normSq (f q) + Complex.normSq (f q.swap)) / 2 := by
    intro q
    have hp := Complex.normSq_add (f q) (f q.swap)
    have hm := Complex.normSq_sub (f q) (f q.swap)
    have h0 := Complex.normSq_nonneg (f q + f q.swap)
    have e : Complex.normSq (asym f q) = Complex.normSq (f q - f q.swap) / 4 := by
      simp only [asym, Complex.normSq_div]
      norm_num
    rw [e]
    linarith
  have hs : ∑ q : Fin N × Fin N, Complex.normSq (f q.swap) = ∑ q, Complex.normSq (f q) :=
    Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) (fun q => Complex.normSq (f q))
  calc ∑ q, Complex.normSq (asym f q)
      ≤ ∑ q, (Complex.normSq (f q) + Complex.normSq (f q.swap)) / 2 :=
        Finset.sum_le_sum (fun q _ => h1 q)
    _ = ∑ q, Complex.normSq (f q) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hs]; ring

lemma normSq_W (f g : Fin N × Fin N → ℂ) :
    ∑ x, Complex.normSq (W f g x) =
      (∑ q, Complex.normSq (f q)) * (∑ q, Complex.normSq (g q)) := by
  rw [sum4, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x0 _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x1 _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x2 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x3 _
  simp only [W, Complex.normSq_mul]
  rfl

lemma W_comp01 (f g : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 0 1) = f (x 1, x 0) * g (x 2, x 3) := by
  simp [W, swap_apply_def]

lemma W_comp23 (f g : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 2 3) = f (x 0, x 1) * g (x 3, x 2) := by
  simp [W, swap_apply_def]

lemma W_asym_left (f g : Fin N × Fin N → ℂ) :
    W (asym f) g = fun x => (W f g x - W f g (x ∘ swap 0 1)) / 2 := by
  funext x
  rw [W_comp01]
  simp only [W, asym, Prod.swap_prod_mk]
  ring

lemma W_asym_right (f g : Fin N × Fin N → ℂ) :
    W f (asym g) = fun x => (W f g x - W f g (x ∘ swap 2 3)) / 2 := by
  funext x
  rw [W_comp23]
  simp only [W, asym, Prod.swap_prod_mk]
  ring

lemma W_swap01 (f g : Fin N × Fin N → ℂ) (hf : ∀ q, f q.swap = - f q) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 0 1) = - W f g x := by
  rw [W_comp01]
  have := hf (x 0, x 1)
  simp only [Prod.swap_prod_mk] at this
  rw [this]; simp only [W]; ring

lemma W_swap23 (f g : Fin N × Fin N → ℂ) (hg : ∀ q, g q.swap = - g q) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 2 3) = - W f g x := by
  rw [W_comp23]
  have := hg (x 2, x 3)
  simp only [Prod.swap_prod_mk] at this
  rw [this]; simp only [W]; ring

lemma T_expand (w : (Fin 4 → Fin N) → ℂ) (h01 : ∀ x, w (x ∘ swap 0 1) = - w x)
    (h23 : ∀ x, w (x ∘ swap 2 3) = - w x) :
    T w w = 4 * (G w w 1 - G w w (swap 0 2) - G w w (swap 0 3) - G w w (swap 1 2)
      - G w w (swap 1 3) + G w w (swap 0 2 * swap 1 3)) := by
  rw [coset w h01 h23, Fin.sum_univ_six]
  have r0 : reps 0 = 1 := rfl
  have r1 : reps 1 = swap 0 2 := rfl
  have r2 : reps 2 = swap 0 3 := rfl
  have r3 : reps 3 = swap 1 2 := rfl
  have r4 : reps 4 = swap 1 3 := rfl
  have r5 : reps 5 = swap 0 2 * swap 1 3 := rfl
  rw [r0, r1, r2, r3, r4, r5, sg_mul, sg_swap (by decide), sg_swap (by decide),
    sg_swap (by decide), sg_swap (by decide)]
  have hone : sg (1 : Perm (Fin 4)) = 1 := by simp [sg]
  rw [hone]
  ring

lemma core (α β : Fin N × Fin N → ℂ) :
    (T (W α β) (W α β)).re ≤ 8 * ((∑ q, Complex.normSq (α q)) * (∑ q, Complex.normSq (β q))) := by
  have hs01 : sg (swap (0 : Fin 4) 1) = -1 := sg_swap (by decide)
  have hs23 : sg (swap (2 : Fin 4) 3) = -1 := sg_swap (by decide)
  have step1 : T (W α β) (W α β) = T (W (asym α) (asym β)) (W (asym α) (asym β)) := by
    have e1 : T (W (asym α) β) (W α β) = T (W α β) (W α β) := by
      have := T_anti_left (W α β) (W α β) (swap 0 1) hs01
      rw [← W_asym_left α β] at this
      exact this
    have e2 : T (W (asym α) (asym β)) (W α β) = T (W (asym α) β) (W α β) := by
      have := T_anti_left (W (asym α) β) (W α β) (swap 2 3) hs23
      rw [← W_asym_right (asym α) β] at this
      exact this
    have e3 : T (W (asym α) (asym β)) (W (asym α) β) = T (W (asym α) (asym β)) (W α β) := by
      have := T_anti_right (W (asym α) (asym β)) (W α β) (swap 0 1) hs01
      rw [← W_asym_left α β] at this
      exact this
    have e4 : T (W (asym α) (asym β)) (W (asym α) (asym β)) =
        T (W (asym α) (asym β)) (W (asym α) β) := by
      have := T_anti_right (W (asym α) (asym β)) (W (asym α) β) (swap 2 3) hs23
      rw [← W_asym_right (asym α) β] at this
      exact this
    rw [e4, e3, e2, e1]
  have h01 := W_swap01 (asym α) (asym β) (asym_swap α)
  have h23 := W_swap23 (asym α) (asym β) (asym_swap β)
  rw [step1, T_expand _ h01 h23]
  have c02 := cross02 (asym α) (asym β)
  have c03 := cross03 (asym α) (asym β)
  have c12 := cross12 (asym α) (asym β)
  have c13 := cross13 (asym α) (asym β)
  have g1 := G_one (W (asym α) (asym β))
  have g5 := G_le (W (asym α) (asym β)) (swap 0 2 * swap 1 3)
  have hS := normSq_W (asym α) (asym β)
  have hNa := normSq_asym_le α
  have hNb := normSq_asym_le β
  have hNa0 : 0 ≤ ∑ q, Complex.normSq (asym α q) :=
    Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg _)
  have hNb0 : 0 ≤ ∑ q, Complex.normSq (asym β q) :=
    Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg _)
  have hprod : (∑ q, Complex.normSq (asym α q)) * (∑ q, Complex.normSq (asym β q)) ≤
      (∑ q, Complex.normSq (α q)) * (∑ q, Complex.normSq (β q)) :=
    mul_le_mul hNa hNb hNb0 (le_trans hNa0 hNa)
  have hre : ∀ z : ℂ, ((4 : ℂ) * z).re = 4 * z.re := by
    intro z; simp [Complex.mul_re]
  rw [hre]
  simp only [Complex.add_re, Complex.sub_re]
  linarith

noncomputable def PiA (N : ℕ) : Matrix (Ix N) (Ix N) ℂ := fun p p' =>
  (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * (if sp p ∘ ⇑π = sp p' then 1 else 0)

lemma pick (v : Ix N → ℂ) (y : Fin 4 → Fin N) :
    ∑ p' : Ix N, (if y = sp p' then (1 : ℂ) else 0) * v p' = v (un y) := by
  have h : ∀ p' : Ix N, (if y = sp p' then (1 : ℂ) else 0) * v p' =
      if p' = un y then v p' else 0 := by
    intro p'
    by_cases h1 : p' = un y
    · subst h1; rw [sp_un]; simp
    · have h2 : y ≠ sp p' := by
        intro h2; apply h1; rw [h2, un_sp]
      simp [h1, h2]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma quad_PiA (α β : Fin N × Fin N → ℂ) :
    star (fun i : Ix N => α i.1 * β i.2) ⬝ᵥ (PiA N).mulVec (fun i : Ix N => α i.1 * β i.2) =
      T (W α β) (W α β) / 24 := by
  set v : Ix N → ℂ := fun i => α i.1 * β i.2 with hv
  have hrow : ∀ p : Ix N, (PiA N).mulVec v p =
      (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * v (un (sp p ∘ ⇑π)) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, PiA]
    calc ∑ p' : Ix N, (1 / 24 : ℂ) * (∑ π : Perm (Fin 4),
            sg π * (if sp p ∘ ⇑π = sp p' then 1 else 0)) * v p'
        = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π *
            ∑ p' : Ix N, (if sp p ∘ ⇑π = sp p' then 1 else 0) * v p' := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro π _
          apply Finset.sum_congr rfl; intro p' _
          ring
      _ = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * v (un (sp p ∘ ⇑π)) := by
          simp only [pick]
  have hW : ∀ x : Fin 4 → Fin N, v (un x) = W α β x := fun x => rfl
  simp only [dotProduct, Pi.star_apply, hrow]
  rw [← (spE N).symm.sum_comp]
  have e : ∀ x : Fin 4 → Fin N, (spE N).symm x = un x := fun x => rfl
  simp only [e, sp_un, hW]
  unfold T G
  rw [Finset.sum_div]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro π _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  ring



lemma mulVec_PiA (y : Ix N → ℂ) (p : Ix N) :
    (PiA N).mulVec y p = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * y (un (sp p ∘ ⇑π)) := by
  simp only [Matrix.mulVec, dotProduct, PiA]
  calc ∑ p' : Ix N, (1 / 24 : ℂ) * (∑ π : Perm (Fin 4),
          sg π * (if sp p ∘ ⇑π = sp p' then 1 else 0)) * y p'
      = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π *
          ∑ p' : Ix N, (if sp p ∘ ⇑π = sp p' then 1 else 0) * y p' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro π _
        apply Finset.sum_congr rfl; intro p' _
        ring
    _ = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * y (un (sp p ∘ ⇑π)) := by
        simp only [pick]

lemma star_sg (σ : Perm (Fin 4)) : star (sg σ) = sg σ := by
  simp [sg]

lemma PiA_norm (y : Ix N → ℂ) :
    ∑ p, (PiA N).mulVec y p * star ((PiA N).mulVec y p) =
      T (fun x => y (un x)) (fun x => y (un x)) / 24 := by
  simp only [mulVec_PiA]
  rw [← (spE N).symm.sum_comp]
  have e : ∀ x : Fin 4 → Fin N, (spE N).symm x = un x := fun x => rfl
  simp only [e, sp_un]
  have h1 : ∀ x : Fin 4 → Fin N,
      (1 / 24 : ℂ) * (∑ π : Perm (Fin 4), sg π * y (un (x ∘ ⇑π))) *
        star ((1 / 24 : ℂ) * ∑ σ : Perm (Fin 4), sg σ * y (un (x ∘ ⇑σ))) =
      (1 / 576 : ℂ) * ∑ σ : Perm (Fin 4), sg σ * ∑ π : Perm (Fin 4),
        sg π * (star (y (un (x ∘ ⇑σ))) * y (un (x ∘ ⇑π))) := by
    intro x
    rw [star_mul', star_sum]
    simp only [star_mul', star_sg]
    rw [show star (1 / 24 : ℂ) = 1 / 24 by simp]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro π _
    ring
  simp only [h1]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Perm (Fin 4), ∑ x : Fin 4 → Fin N, sg σ * ∑ π : Perm (Fin 4),
      sg π * (star (y (un (x ∘ ⇑σ))) * y (un (x ∘ ⇑π))) =
        sg σ * T (fun x => y (un (x ∘ ⇑σ))) (fun x => y (un x)) := by
    intro σ
    rw [← Finset.mul_sum]
    congr 1
    unfold T G
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro π _
    rw [Finset.mul_sum]
  simp only [h2]
  have h3 : ∀ σ : Perm (Fin 4), sg σ * T (fun x => y (un (x ∘ ⇑σ))) (fun x => y (un x)) =
      T (fun x => y (un x)) (fun x => y (un x)) := by
    intro σ
    rw [T_left (fun x => y (un x)) (fun x => y (un x)) σ, ← mul_assoc, sg_sq, one_mul]
  simp only [h3]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp only [Nat.factorial, nsmul_eq_mul]
  push_cast
  ring


lemma PiA_bound (α β : Fin N × Fin N → ℂ) :
    ∑ p, Complex.normSq ((PiA N).mulVec (fun i : Ix N => α i.1 * β i.2) p) ≤
      (1 / 3) * ((∑ q, Complex.normSq (α q)) * (∑ q, Complex.normSq (β q))) := by
  have h := PiA_norm (N := N) (fun i : Ix N => α i.1 * β i.2)
  have hW : (fun x : Fin 4 → Fin N => (fun i : Ix N => α i.1 * β i.2) (un x)) = W α β := rfl
  rw [hW] at h
  have hc := core α β
  have e : ∑ p, Complex.normSq ((PiA N).mulVec (fun i : Ix N => α i.1 * β i.2) p) =
      (∑ p, (PiA N).mulVec (fun i : Ix N => α i.1 * β i.2) p *
        star ((PiA N).mulVec (fun i : Ix N => α i.1 * β i.2) p)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.star_def, Complex.mul_conj]
    simp
  rw [e, h]
  have : (T (W α β) (W α β) / 24).re = (T (W α β) (W α β)).re / 24 := by simp
  rw [this]
  linarith

end C53

namespace P53

variable {D : ℕ}

abbrev I (D : ℕ) := (Fin D × Fin D) × Work D 0

noncomputable def hh : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

noncomputable def hd (c c' : Bool) : ℂ := if c = true ∧ c' = true then -hh else hh

lemma hh_sq : hh * hh = 1 / 2 := by
  unfold hh
  rw [← Complex.ofReal_mul]
  have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [this]; push_cast; ring

lemma star_hh : star hh = hh := by
  unfold hh; rw [Complex.star_def, Complex.conj_ofReal]

lemma hd_sum (b b' : Bool) :
    ∑ c : Bool, hd b c * star (hd b' c) = if b = b' then 1 else 0 := by
  rw [Fintype.sum_bool]
  cases b <;> cases b' <;> simp [hd, star_hh, star_neg] <;> linear_combination 2 * hh_sq

noncomputable def V0 : Matrix (I D) (I D) ℂ := fun r m =>
  if r.1 = m.2.1.2 ∧ r.2.1.2 = m.1 ∧ r.2.2 = m.2.2 then hd r.2.1.1 m.2.1.1 else 0

noncomputable def V1 : Matrix (I D) (I D) ℂ := fun r m =>
  if r.1 = m.1 ∧ r.2.1.2 = m.2.1.2 ∧ r.2.2 = m.2.2 then hd r.2.1.1 m.2.1.1 else 0

lemma sum_V0 (r : I D) (g : I D → ℂ) :
    ∑ m, V0 r m * g m = ∑ c : Bool, hd r.2.1.1 c * g (r.2.1.2, ((c, r.1), r.2.2)) := by
  have h : ∀ m : I D, V0 r m * g m = ∑ c : Bool,
      if m = (r.2.1.2, ((c, r.1), r.2.2)) then hd r.2.1.1 c * g m else 0 := by
    intro m
    obtain ⟨m1, ⟨⟨mc, mz⟩, mk⟩⟩ := m
    simp only [V0]
    by_cases hc : r.1 = mz ∧ r.2.1.2 = m1 ∧ r.2.2 = mk
    · obtain ⟨h1, h2, h3⟩ := hc
      subst h1 h2 h3
      rw [if_pos ⟨rfl, rfl, rfl⟩, Fintype.sum_bool]
      cases mc <;> simp
    · rw [if_neg hc, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      intro he
      apply hc
      simp only [Prod.mk.injEq] at he
      exact ⟨he.2.1.2.symm, he.1.symm, he.2.2.symm⟩
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_ite_eq']
  simp

lemma sum_V1 (r : I D) (g : I D → ℂ) :
    ∑ m, V1 r m * g m = ∑ c : Bool, hd r.2.1.1 c * g (r.1, ((c, r.2.1.2), r.2.2)) := by
  have h : ∀ m : I D, V1 r m * g m = ∑ c : Bool,
      if m = (r.1, ((c, r.2.1.2), r.2.2)) then hd r.2.1.1 c * g m else 0 := by
    intro m
    obtain ⟨m1, ⟨⟨mc, mz⟩, mk⟩⟩ := m
    simp only [V1]
    by_cases hc : r.1 = m1 ∧ r.2.1.2 = mz ∧ r.2.2 = mk
    · obtain ⟨h1, h2, h3⟩ := hc
      subst h1 h2 h3
      rw [if_pos ⟨rfl, rfl, rfl⟩, Fintype.sum_bool]
      cases mc <;> simp
    · rw [if_neg hc, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      intro he
      apply hc
      simp only [Prod.mk.injEq] at he
      exact ⟨he.1.symm, he.2.1.2.symm, he.2.2.symm⟩
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_ite_eq']
  simp

lemma V0_unitary : (V0 : Matrix (I D) (I D) ℂ) ∈ Matrix.unitaryGroup (I D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext r r'
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply]
  rw [sum_V0 r (fun m => star (V0 r' m))]
  simp only [V0]
  obtain ⟨w, ⟨⟨c, z⟩, k⟩⟩ := r
  obtain ⟨w', ⟨⟨c', z'⟩, k'⟩⟩ := r'
  simp only
  by_cases h : w' = w ∧ z' = z ∧ k' = k
  · obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    simp only [and_self, if_true]
    rw [hd_sum]
    by_cases hc : c = c'
    · subst hc; simp
    · rw [if_neg hc, Matrix.one_apply_ne]
      intro he; apply hc; simp only [Prod.mk.injEq] at he; exact he.2.1.1
  · rw [Matrix.one_apply_ne]
    · apply Finset.sum_eq_zero
      intro b _
      rw [if_neg, star_zero, mul_zero]
      intro h'; exact h ⟨h'.1, h'.2.1, h'.2.2⟩
    · intro he; apply h; simp only [Prod.mk.injEq] at he
      exact ⟨he.1.symm, he.2.1.2.symm, he.2.2.symm⟩

lemma V1_unitary : (V1 : Matrix (I D) (I D) ℂ) ∈ Matrix.unitaryGroup (I D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext r r'
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply]
  rw [sum_V1 r (fun m => star (V1 r' m))]
  simp only [V1]
  obtain ⟨w, ⟨⟨c, z⟩, k⟩⟩ := r
  obtain ⟨w', ⟨⟨c', z'⟩, k'⟩⟩ := r'
  simp only
  by_cases h : w' = w ∧ z' = z ∧ k' = k
  · obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    simp only [and_self, if_true]
    rw [hd_sum]
    by_cases hc : c = c'
    · subst hc; simp
    · rw [if_neg hc, Matrix.one_apply_ne]
      intro he; apply hc; simp only [Prod.mk.injEq] at he; exact he.2.1.1
  · rw [Matrix.one_apply_ne]
    · apply Finset.sum_eq_zero
      intro b _
      rw [if_neg, star_zero, mul_zero]
      intro h'; exact h ⟨h'.1, h'.2.1, h'.2.2⟩
    · intro he; apply h; simp only [Prod.mk.injEq] at he
      exact ⟨he.1.symm, he.2.1.2.symm, he.2.2.symm⟩


lemma sum_V0_col (col : I D) (g : I D → ℂ) :
    ∑ m, g m * V0 m col = ∑ c : Bool, g (col.2.1.2, ((c, col.1), col.2.2)) * hd c col.2.1.1 := by
  have h : ∀ m : I D, g m * V0 m col = ∑ c : Bool,
      if m = (col.2.1.2, ((c, col.1), col.2.2)) then g m * hd c col.2.1.1 else 0 := by
    intro m
    obtain ⟨m1, ⟨⟨mc, mz⟩, mk⟩⟩ := m
    simp only [V0]
    by_cases hc : m1 = col.2.1.2 ∧ mz = col.1 ∧ mk = col.2.2
    · obtain ⟨h1, h2, h3⟩ := hc
      subst h1 h2 h3
      rw [if_pos ⟨rfl, rfl, rfl⟩, Fintype.sum_bool]
      cases mc <;> simp
    · rw [if_neg (fun h' => hc ⟨h'.1, h'.2.1, h'.2.2⟩), mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      intro he
      apply hc
      simp only [Prod.mk.injEq] at he
      exact ⟨he.1, he.2.1.2, he.2.2⟩
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_ite_eq']
  simp

noncomputable def accM : Matrix (I D) (I D) ℂ := fun r m => if r = m ∧ r.2.1.1 = true then 1 else 0

lemma accM_proj : (accM : Matrix (I D) (I D) ℂ).IsHermitian ∧
    (accM : Matrix (I D) (I D) ℂ) * accM = accM := by
  constructor
  · ext r m
    simp only [Matrix.conjTranspose_apply, accM]
    by_cases h : r = m
    · subst h; split_ifs <;> simp
    · rw [if_neg (fun h' => h h'.1.symm), if_neg (fun h' => h h'.1)]; simp
  · ext r m
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single r]
    · simp only [accM]
      by_cases h : r = m
      · subst h; split_ifs <;> simp_all
      · simp [h]
    · intro b _ hb
      simp only [accM]
      rw [if_neg (fun h' => hb h'.1.symm), zero_mul]
    · simp

noncomputable def Vseq : ℕ → Matrix (I D) (I D) ℂ := fun n =>
  if n = 0 then V0 else if n = 1 then V1 else 1

lemma Vseq_unitary (n : ℕ) : (Vseq n : Matrix (I D) (I D) ℂ) ∈ Matrix.unitaryGroup (I D) ℂ := by
  unfold Vseq
  split_ifs
  · exact V0_unitary
  · exact V1_unitary
  · exact one_mem _

noncomputable abbrev verif (hD : 1 ≤ D) : QMA2QueryVerifier D D D 1 where
  W := 0
  init := ((false, (⟨0, hD⟩, ⟨0, hD⟩)), 0)
  V := Vseq
  V_unitary := Vseq_unitary
  acc := accM
  acc_proj := accM_proj

noncomputable def Oext (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : Matrix (I D) (I D) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (Matrix.kroneckerMap (· * ·) (oracleU P) (1 : Matrix (Fin 1) (Fin 1) ℂ))

def init0 (hD : 1 ≤ D) : Work D 0 := ((false, (⟨0, hD⟩, ⟨0, hD⟩)), 0)

lemma evol_eq (hD : 1 ≤ D) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (verif hD).evol P = V1 * Oext P * V0 := by
  rfl

lemma col_eq (hD : 1 ≤ D) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (r : I D)
    (b : Fin D × Fin D) :
    (V1 * Oext P * V0 : Matrix (I D) (I D) ℂ) r (b, init0 hD) =
      (if r.1 = (⟨0, hD⟩, ⟨0, hD⟩) then (1 : ℂ) else 0) *
        (if r.2.1.1 = true then P r.2.1.2 b else (if r.2.1.2 = b then 1 else 0) - P r.2.1.2 b) := by
  rw [Matrix.mul_apply, sum_V0_col]
  simp only [Matrix.mul_apply]
  simp only [sum_V1]
  simp only [init0, Oext, Matrix.kroneckerMap_apply, oracleU, Matrix.add_apply,
    Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply, Fintype.sum_bool]
  obtain ⟨w, ⟨⟨c, z⟩, k⟩⟩ := r
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
  simp only [Matrix.single_apply]
  cases c <;> simp [hd] <;> split_ifs <;> simp_all <;>
    first
    | linear_combination (2 - 2 * P b b) * hh_sq
    | linear_combination (2 * P z b) * hh_sq
    | linear_combination (2 * P b b) * hh_sq


lemma accE' (E : Matrix (I D) (I D) ℂ) (r m : I D) :
    ∑ j, accM r j * E j m = if r.2.1.1 = true then E r m else 0 := by
  rw [Finset.sum_eq_single r]
  · simp only [accM, true_and]
    split_ifs <;> simp
  · intro b _ hb
    simp only [accM]
    rw [if_neg (fun h => hb h.1.symm), zero_mul]
  · simp

lemma trace_form (E : Matrix (I D) (I D) ℂ) (ρ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (i0 : Work D 0) :
    (accM * E * Matrix.kroneckerMap (· * ·) ρ (Matrix.single i0 i0 (1 : ℂ)) * Eᴴ).trace =
      ∑ r : I D, ∑ a, ∑ a', (if r.2.1.1 = true then E r (a', i0) else 0) * ρ a' a *
        star (E r (a, i0)) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, accE']
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single i0]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a' _
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb
      have : ¬ (i0 = b) := fun h => hb h.symm
      simp [this]
    · simp
  · intro b _ hb
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro m' _
    have : ¬ (i0 = b) := fun h => hb h.symm
    simp [this]
  · simp

lemma accept_eq (hD : 1 ≤ D) (P ρ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (verif hD).acceptProb P ρ = (∑ z, ∑ a, ∑ a', P z a * ρ a a' * star (P z a')).re := by
  unfold QVerifier.acceptProb
  rw [evol_eq]
  have hinit : (verif hD).init = init0 hD := rfl
  have hacc : (verif hD).acc = accM := rfl
  rw [hinit, hacc, trace_form]
  congr 1
  simp only [col_eq]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, hD⟩, ⟨0, hD⟩)]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, zero_mul, Finset.sum_const_zero,
      add_zero]
    apply Finset.sum_congr rfl
    intro z _
    have h1 : Fintype.card (Fin (0 + 1)) = 1 := rfl
    rw [Finset.sum_const, Finset.card_univ, h1, one_smul, Finset.sum_comm]
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro x _
    simp [hw]
  · simp


lemma piMinus_eq (d : ℕ) : piMinus d = C53.PiA d := by
  ext p p'
  simp only [piMinus, antiProj, permOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    C53.PiA, C53.sg]
  have h4 : ((Nat.factorial 4 : ℕ) : ℂ) = 24 := by norm_num [Nat.factorial]
  rw [h4]
  rfl

def enc {d : ℕ} (h : d * d ≤ D) (a : Fin d × Fin d) : Fin D :=
  ⟨a.1.val * d + a.2.val, by
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    have : a.1.val * d + a.2.val < (a.1.val + 1) * d := by nlinarith
    have : (a.1.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
    omega⟩

lemma embedIdx_enc {d : ℕ} (h : d * d ≤ D) (a : Fin d × Fin d) :
    embedIdx d D (enc h a) = some a := by
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have hd : 0 < d := by omega
  unfold embedIdx
  have hlt : (enc h a : ℕ) < d * d := by
    show a.1.val * d + a.2.val < d * d
    have : a.1.val * d + a.2.val < (a.1.val + 1) * d := by nlinarith
    have : (a.1.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
    omega
  rw [dif_pos hlt]
  congr 1
  ext
  · show (a.1.val * d + a.2.val) / d = a.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h2, zero_add]
  · show (a.1.val * d + a.2.val) % d = a.2.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

lemma embedIdx_some {d : ℕ} (h : d * d ≤ D) (i : Fin D) (a : Fin d × Fin d)
    (hi : embedIdx d D i = some a) : i = enc h a := by
  unfold embedIdx at hi
  split_ifs at hi with hlt
  simp only [Option.some.injEq] at hi
  subst hi
  ext
  show (i : ℕ) = (i : ℕ) / d * d + (i : ℕ) % d
  rw [Nat.div_add_mod']

lemma enc_inj {d : ℕ} (h : d * d ≤ D) : Function.Injective (enc (D := D) h) := by
  intro a b hab
  have := embedIdx_enc h a
  rw [hab, embedIdx_enc h b] at this
  exact (Option.some.inj this).symm

lemma sum_embed {M : Type*} [AddCommMonoid M] {d : ℕ} (h : d * d ≤ D) (F : Fin D → M)
    (hF : ∀ i, embedIdx d D i = none → F i = 0) :
    ∑ i, F i = ∑ a, F (enc h a) := by
  rw [← Finset.sum_image (fun a _ b _ hab => enc_inj h hab)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hF
  cases he : embedIdx d D i with
  | none => rfl
  | some a =>
    exfalso; apply hi
    rw [embedIdx_some h i a he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)


lemma padOp_enc {d : ℕ} (h : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (a1 a2 b1 b2 : Fin d × Fin d) :
    padOp d D X (enc h a1, enc h a2) (enc h b1, enc h b2) = X (a1, a2) (b1, b2) := by
  simp [padOp, embedIdx_enc]

lemma padOp_none_right {d : ℕ}
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hy : embedIdx d D y.1 = none ∨ embedIdx d D y.2 = none) :
    padOp d D X x y = 0 := by
  unfold padOp
  rcases hy with hy | hy
  · rw [hy]
    split <;> simp_all
  · rw [hy]
    split <;> simp_all

lemma padOp_none_left {d : ℕ}
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hx : embedIdx d D x.1 = none ∨ embedIdx d D x.2 = none) :
    padOp d D X x y = 0 := by
  unfold padOp
  rcases hx with hx | hx
  · rw [hx]
  · rw [hx]
    split <;> simp_all

lemma pad_mulVec {d : ℕ} (h : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (v : Fin D × Fin D → ℂ) (x : Fin D × Fin D) :
    (padOp d D X).mulVec v x = ∑ b1, ∑ b2, padOp d D X x (enc h b1, enc h b2) * v (enc h b1, enc h b2) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  rw [sum_embed h]
  · apply Finset.sum_congr rfl
    intro b1 _
    rw [sum_embed h]
    intro i hi
    rw [padOp_none_right X x _ (Or.inr hi), zero_mul]
  · intro i hi
    apply Finset.sum_eq_zero
    intro j _
    rw [padOp_none_right X x _ (Or.inl hi), zero_mul]

lemma pad_norm {d : ℕ} (h : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (v : Fin D × Fin D → ℂ) :
    ∑ x, Complex.normSq ((padOp d D X).mulVec v x) =
      ∑ a, Complex.normSq (X.mulVec (fun b => v (enc h b.1, enc h b.2)) a) := by
  have hzero : ∀ x : Fin D × Fin D, (embedIdx d D x.1 = none ∨ embedIdx d D x.2 = none) →
      (padOp d D X).mulVec v x = 0 := by
    intro x hx
    rw [pad_mulVec h]
    apply Finset.sum_eq_zero; intro b1 _
    apply Finset.sum_eq_zero; intro b2 _
    rw [padOp_none_left X x _ hx, zero_mul]
  rw [Fintype.sum_prod_type, sum_embed h]
  · conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a1 _
    rw [sum_embed h]
    · apply Finset.sum_congr rfl
      intro a2 _
      congr 1
      rw [pad_mulVec h]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, padOp_enc]
    · intro i hi
      rw [hzero _ (Or.inr hi)]; simp
  · intro i hi
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero _ (Or.inl hi)]; simp


lemma kron_unitary (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    (Matrix.kroneckerMap (· * ·) U V)ᴴ * Matrix.kroneckerMap (· * ·) U V = 1 := by
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hV' : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hV
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU', hV',
    Matrix.one_kronecker_one]

lemma normSq_sum_eq {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    ((∑ x, Complex.normSq (w x) : ℝ) : ℂ) = star w ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

lemma norm_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (hK : Kᴴ * K = 1)
    (y : ι → ℂ) : ∑ x, Complex.normSq ((K.mulVec y) x) = ∑ x, Complex.normSq (y x) := by
  have h1 := normSq_sum_eq (K.mulVec y)
  have h2 := normSq_sum_eq y
  have h3 : star (K.mulVec y) ⬝ᵥ K.mulVec y = star y ⬝ᵥ y := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hK, Matrix.vecMul_one]
  rw [h3, ← h2] at h1
  exact_mod_cast h1

lemma kron_mulVec_prod (A B : Matrix (Fin D) (Fin D) ℂ) (g h : Fin D → ℂ) :
    (Matrix.kroneckerMap (· * ·) A B).mulVec (fun y : Fin D × Fin D => g y.1 * h y.2) =
      fun x => (A.mulVec g) x.1 * (B.mulVec h) x.2 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  ring

lemma normSq_sub_le {d : ℕ} (hdd : d * d ≤ D) (g : Fin D → ℂ) :
    ∑ b : Fin d × Fin d, Complex.normSq (g (enc hdd b)) ≤ ∑ i, Complex.normSq (g i) := by
  rw [← Finset.sum_image (f := fun i => Complex.normSq (g i)) (fun a _ b _ hab => enc_inj hdd hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => Complex.normSq_nonneg _)

lemma bound_pure {d : ℕ} (hdd : d * d ≤ D) (U V : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (g h : Fin D → ℂ) :
    ∑ z, Complex.normSq ((luConj U V (padOp d D (piMinus d))).mulVec
        (fun a : Fin D × Fin D => g a.1 * h a.2) z) ≤
      (1 / 3) * ((∑ i, Complex.normSq (g i)) * (∑ i, Complex.normSq (h i))) := by
  set K := Matrix.kroneckerMap (· * ·) U V with hK
  have hKu := kron_unitary U V hU hV
  have hUc : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    have := Matrix.mem_unitaryGroup_iff.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hVc : (Vᴴ)ᴴ * Vᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    have := Matrix.mem_unitaryGroup_iff.1 hV
    rwa [Matrix.star_eq_conjTranspose] at this
  have e1 : (luConj U V (padOp d D (piMinus d))).mulVec (fun a : Fin D × Fin D => g a.1 * h a.2) =
      K.mulVec ((padOp d D (piMinus d)).mulVec (Kᴴ.mulVec (fun a : Fin D × Fin D => g a.1 * h a.2))) := by
    simp only [luConj, ← hK, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e1, norm_unitary K hKu]
  have e2 : Kᴴ.mulVec (fun a : Fin D × Fin D => g a.1 * h a.2) =
      fun x => (Uᴴ.mulVec g) x.1 * (Vᴴ.mulVec h) x.2 := by
    rw [hK]
    rw [Matrix.conjTranspose_kronecker]
    exact kron_mulVec_prod Uᴴ Vᴴ g h
  rw [e2, pad_norm hdd, piMinus_eq]
  have hb := C53.PiA_bound (N := d) (fun b => (Uᴴ.mulVec g) (enc hdd b)) (fun b => (Vᴴ.mulVec h) (enc hdd b))
  have hg := normSq_sub_le hdd (Uᴴ.mulVec g)
  have hh := normSq_sub_le hdd (Vᴴ.mulVec h)
  rw [norm_unitary Uᴴ hUc g] at hg
  rw [norm_unitary Vᴴ hVc h] at hh
  have hg0 : 0 ≤ ∑ b : Fin d × Fin d, Complex.normSq ((Uᴴ.mulVec g) (enc hdd b)) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hh0 : 0 ≤ ∑ b : Fin d × Fin d, Complex.normSq ((Vᴴ.mulVec h) (enc hdd b)) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  calc _ ≤ (1 / 3) * ((∑ b : Fin d × Fin d, Complex.normSq ((Uᴴ.mulVec g) (enc hdd b))) *
          (∑ b : Fin d × Fin d, Complex.normSq ((Vᴴ.mulVec h) (enc hdd b)))) := hb
    _ ≤ (1 / 3) * ((∑ i, Complex.normSq (g i)) * (∑ i, Complex.normSq (h i))) := by
        gcongr
        exact le_trans hg0 hg


lemma reorder5 {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]

lemma reorder4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]

lemma Q_decomp (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) {m1 m2 : ℕ}
    (v1 : Fin m1 → Fin D → ℂ) (v2 : Fin m2 → Fin D → ℂ) :
    ∑ z, ∑ a, ∑ a', P z a * (Matrix.kroneckerMap (· * ·)
        (∑ k, Matrix.vecMulVec (v1 k) (star (v1 k))) (∑ l, Matrix.vecMulVec (v2 l) (star (v2 l))))
        a a' * star (P z a') =
      ∑ k, ∑ l, ∑ z, (P.mulVec (fun a : Fin D × Fin D => v1 k a.1 * v2 l a.2)) z *
        star ((P.mulVec (fun a : Fin D × Fin D => v1 k a.1 * v2 l a.2)) z) := by
  have hL : ∀ z a a', P z a * (Matrix.kroneckerMap (· * ·)
        (∑ k, Matrix.vecMulVec (v1 k) (star (v1 k))) (∑ l, Matrix.vecMulVec (v2 l) (star (v2 l))))
        a a' * star (P z a') =
      ∑ k, ∑ l, P z a * (v1 k a.1 * v2 l a.2) * star (P z a' * (v1 k a'.1 * v2 l a'.2)) := by
    intro z a a'
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    rw [star_mul', star_mul']
    ring
  simp only [hL]
  have hR : ∀ k l z, (P.mulVec (fun a : Fin D × Fin D => v1 k a.1 * v2 l a.2)) z *
        star ((P.mulVec (fun a : Fin D × Fin D => v1 k a.1 * v2 l a.2)) z) =
      ∑ a, ∑ a', P z a * (v1 k a.1 * v2 l a.2) * star (P z a' * (v1 k a'.1 * v2 l a'.2)) := by
    intro k l z
    simp only [Matrix.mulVec, dotProduct]
    rw [star_sum, Finset.sum_mul_sum]
  simp only [hR]
  rw [reorder5]
  rw [Finset.sum_congr rfl (fun l _ => reorder4 _)]
  rw [Finset.sum_comm]

lemma Q_bound {d : ℕ} (hdd : d * d ≤ D) (U V : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ1 ρ2 : Matrix (Fin D) (Fin D) ℂ) (h1 : WildeQIT.IsDensityOperator ρ1)
    (h2 : WildeQIT.IsDensityOperator ρ2) :
    (∑ z, ∑ a, ∑ a', (luConj U V (padOp d D (piMinus d))) z a *
        (Matrix.kroneckerMap (· * ·) ρ1 ρ2) a a' *
        star ((luConj U V (padOp d D (piMinus d))) z a')).re ≤ 1 / 3 := by
  obtain ⟨m1, v1, hv1⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h1.1
  obtain ⟨m2, v2, hv2⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h2.1
  have ht1 : ∑ k, ∑ x, Complex.normSq (v1 k x) = 1 := by
    have := h1.2
    rw [hv1, Matrix.trace_sum] at this
    have e : ∀ k, (Matrix.vecMulVec (v1 k) (star (v1 k))).trace =
        ((∑ x, Complex.normSq (v1 k x) : ℝ) : ℂ) := by
      intro k
      rw [normSq_sum_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl; intro x _; ring
    simp only [e] at this
    exact_mod_cast this
  have ht2 : ∑ l, ∑ x, Complex.normSq (v2 l x) = 1 := by
    have := h2.2
    rw [hv2, Matrix.trace_sum] at this
    have e : ∀ l, (Matrix.vecMulVec (v2 l) (star (v2 l))).trace =
        ((∑ x, Complex.normSq (v2 l x) : ℝ) : ℂ) := by
      intro l
      rw [normSq_sum_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl; intro x _; ring
    simp only [e] at this
    exact_mod_cast this
  rw [hv1, hv2, Q_decomp]
  simp only [Complex.re_sum]
  have hterm : ∀ (k : Fin m1) (l : Fin m2), (∑ z,
      ((luConj U V (padOp d D (piMinus d))).mulVec (fun a : Fin D × Fin D => v1 k a.1 * v2 l a.2) z *
        star ((luConj U V (padOp d D (piMinus d))).mulVec
          (fun a : Fin D × Fin D => v1 k a.1 * v2 l a.2) z)).re) ≤
      (1 / 3) * ((∑ x, Complex.normSq (v1 k x)) * (∑ x, Complex.normSq (v2 l x))) := by
    intro k l
    have hb := bound_pure hdd U V hU hV (v1 k) (v2 l)
    have e : ∀ w : ℂ, (w * star w).re = Complex.normSq w := by
      intro w; rw [Complex.star_def, Complex.mul_conj]; simp
    simp only [e]
    exact hb
  calc ∑ k, ∑ l, ∑ z, _ ≤ ∑ k : Fin m1, ∑ l : Fin m2,
        (1 / 3) * ((∑ x, Complex.normSq (v1 k x)) * (∑ x, Complex.normSq (v2 l x))) := by
        apply Finset.sum_le_sum; intro k _
        apply Finset.sum_le_sum; intro l _
        exact hterm k l
    _ = (1 / 3) * ((∑ k, ∑ x, Complex.normSq (v1 k x)) * (∑ l, ∑ x, Complex.normSq (v2 l x))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
    _ = 1 / 3 := by rw [ht1, ht2]; ring


lemma luConj_rank1 (U V : Matrix (Fin D) (Fin D) ℂ) (f0 : Fin D × Fin D → ℂ) :
    luConj U V (Matrix.vecMulVec f0 (star f0)) =
      Matrix.vecMulVec ((Matrix.kroneckerMap (· * ·) U V).mulVec f0)
        (star ((Matrix.kroneckerMap (· * ·) U V).mulVec f0)) := by
  ext z a
  simp only [luConj, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro m _
  ring

lemma prodProj_eq (ψ ϕ : Fin D → ℂ) :
    prodProj ψ ϕ = Matrix.vecMulVec (fun a : Fin D × Fin D => ψ a.1 * ϕ a.2)
      (star (fun a : Fin D × Fin D => ψ a.1 * ϕ a.2)) := by
  ext x y
  simp only [prodProj, Matrix.vecMulVec_apply, Pi.star_apply, star_mul']
  ring

lemma dens_rank1 (U : Matrix (Fin D) (Fin D) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ψ : Fin D → ℂ) (hψ : IsUnitVec ψ) :
    WildeQIT.IsDensityOperator (Matrix.vecMulVec (U.mulVec ψ) (star (U.mulVec ψ))) := by
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have hn := norm_unitary U hU' ψ
  unfold IsUnitVec at hψ
  rw [hψ] at hn
  have e := normSq_sum_eq (U.mulVec ψ)
  rw [hn] at e
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  simp only [dotProduct, Pi.star_apply] at e
  rw [← Finset.sum_congr rfl (fun x _ => mul_comm (star ((U.mulVec ψ) x)) ((U.mulVec ψ) x))]
  exact_mod_cast e.symm

lemma complete_val (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (ψ ϕ : Fin D → ℂ) (hψ : IsUnitVec ψ)
    (hϕ : IsUnitVec ϕ) :
    1 ≤ (∑ z, ∑ a, ∑ a', (luConj U V (prodProj ψ ϕ)) z a *
        (Matrix.kroneckerMap (· * ·) (Matrix.vecMulVec (U.mulVec ψ) (star (U.mulVec ψ)))
          (Matrix.vecMulVec (V.mulVec ϕ) (star (V.mulVec ϕ)))) a a' *
        star ((luConj U V (prodProj ψ ϕ)) z a')).re := by
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hV' : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hV
    rwa [Matrix.star_eq_conjTranspose] at this
  set F : Fin D × Fin D → ℂ := fun x => (U.mulVec ψ) x.1 * (V.mulVec ϕ) x.2 with hF
  have hP : luConj U V (prodProj ψ ϕ) = Matrix.vecMulVec F (star F) := by
    rw [prodProj_eq, luConj_rank1, kron_mulVec_prod]
  have hρ : Matrix.kroneckerMap (· * ·) (Matrix.vecMulVec (U.mulVec ψ) (star (U.mulVec ψ)))
      (Matrix.vecMulVec (V.mulVec ϕ) (star (V.mulVec ϕ))) = Matrix.vecMulVec F (star F) := by
    ext a a'
    simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, hF, star_mul']
    ring
  have hnF : ∑ x, Complex.normSq (F x) = 1 := by
    simp only [hF, Complex.normSq_mul, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum]
    have h1 := norm_unitary U hU' ψ
    have h2 := norm_unitary V hV' ϕ
    unfold IsUnitVec at hψ hϕ
    rw [h1, h2, hψ, hϕ]; ring
  rw [hP, hρ]
  have hterm : ∀ z a a', Matrix.vecMulVec F (star F) z a * Matrix.vecMulVec F (star F) a a' *
      star (Matrix.vecMulVec F (star F) z a') =
      ((Complex.normSq (F z) * Complex.normSq (F a) * Complex.normSq (F a') : ℝ) : ℂ) := by
    intro z a a'
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  simp only [hterm]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have : ∑ z, ∑ a, ∑ a', Complex.normSq (F z) * Complex.normSq (F a) * Complex.normSq (F a') =
      (∑ x, Complex.normSq (F x)) ^ 3 := by
    rw [pow_three]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _
    ring
  rw [this, hnF]; norm_num

lemma naes_bound (D j : ℕ) (hj : j ≤ NAES D) : dAES j * dAES j ≤ D := by
  have hspec : (5 * NAES D - 1) ^ 2 ≤ D := by
    unfold NAES
    exact Nat.findGreatest_spec (P := fun j => (5 * j - 1) ^ 2 ≤ D) (Nat.zero_le D) (by simp)
  have h1 : dAES j ≤ 5 * NAES D - 1 := by
    unfold dAES; omega
  calc dAES j * dAES j ≤ (5 * NAES D - 1) * (5 * NAES D - 1) := Nat.mul_le_mul h1 h1
    _ = (5 * NAES D - 1) ^ 2 := (sq _).symm
    _ ≤ D := hspec

end P53

theorem solution (D : ℕ) (hD : 1 ≤ D) :
    ∃ A : QMA2QueryVerifier D D D 1, ∀ ψ ϕ : Fin D → ℂ, IsUnitVec ψ → IsUnitVec ϕ →
      DecidesAES2 A ψ ϕ 1 (1 / 3) := by
  refine ⟨P53.verif hD, fun ψ ϕ hψ hϕ => ⟨?_, ?_⟩⟩
  · rintro P ⟨U, hU, V, hV, rfl⟩
    refine ⟨Matrix.vecMulVec (U.mulVec ψ) (star (U.mulVec ψ)),
      Matrix.vecMulVec (V.mulVec ϕ) (star (V.mulVec ϕ)),
      P53.dens_rank1 U hU ψ hψ, P53.dens_rank1 V hV ϕ hϕ, ?_⟩
    rw [P53.accept_eq]
    exact P53.complete_val U V hU hV ψ ϕ hψ hϕ
  · rintro P ⟨j, _, hjN, U, hU, V, hV, rfl⟩ ρ1 ρ2 h1 h2
    rw [P53.accept_eq]
    exact P53.Q_bound (P53.naes_bound D j hjN) U V hU hV ρ1 ρ2 h1 h2
