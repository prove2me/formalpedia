-- Prove2me | solution 1 for TemperleyLieb.Gram.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:38:51.496525+00:00
-- url     : https://prove2.me/submissions/9c1134f3-38fd-4464-9b30-e93258027558

import Mathlib
import Definitions.hex_7f.hex_2c.Def_TemperleyLieb_Gram_Models

open TemperleyLieb.Gram

namespace P2M_53c1041a

open TemperleyLieb.Gram

section tab
variable {n : ℕ} {f : Fin (n / 2 + 1)}

lemma cups_zero (t : Tab n f) : cups t 0 = 0 := by
  have h := t.2.1
  simp only [cups, dif_pos (Nat.zero_le n)]
  have : (⟨0, by omega⟩ : Fin (n+1)) = 0 := rfl
  rw [this, h]; rfl

lemma cups_step (t : Tab n f) (m : ℕ) (hm : m < n) :
    (cups t (m+1) = cups t m ∨ cups t (m+1) = cups t m + 1) ∧ 2 * cups t (m+1) ≤ m + 1 := by
  have h := t.2.2.2 ⟨m, hm⟩
  simp only [cups, dif_pos (by omega : m + 1 ≤ n), dif_pos (by omega : m ≤ n)]
  refine ⟨?_, h.2⟩
  rcases h.1 with h1 | h1
  · left; exact congrArg Fin.val h1
  · right; exact h1

lemma tab_ext (s t : Tab n f) (h : ∀ i ≤ n, cups s i = cups t i) : s = t := by
  apply Subtype.ext; funext i
  have := h i.1 (by omega)
  simp only [cups, dif_pos (show i.1 ≤ n by omega)] at this
  exact Fin.ext this

end tab

section prod
variable {M : Type*} [Monoid M]

def P (a : ℕ → M) (m : ℕ) : M := ((List.range m).reverse.map (fun j => a (j+1))).prod

lemma P_zero (a : ℕ → M) : P a 0 = 1 := by simp [P]

lemma P_succ (a : ℕ → M) (m : ℕ) : P a (m+1) = a (m+1) * P a m := by
  simp [P, List.range_succ]

lemma P_eq (a b : ℕ → M) (m : ℕ) (hab : ∀ j, 1 ≤ j → j ≤ m → a j = b j) : P a m = P b m := by
  induction m with
  | zero => simp [P_zero]
  | succ m ih =>
    rw [P_succ, P_succ, hab (m+1) (by omega) le_rfl, ih (fun j h1 h2 => hab j h1 (by omega))]

lemma P_split (a b : ℕ → M) (k m : ℕ) (hkm : k ≤ m)
    (hab : ∀ j, k < j → j ≤ m → a j = b j) : ∃ U, P a m = U * P a k ∧ P b m = U * P b k := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨1, by simp, by simp⟩
  | succ m hkm ih =>
    obtain ⟨U, h1, h2⟩ := ih (fun j h1 h2 => hab j h1 (by omega))
    refine ⟨a (m+1) * U, ?_, ?_⟩
    · rw [P_succ, h1, mul_assoc]
    · rw [P_succ, h2, hab (m+1) (by omega) le_rfl, mul_assoc]

lemma commute_P (x : M) (a : ℕ → M) (m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ m → Commute x (a j)) :
    Commute x (P a m) := by
  induction m with
  | zero => simp [P_zero]
  | succ m ih =>
    rw [P_succ]
    exact (h (m+1) (by omega) le_rfl).mul_right (ih (fun j h1 h2 => h j h1 (by omega)))

end prod

lemma vElt_eq_P (S : Type*) [CommRing S] (δ : S) {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) :
    vElt S δ t = P (fun j => stepW S δ t j) n := rfl

section alg
variable (S : Type*) [CommRing S] (δ : S) (n : ℕ)

lemma commute_e (k m : ℕ) (hm : m + 2 ≤ k - 1) :
    Commute (e S δ n (k-1)) (e S δ n m) := by
  unfold e
  by_cases h1 : 1 ≤ k - 1 ∧ k - 1 < n
  · by_cases h2 : 1 ≤ m ∧ m < n
    · rw [dif_pos h1, dif_pos h2]
      have hr := RingQuot.mkAlgHom_rel S
        (Rel.far (S := S) (δ := δ) (n := n) ⟨m - 1, by omega⟩ ⟨k - 1 - 1, by omega⟩
          (Or.inl (by simp; omega)))
      rw [map_mul, map_mul] at hr
      exact hr.symm
    · rw [dif_neg h2]; exact Commute.zero_right _
  · rw [dif_neg h1]; exact Commute.zero_left _

lemma w_succ (i j : ℕ) (hij : i ≤ j) :
    w S δ n i (j+1) = w S δ n i j * e S δ n j := by
  unfold w
  rw [if_pos (by omega)]
  have hl : List.range' i (j + 1 - i) = List.range' i (j - i) ++ [j] := by
    rw [show j + 1 - i = (j - i) + 1 by omega, List.range'_concat]
    congr 2; omega
  rw [hl, List.map_append, List.prod_append]
  rcases Nat.lt_or_ge i j with h | h
  · rw [if_pos h]; simp
  · have : i = j := by omega
    subst this
    simp

end alg


lemma P_two {M : Type*} [Monoid M] (a : ℕ → M) (k : ℕ) (hk : 2 ≤ k) :
    P a k = a k * (a (k-1) * P a (k-2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k-2, by omega⟩
  rw [show m + 2 = m + 1 + 1 by rfl, P_succ, P_succ]
  simp

lemma stepW_eq_of_agree (S : Type*) [CommRing S] (δ : S) {n : ℕ} {f : Fin (n / 2 + 1)}
    (s t : Tab n f) (j : ℕ)
    (h1 : cups s j = cups t j) (h2 : cups s (j-1) = cups t (j-1)) :
    stepW S δ s j = stepW S δ t j := by
  unfold stepW cupStep; rw [h1, h2]

lemma commute_stepW (S : Type*) [CommRing S] (δ : S) {n : ℕ} {f : Fin (n / 2 + 1)}
    (t : Tab n f) (k j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ k - 2) (hkn : k < n) :
    Commute (e S δ n (k-1)) (stepW S δ t j) := by
  unfold stepW
  split_ifs with hc
  · have h2 := (cups_step t (j-1) (by omega)).2
    rw [show j - 1 + 1 = j by omega] at h2
    unfold w
    split_ifs with h3 h4
    · apply Commute.list_prod_right
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨m, hm, rfl⟩ := hy
      rw [List.mem_range'_1] at hm
      exact commute_e S δ n k m (by omega)
    · omega
    · exact Commute.one_right _
  · exact Commute.one_right _

theorem core (S : Type*) [CommRing S] (δ : S) (n : ℕ) (f : Fin (n/2+1)) (k : ℕ)
    (hk1 : 1 < k) (hkn : k < n)
    (s t : Tab n f) (hagree : ∀ i : ℕ, i ≤ n → i ≠ k - 1 → cups s i = cups t i)
    (hst : cups t (k-1) = cups s (k-1) + 1) :
    vElt S δ s = vElt S δ t * e S δ n (k - 1) := by
  have hA := cups_step s (k-2) (by omega)
  have hB := cups_step t (k-2) (by omega)
  have hC := cups_step s (k-1) (by omega)
  have hD := cups_step t (k-1) (by omega)
  rw [show k - 2 + 1 = k - 1 by omega] at hA hB
  rw [show k - 1 + 1 = k by omega] at hC hD
  have e2 := hagree (k-2) (by omega) (by omega)
  have ek := hagree k (by omega) (by omega)
  have hs1 : cups s (k-1) = cups s (k-2) := by omega
  have ht1 : cups t (k-1) = cups s (k-2) + 1 := by omega
  have hsk : cups s k = cups s (k-2) + 1 := by omega
  have htk : cups t k = cups s (k-2) + 1 := by omega
  have hle : 2 * (cups s (k-2) + 1) ≤ k - 1 := by omega
  have sW1 : stepW S δ s (k-1) = 1 := by
    unfold stepW cupStep
    rw [show k - 1 - 1 = k - 2 by omega, hs1]; simp
  have sWk : stepW S δ s k = w S δ n (2 * (cups s (k-2) + 1)) k := by
    unfold stepW cupStep
    rw [hsk, hs1]; simp
  have tW1 : stepW S δ t (k-1) = w S δ n (2 * (cups s (k-2) + 1)) (k-1) := by
    unfold stepW cupStep
    rw [show k - 1 - 1 = k - 2 by omega, ht1, ← e2]; simp
  have tWk : stepW S δ t k = 1 := by
    unfold stepW cupStep
    rw [htk, ht1]; simp
  obtain ⟨U, hU1, hU2⟩ := P_split (fun j => stepW S δ s j) (fun j => stepW S δ t j) k n
    (by omega) (fun j hj1 hj2 => stepW_eq_of_agree S δ s t j (hagree j hj2 (by omega))
      (hagree (j-1) (by omega) (by omega)))
  have hL := P_eq (fun j => stepW S δ s j) (fun j => stepW S δ t j) (k-2)
    (fun j hj1 hj2 => stepW_eq_of_agree S δ s t j (hagree j (by omega) (by omega))
      (hagree (j-1) (by omega) (by omega)))
  have hcomm : Commute (e S δ n (k-1)) (P (fun j => stepW S δ t j) (k-2)) :=
    commute_P _ _ _ (fun j hj1 hj2 => commute_stepW S δ t k j hj1 hj2 hkn)
  have hw : w S δ n (2 * (cups s (k-2) + 1)) k =
      w S δ n (2 * (cups s (k-2) + 1)) (k-1) * e S δ n (k-1) := by
    rw [← w_succ S δ n _ _ hle, show k - 1 + 1 = k by omega]
  rw [vElt_eq_P, vElt_eq_P, hU1, hU2, P_two _ k (by omega), P_two _ k (by omega)]

  rw [sW1, sWk, tW1, tWk, hL, hw, one_mul, one_mul]
  simp only [mul_assoc]
  rw [hcomm.eq]


abbrev SM (n : ℕ) := (Fin n → Bool) → ℤ

noncomputable instance algSM (n : ℕ) : Algebra R (Module.End ℤ (SM n)) :=
  Algebra.compHom (Module.End ℤ (SM n)) (Polynomial.evalRingHom (2 : ℤ))

lemma smul_SM {n : ℕ} (p : R) (T : Module.End ℤ (SM n)) : p • T = (p.eval 2) • T := rfl

def Eop {n : ℕ} (a b : Fin n) : Module.End ℤ (SM n) where
  toFun v σ := if σ a = σ b then 0 else v σ + v (σ ∘ Equiv.swap a b)
  map_add' := by
    intro v w; funext σ; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' := by
    intro c v; funext σ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma Eop_apply {n : ℕ} (a b : Fin n) (v : SM n) (σ : Fin n → Bool) :
    Eop a b v σ = if σ a = σ b then 0 else v σ + v (σ ∘ Equiv.swap a b) := rfl

lemma comp_swap_swap {n : ℕ} (σ : Fin n → Bool) (x y : Fin n) :
    (σ ∘ Equiv.swap x y) ∘ Equiv.swap x y = σ := by
  funext i; simp [Equiv.swap_apply_self]

lemma Eop_symm {n : ℕ} (a b : Fin n) : Eop a b = Eop b a := by
  refine LinearMap.ext fun v => funext fun σ => ?_
  simp only [Eop_apply, Equiv.swap_comm a b]
  by_cases h : σ a = σ b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma Eop_sq {n : ℕ} (a b : Fin n) :
    Eop a b * Eop a b = (2:ℤ) • Eop a b := by
  refine LinearMap.ext fun v => funext fun σ => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, Eop_apply,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, comp_swap_swap,
    smul_eq_mul]
  by_cases h : σ a = σ b
  · simp [h]
  · rw [if_neg h, if_neg h, if_neg (Ne.symm h)]; ring

lemma Eop_up {n : ℕ} (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Eop x y * Eop y z * Eop x y = Eop x y := by
  refine LinearMap.ext fun v => funext fun σ => ?_
  simp only [Module.End.mul_apply, Eop_apply,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, comp_swap_swap,
    Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  cases hx : σ x <;> cases hy : σ y <;> cases hz : σ z <;> simp <;> ring

lemma swap_comm_disj {n : ℕ} (σ : Fin n → Bool) (a b c d : Fin n) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    (σ ∘ Equiv.swap a b) ∘ Equiv.swap c d = (σ ∘ Equiv.swap c d) ∘ Equiv.swap a b := by
  funext i
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma Eop_far {n : ℕ} (a b c d : Fin n) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    Eop a b * Eop c d = Eop c d * Eop a b := by
  refine LinearMap.ext fun v => funext fun σ => ?_
  simp only [Module.End.mul_apply, Eop_apply, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
    Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd,
    swap_comm_disj σ a b c d hac had hbc hbd]
  split_ifs <;> ring


noncomputable def gen (n : ℕ) (i : Fin (n - 1)) : Module.End ℤ (SM n) :=
  Eop (⟨i.1, by omega⟩ : Fin n) ⟨i.1 + 1, by omega⟩

lemma rel_ok (n : ℕ) : ∀ ⦃x y : FreeAlgebra R (Fin (n - 1))⦄, Rel R Polynomial.X n x y →
    FreeAlgebra.lift R (gen n) x = FreeAlgebra.lift R (gen n) y := by
  intro x y h
  cases h with
  | sq i =>
    rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_SM]
    simp only [gen, Eop_sq, Polynomial.eval_X]
  | up i j hij =>
    rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only at hij
    subst hij
    unfold gen
    exact Eop_up _ _ _ (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
  | down i j hij =>
    rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only at hij
    subst hij
    unfold gen
    rw [Eop_symm (⟨j + 1, by omega⟩ : Fin n) ⟨j + 1 + 1, by omega⟩,
      Eop_symm (⟨j, by omega⟩ : Fin n) ⟨j + 1, by omega⟩]
    exact Eop_up _ _ _ (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
  | far i j hij =>
    rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    unfold gen
    exact Eop_far _ _ _ _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

noncomputable def rho (n : ℕ) : TL R Polynomial.X n →ₐ[R] Module.End ℤ (SM n) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (gen n), rel_ok n⟩

lemma rho_e (n m : ℕ) (h : 1 ≤ m ∧ m < n) :
    rho n (e R Polynomial.X n m) = Eop ⟨m - 1, by omega⟩ ⟨m, by omega⟩ := by
  unfold e
  rw [dif_pos h]
  unfold rho
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  unfold gen
  congr 1
  exact Fin.ext (by simp; omega)

lemma rho_e_zero (n m : ℕ) (h : ¬ (1 ≤ m ∧ m < n)) : rho n (e R Polynomial.X n m) = 0 := by
  unfold e; rw [dif_neg h, map_zero]

def Pos {n : ℕ} (T : Module.End ℤ (SM n)) : Prop := ∀ v : SM n, 0 ≤ v → 0 ≤ T v

lemma Pos_Eop {n : ℕ} (a b : Fin n) : Pos (Eop a b) := by
  intro v hv σ
  simp only [Pi.zero_apply, Eop_apply]
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hv _) (hv _)

lemma Pos_mul {n : ℕ} (T U : Module.End ℤ (SM n)) (hT : Pos T) (hU : Pos U) : Pos (T * U) :=
  fun v hv => hT _ (hU v hv)

lemma Pos_one {n : ℕ} : Pos (1 : Module.End ℤ (SM n)) := fun _ hv => hv

lemma Pos_zero {n : ℕ} : Pos (0 : Module.End ℤ (SM n)) := fun _ _ => le_rfl

lemma Pos_mono {n : ℕ} (T : Module.End ℤ (SM n)) (hT : Pos T) (u v : SM n) (h : u ≤ v) :
    T u ≤ T v := by
  have := hT (v - u) (sub_nonneg.mpr h)
  rw [map_sub] at this
  exact sub_nonneg.mp this

lemma Pos_rho_e (n m : ℕ) : Pos (rho n (e R Polynomial.X n m)) := by
  by_cases h : 1 ≤ m ∧ m < n
  · rw [rho_e n m h]; exact Pos_Eop _ _
  · rw [rho_e_zero n m h]; exact Pos_zero

lemma Pos_rho_list (n : ℕ) (l : List ℕ) :
    Pos (rho n ((l.map (e R Polynomial.X n)).prod)) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, map_one]; exact Pos_one
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact Pos_mul _ _ (Pos_rho_e n a) ih

lemma Pos_rho_w (n i j : ℕ) : Pos (rho n (w R Polynomial.X n i j)) := by
  unfold w
  split_ifs
  · exact Pos_rho_list n _
  · exact Pos_rho_list n _
  · rw [map_one]; exact Pos_one

lemma Pos_rho_stepW {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (j : ℕ) :
    Pos (rho n (stepW R Polynomial.X t j)) := by
  unfold stepW
  split_ifs
  · exact Pos_rho_w n _ _
  · rw [map_one]; exact Pos_one

def dv {n : ℕ} (τ : Fin n → Bool) : SM n := fun σ => if σ = τ then 1 else 0

lemma Eop_dv {n : ℕ} (a b : Fin n) (τ : Fin n → Bool) (h : τ a ≠ τ b) :
    dv (τ ∘ Equiv.swap a b) ≤ Eop a b (dv τ) := by
  intro σ
  simp only [dv, Eop_apply]
  by_cases hσ : σ = τ ∘ Equiv.swap a b
  · subst hσ
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      comp_swap_swap, if_true]
    rw [if_neg (Ne.symm h)]
    split_ifs <;> omega
  · rw [if_neg hσ]
    split_ifs <;> omega


lemma w_self (n i : ℕ) : w R Polynomial.X n i i = 1 := by
  unfold w; simp

lemma move (n i : ℕ) (hi : 1 ≤ i) (j : ℕ) (hij : i ≤ j) : j ≤ n → ∀ τ τ' : Fin n → Bool,
    (∀ x : Fin n, i - 1 ≤ x.1 → x.1 < j - 1 → τ x = false) →
    (∀ x : Fin n, x.1 = j - 1 → τ x = true) →
    (∀ x : Fin n, τ' x = if x.1 = i - 1 then true else if x.1 = j - 1 then false else τ x) →
    dv τ' ≤ rho n (w R Polynomial.X n i j) (dv τ) := by
  induction j, hij using Nat.le_induction with
  | base =>
    intro _ τ τ' _ h1 h'
    have : τ' = τ := by
      funext x
      rw [h']
      by_cases hx : x.1 = i - 1
      · rw [if_pos hx, h1 x hx]
      · rw [if_neg hx, if_neg hx]
    rw [this, w_self, map_one]
    exact le_rfl
  | succ j hij ih =>
    intro hjn τ τ' h0 h1 h'
    have hj1 : 1 ≤ j ∧ j < n := ⟨by omega, by omega⟩
    rw [w_succ R Polynomial.X n i j hij, map_mul, Module.End.mul_apply, rho_e n j hj1]
    have hτa : τ ⟨j - 1, by omega⟩ = false := h0 _ (by simp; omega) (by simp; omega)
    have hτb : τ ⟨j, by omega⟩ = true := h1 _ (by simp)
    have hne : τ ⟨j - 1, by omega⟩ ≠ τ ⟨j, by omega⟩ := by rw [hτa, hτb]; simp
    have hstep := Eop_dv _ _ τ hne
    refine le_trans ?_ (Pos_mono _ (Pos_rho_w n i j) _ _ hstep)
    apply ih (by omega)
    · intro x hx1 hx2
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]
      exact h0 x hx1 (by omega)
    · intro x hx
      have : x = ⟨j - 1, by omega⟩ := Fin.ext hx
      rw [this]
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      exact hτb
    · intro x
      rw [h']
      simp only [Function.comp_apply]
      by_cases hx1 : x.1 = i - 1
      · rw [if_pos hx1, if_pos hx1]
      rw [if_neg hx1, if_neg hx1]
      by_cases hx2 : x.1 = j - 1
      · rw [if_pos hx2, if_neg (by omega)]
        have : x = ⟨j - 1, by omega⟩ := Fin.ext hx2
        rw [this]; exact hτa
      rw [if_neg hx2]
      by_cases hx3 : x.1 = j
      · rw [if_pos (by omega)]
        have : x = ⟨j, by omega⟩ := Fin.ext hx3
        rw [this, Equiv.swap_apply_right]; exact hτa.symm
      rw [if_neg (by omega), Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]


def st {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (m : ℕ) : Fin n → Bool := fun x =>
  decide ((x.1 + 1) % 2 = 0 ∧ x.1 + 1 ≤ 2 * cups t m) ||
    decide (m < x.1 + 1 ∧ cupStep t (x.1 + 1) = true)

lemma st_false {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (m : ℕ) (x : Fin n)
    (h1 : ¬ ((x.1 + 1) % 2 = 0 ∧ x.1 + 1 ≤ 2 * cups t m)) (h2 : ¬ (m < x.1 + 1)) :
    st t m x = false := by
  simp only [st, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨h1, fun h => h2 h.1⟩

lemma st_true_cup {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (m : ℕ) (x : Fin n)
    (h : (x.1 + 1) % 2 = 0 ∧ x.1 + 1 ≤ 2 * cups t m) : st t m x = true := by
  simp only [st, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inl h

lemma st_true_step {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (m : ℕ) (x : Fin n)
    (h : m < x.1 + 1) (hc : cupStep t (x.1 + 1) = true) : st t m x = true := by
  simp only [st, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨h, hc⟩

lemma inv {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (m : ℕ) (hm : m ≤ n) :
    dv (st t m) ≤ rho n (P (fun j => stepW R Polynomial.X t j) m) (dv (st t 0)) := by
  induction m with
  | zero => rw [P_zero, map_one]; exact le_rfl
  | succ m ih =>
    rw [P_succ, map_mul, Module.End.mul_apply]
    refine le_trans ?_ (Pos_mono _ (Pos_rho_stepW t (m+1)) _ _ (ih (by omega)))
    have hstep := cups_step t m (by omega)
    by_cases hc : cupStep t (m+1) = true
    · have hc' : cups t (m+1) = cups t m + 1 := by
        unfold cupStep at hc; simpa using hc
      have hsW : stepW R Polynomial.X t (m+1) =
          w R Polynomial.X n (2 * cups t (m+1)) (m+1) := by
        unfold stepW; rw [if_pos hc]
      rw [hsW]
      apply move n (2 * cups t (m+1)) (by omega) (m+1) (by omega) (by omega)
      · intro x hx1 hx2
        exact st_false t m x (by omega) (by omega)
      · intro x hx
        exact st_true_step t m x (by omega) (by rw [show x.1 + 1 = m + 1 by omega]; exact hc)
      · intro x
        by_cases hx1 : x.1 = 2 * cups t (m + 1) - 1
        · rw [if_pos hx1]
          exact st_true_cup t (m+1) x ⟨by omega, by omega⟩
        rw [if_neg hx1]
        by_cases hx2 : x.1 = m + 1 - 1
        · rw [if_pos hx2]
          exact st_false t (m+1) x (by omega) (by omega)
        rw [if_neg hx2]
        simp only [st]
        congr 1
        · exact decide_eq_decide.mpr (and_congr_right fun _ => by omega)
        · exact decide_eq_decide.mpr (and_congr_left fun _ => by omega)
    · have hc' : cups t (m+1) = cups t m := by
        unfold cupStep at hc; simp at hc; omega
      have hsW : stepW R Polynomial.X t (m+1) = 1 := by unfold stepW; rw [if_neg hc]
      rw [hsW, map_one, Module.End.one_apply]
      have : st t (m+1) = st t m := by
        funext x
        simp only [st, hc']
        congr 1
        by_cases hx : x.1 = m
        · have hc2 : cupStep t (x.1 + 1) = false := by
            rw [hx]; simpa using hc
          rw [hc2]; simp
        · exact decide_eq_decide.mpr (and_congr_left fun _ => by omega)
      rw [this]

lemma vElt_pos {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) :
    1 ≤ rho n (vElt R Polynomial.X t) (dv (st t 0)) (st t n) := by
  have h := inv t n le_rfl (st t n)
  simp only [dv, if_true] at h
  rw [vElt_eq_P]
  exact h

lemma no_cycle {n : ℕ} {f : Fin (n / 2 + 1)} (s t : Tab n f) (m : ℕ) (hm : 1 ≤ m ∧ m < n)
    (h1 : vElt R Polynomial.X t = vElt R Polynomial.X s * e R Polynomial.X n m)
    (h2 : vElt R Polynomial.X s = vElt R Polynomial.X t * e R Polynomial.X n m) : False := by
  have hEE : e R Polynomial.X n m * e R Polynomial.X n m =
      (Polynomial.X : R) • e R Polynomial.X n m := by
    unfold e
    rw [dif_pos hm, ← map_mul,
      RingQuot.mkAlgHom_rel R (Rel.sq (S := R) (δ := Polynomial.X) (n := n) ⟨m - 1, by omega⟩),
      map_smul]
  have e1 : vElt R Polynomial.X t = (Polynomial.X : R) • vElt R Polynomial.X s := by
    calc vElt R Polynomial.X t = vElt R Polynomial.X s * e R Polynomial.X n m := h1
    _ = vElt R Polynomial.X t * e R Polynomial.X n m * e R Polynomial.X n m := by rw [← h2]
    _ = vElt R Polynomial.X t * (e R Polynomial.X n m * e R Polynomial.X n m) := mul_assoc _ _ _
    _ = vElt R Polynomial.X t * ((Polynomial.X : R) • e R Polynomial.X n m) := by rw [hEE]
    _ = (Polynomial.X : R) • (vElt R Polynomial.X t * e R Polynomial.X n m) :=
        mul_smul_comm _ _ _
    _ = (Polynomial.X : R) • vElt R Polynomial.X s := by rw [← h2]
  have e2 : vElt R Polynomial.X s = (Polynomial.X : R) • vElt R Polynomial.X t := by
    calc vElt R Polynomial.X s = vElt R Polynomial.X t * e R Polynomial.X n m := h2
    _ = vElt R Polynomial.X s * e R Polynomial.X n m * e R Polynomial.X n m := by rw [← h1]
    _ = vElt R Polynomial.X s * (e R Polynomial.X n m * e R Polynomial.X n m) := mul_assoc _ _ _
    _ = vElt R Polynomial.X s * ((Polynomial.X : R) • e R Polynomial.X n m) := by rw [hEE]
    _ = (Polynomial.X : R) • (vElt R Polynomial.X s * e R Polynomial.X n m) :=
        mul_smul_comm _ _ _
    _ = (Polynomial.X : R) • vElt R Polynomial.X t := by rw [← h1]
  have e3 : vElt R Polynomial.X t = (Polynomial.X * Polynomial.X : R) • vElt R Polynomial.X t := by
    rw [mul_smul, ← e2, ← e1]
  have hpos := vElt_pos t
  have e4 := congrArg (fun T => T (dv (st t 0)) (st t n)) (congrArg (rho n) e3)
  simp only [map_smul, smul_SM, Polynomial.eval_mul, Polynomial.eval_X, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul] at e4
  omega

end P2M_53c1041a

theorem solution (n : ℕ) (f : Fin (n / 2 + 1)) (k : ℕ) (hk1 : 1 < k) (hkn : k < n)
    (s t : Tab n f) (hst : s ≠ t)
    (hagree : ∀ i : ℕ, i ≤ n → i ≠ k - 1 → cups s i = cups t i) :
    (∃ j : ℕ, 1 ≤ j ∧ cups s (k - 1) + 1 = j ∧ cups t (k - 1) = j) ↔
      vElt R Polynomial.X s = vElt R Polynomial.X t * e R Polynomial.X n (k - 1) := by
  constructor
  · rintro ⟨j, -, h1, h2⟩
    exact P2M_53c1041a.core R Polynomial.X n f k hk1 hkn s t hagree (by omega)
  · intro hrhs
    by_contra hneg
    have hA := P2M_53c1041a.cups_step s (k-2) (by omega)
    have hB := P2M_53c1041a.cups_step t (k-2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at hA hB
    have e2 := hagree (k-2) (by omega) (by omega)
    have hne : cups s (k-1) ≠ cups t (k-1) := by
      intro heq
      apply hst
      apply P2M_53c1041a.tab_ext
      intro i hi
      by_cases hik : i = k - 1
      · rw [hik]; exact heq
      · exact hagree i hi hik
    have hlhs : ¬ cups t (k-1) = cups s (k-1) + 1 :=
      fun h => hneg ⟨cups t (k-1), by omega, by omega, rfl⟩
    have hts : cups s (k-1) = cups t (k-1) + 1 := by omega
    have hcore := P2M_53c1041a.core R Polynomial.X n f k hk1 hkn t s
      (fun i hi hik => (hagree i hi hik).symm) hts
    exact P2M_53c1041a.no_cycle s t (k-1) ⟨by omega, by omega⟩ hcore hrhs
