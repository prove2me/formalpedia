-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:19:47.670167+00:00
-- url     : https://prove2.me/submissions/fb884779-c69d-4f86-a58b-e1aa4a5862f3

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_0d.hex_e8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_alt4

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

private lemma alt4_of_lt {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    alt4 F i j k l = F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_of_lt F hij hjk hkl

private lemma alt4_swap01 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F j i k l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap01 F i j k l

private lemma alt4_swap12 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i k j l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap12 F i j k l

private lemma alt4_swap23 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i j l k = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap23 F i j k l

private lemma alt4_eq_zero_of_eq {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (h : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    alt4 F i j k l = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_eq_zero_of_eq F h

private lemma alt4_map {n : ℕ} {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, v}.alt4_map φ F i j k l

private lemma alt3_cech_eq_alt4 {M : Type u} [AddCommGroup M]
    (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M)
    (hα01 : ∀ i j k, α i j k = -α j i k)
    (hα12 : ∀ i j k, α i j k = -α i k j)
    (hαd01 : ∀ i k, α i i k = 0)
    (hβ01 : ∀ i j k l, β j i k l = -β i j k l)
    (hβ12 : ∀ i j k l, β i k j l = -β i j k l)
    (hβ23 : ∀ i j k l, β i j l k = -β i j k l)
    (hβeq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0)
    (P : Fin 5 → Prop)
    (h0123 : P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3)
    (h0124 : P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4)
    (h0134 : P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4)
    (h1234 : P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4)
    (h0234 : P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4)
    {i j k l : Fin 5} (hi : P i) (hj : P j) (hk : P k) (hl : P l) :
    α j k l - α i k l + α i j l - α i j k = β i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt3_cech_eq_alt4
    α β hα01 hα12 hαd01 hβ01 hβ12 hβ23 hβeq P h0123 h0124 h0134 h1234 h0234 hi hj hk hl

private lemma alt4_cech_eq_zero_fin6 {M : Type u} [AddCommGroup M]
    (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (h01 : ∀ i j k l, C j i k l = -C i j k l)
    (h12 : ∀ i j k l, C i k j l = -C i j k l)
    (h23 : ∀ i j k l, C i j l k = -C i j k l)
    (heq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0)
    (P : Fin 6 → Prop)
    (hord : ∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
      P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0)
    {a b c d e : Fin 6} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_cech_eq_zero_fin6
    C h01 h12 h23 heq P hord ha hb hc hd he

section Bridge6Proof

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

private lemma alt3_of_ord_swap01 {M : Type*} [AddCommGroup M] (g : Fin 5 → Fin 5 → Fin 5 → M)
    (i j k : Fin 5) :
    (if i < j ∧ j < k then g i j k else if i < k ∧ k < j then -g i k j
     else if j < i ∧ i < k then -g j i k else if j < k ∧ k < i then g j k i
     else if k < i ∧ i < j then g k i j else if k < j ∧ j < i then -g k j i else 0) =
    -(if j < i ∧ i < k then g j i k else if j < k ∧ k < i then -g j k i
     else if i < j ∧ j < k then -g i j k else if i < k ∧ k < j then g i k j
     else if k < j ∧ j < i then g k j i else if k < i ∧ i < j then -g k i j else 0) := by
  have htri : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) ∨
      i = j ∨ j = k ∨ i = k := by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (j < i ∧ i < j) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2; simp [hlt]

private lemma alt3_of_ord_swap12 {M : Type*} [AddCommGroup M] (g : Fin 5 → Fin 5 → Fin 5 → M)
    (i j k : Fin 5) :
    (if i < j ∧ j < k then g i j k else if i < k ∧ k < j then -g i k j
     else if j < i ∧ i < k then -g j i k else if j < k ∧ k < i then g j k i
     else if k < i ∧ i < j then g k i j else if k < j ∧ j < i then -g k j i else 0) =
    -(if i < k ∧ k < j then g i k j else if i < j ∧ j < k then -g i j k
     else if k < i ∧ i < j then -g k i j else if k < j ∧ j < i then g k j i
     else if j < i ∧ i < k then g j i k else if j < k ∧ k < i then -g j k i else 0) := by
  have htri : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) ∨
      i = j ∨ j = k ∨ i = k := by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · simp [h1, h2, lt_asymm h2]
  · simp [h1, h2, lt_asymm h2]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (j < i ∧ i < j) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2; simp [hlt]

omit [CharZero K] in
lemma mu2_swap01 (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) f ft i j k = -mu2 (K := K) f ft j i k :=
  alt3_of_ord_swap01 (mu2Ord (K := K) f ft) i j k

omit [CharZero K] in
lemma mu2_swap12 (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) f ft i j k = -mu2 (K := K) f ft i k j :=
  alt3_of_ord_swap12 (mu2Ord (K := K) f ft) i j k

omit [CharZero K] in
lemma mu2_diag01 (f ft : Fin 6 → A) (i k : Fin 5) :
    mu2 (K := K) f ft i i k = 0 := by
  unfold mu2
  have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2
  simp only [lt_irrefl, hlt, false_and, and_false, ↓reduceIte]

private lemma clear_unit {a u : A} (hu : IsUnit u) (h : u * a = 0) : a = 0 := by
  calc a = (hu.unit⁻¹.1 * u) * a := by rw [isUnit_inv_mul hu, one_mul]
    _ = hu.unit⁻¹.1 * (u * a) := by ring
    _ = 0 := by rw [h, mul_zero]

lemma bridge6_swap01 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u j i k l = -bridge6 f q5 w_u i j k l :=
  alt4_swap01 _ i j k l

lemma bridge6_swap12 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u i k j l = -bridge6 f q5 w_u i j k l :=
  alt4_swap12 _ i j k l

lemma bridge6_swap23 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u i j l k = -bridge6 f q5 w_u i j k l :=
  alt4_swap23 _ i j k l

/-- Exact Artinian top entry `bridge6(0, 1, 5, 4) = +f₃ / (f₀ f₁ q₅ f₄)`! -/
theorem bridge6_0154 (f : Fin 6 → A) (q5 w_u : A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 w_u 0 1 5 4 =
      f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1 := by
  rw [bridge6_swap23, bridge6, alt4_of_lt _ (by decide) (by decide) (by decide), bridge6Ord]
  simp only [Fin.val_zero, Fin.val_one, show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
    u0, u1, u4, u5, and_self, ↓reduceDIte, neg_neg]

omit [CharZero K] in
/-- **Exact Coboundary Reduction (`lambda3 + δ(mu2) = ft 1 * bridge6|_{Fin 5}`):**
Adding `δ(mu2)` cancels every `∂_t f₃` and `∂_t f₄` term in `lambda3`, leaving `ft 1 * bridge6`! -/
theorem lambda3_add_cech_mu2 (f ft : Fin 6 → A) (q5 w_u : A)
    {i j k l : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) :
    lambda3 (K := K) f ft i j k l +
      (mu2 (K := K) f ft j k l - mu2 (K := K) f ft i k l +
        mu2 (K := K) f ft i j l - mu2 (K := K) f ft i j k) =
    ft 1 * bridge6 f q5 w_u i.castSucc j.castSucc k.castSucc l.castSucc := by
  have hre : ∀ x y z : A, x + y = z ↔ y = z - x := fun x y z =>
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [hre]
  refine alt3_cech_eq_alt4
    (mu2 (K := K) f ft)
    (fun a b c d =>
      ft 1 * bridge6 f q5 w_u a.castSucc b.castSucc c.castSucc d.castSucc -
      lambda3 (K := K) f ft a b c d)
    (mu2_swap01 f ft) (mu2_swap12 f ft) (mu2_diag01 f ft)
    (fun a b c d => by rw [bridge6_swap01, lambda3, lambda3, alt4_swap01]; ring)
    (fun a b c d => by rw [bridge6_swap12, lambda3, lambda3, alt4_swap12]; ring)
    (fun a b c d => by rw [bridge6_swap23, lambda3, lambda3, alt4_swap23]; ring)
    (fun a b c d h => by
      have h' : a.castSucc = b.castSucc ∨ a.castSucc = c.castSucc ∨ a.castSucc = d.castSucc ∨
          b.castSucc = c.castSucc ∨ b.castSucc = d.castSucc ∨ c.castSucc = d.castSucc := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [bridge6, alt4_eq_zero_of_eq _ h', lambda3, alt4_eq_zero_of_eq _ h, mul_zero, sub_zero])
    (fun a : Fin 5 => IsUnit (f a.castSucc)) ?_ ?_ ?_ ?_ ?_ ui uj uk ul
  · intro _ _ _ _
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp [mu2, mu2Ord, bridge6Ord, lambda3Ord]
  · intro _ _ _ _
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp [mu2, mu2Ord, bridge6Ord, lambda3Ord]
  · intro u0 u1 u3 u4
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h4 : IsUnit (f 4) := u4
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [mu2, show (1 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, mu2Ord, bridge6Ord, lambda3Ord, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.val_zero, Fin.val_one, show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      show ((3 : Fin 5).castSucc : Fin 6).1 = 3 by rfl,
      show ((4 : Fin 5).castSucc : Fin 6).1 = 4 by rfl,
      h0, h1, h4, and_self, ↓reduceDIte, Algebra.smul_def, map_neg]
    ring
  · intro u1 u2 u3 u4
    have h1 : IsUnit (f 1) := u1; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [mu2, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (1 : Fin 5) < 3 by decide, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, mu2Ord, bridge6Ord, lambda3Ord, Fin.castSucc_one,
      Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      show ((2 : Fin 5).castSucc : Fin 6).1 = 2 by rfl,
      show ((3 : Fin 5).castSucc : Fin 6).1 = 3 by rfl,
      show ((4 : Fin 5).castSucc : Fin 6).1 = 4 by rfl,
      h1, h2, h3, and_self, ↓reduceDIte, Algebra.smul_def]
    ring
  · intro u0 u2 u3 u4
    have h0 : IsUnit (f 0) := u0; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [bridge6, alt4_of_lt _ (by decide) (by decide) (by decide),
      lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [mu2, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, mu2Ord, bridge6Ord, lambda3Ord, Fin.castSucc_zero,
      Fin.val_zero, Fin.val_two, show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      show ((2 : Fin 5).castSucc : Fin 6).1 = 2 by rfl,
      show ((3 : Fin 5).castSucc : Fin 6).1 = 3 by rfl,
      show ((4 : Fin 5).castSucc : Fin 6).1 = 4 by rfl,
      h0, h2, h3, h4, and_self, ↓reduceDIte, Algebra.smul_def, map_neg]
    ring

/-- **Master Six-Open Cocycle Theorem (`δ(bridge6) = 0` on ALL 5-tuples in `Fin 6`):**
Requires ONLY the two algebraic equations `f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0` and
`q5 = f 3 - f 2 * w_u`! -/
theorem bridge6_cech {f : Fin 6 → A} {q5 w_u : A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hq5 : q5 = f 3 - f 2 * w_u)
    {a b c d e : Fin 6}
    (ua : IsUnit (cov6Gen f q5 a)) (ub : IsUnit (cov6Gen f q5 b))
    (uc : IsUnit (cov6Gen f q5 c)) (ud : IsUnit (cov6Gen f q5 d)) (ue : IsUnit (cov6Gen f q5 e)) :
    bridge6 f q5 w_u b c d e - bridge6 f q5 w_u a c d e + bridge6 f q5 w_u a b d e -
      bridge6 f q5 w_u a b c e + bridge6 f q5 w_u a b c d = 0 := by
  refine alt4_cech_eq_zero_fin6 (bridge6 f q5 w_u)
    (bridge6_swap01 f q5 w_u) (bridge6_swap12 f q5 w_u) (bridge6_swap23 f q5 w_u)
    (fun i j k l h => alt4_eq_zero_of_eq _ h) (fun i => IsUnit (cov6Gen f q5 i))
    ?_ ua ub uc ud ue
  intro p q r s t hpq hqr hrs hst up uq ur us ut
  have hcases : (p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 3 ∧ t = 4) ∨
      (p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 3 ∧ t = 5) ∨
      (p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 4 ∧ t = 5) ∨
      (p = 0 ∧ q = 1 ∧ r = 3 ∧ s = 4 ∧ t = 5) ∨
      (p = 0 ∧ q = 2 ∧ r = 3 ∧ s = 4 ∧ t = 5) ∨
      (p = 1 ∧ q = 2 ∧ r = 3 ∧ s = 4 ∧ t = 5) := by
    rcases p with ⟨p, hp'⟩; rcases q with ⟨q, hq'⟩; rcases r with ⟨r, hr'⟩
    rcases s with ⟨s, hs'⟩; rcases t with ⟨t, ht'⟩
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl,
      show (5 : Fin 6).1 = 5 by rfl]
    change p < q at hpq; change q < r at hqr; change r < s at hrs; change s < t at hst
    omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rw [bridge6, bridge6, bridge6, bridge6, bridge6,
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide),
      alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [bridge6Ord, cov6Gen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl,
      show (5 : Fin 6).1 = 5 by rfl] at up uq ur us ut ⊢
    try simp only [up, uq, ur, us, ut, and_self, ↓reduceDIte]
  -- 6 ordered 5-tuples: (0,1,2,3,4), (0,1,2,3,5), (0,1,2,4,5), (0,1,3,4,5), (0,2,3,4,5), (1,2,3,4,5)!
  · -- (0,1,2,3,4):
    have h0 := isUnit_mul_inv up; have h1 := isUnit_mul_inv uq
    have h2 := isUnit_mul_inv ur; have h3 := isUnit_mul_inv us; have h4 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 1 * (f 2 * (f 3 * f 4))) *
          (uq.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 -
            (-f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1) +
            up.unit⁻¹.1 * uq.unit⁻¹.1 * ut.unit⁻¹.1 - 0 + 0)
        = (f 1 * uq.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (f 3 * us.unit⁻¹.1) * f 0 * f 4 +
          (f 0 * up.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (f 3 * us.unit⁻¹.1) * (f 4 * ut.unit⁻¹.1) * f 1 * f 5 +
          (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * ut.unit⁻¹.1) * f 2 * f 3 := by ring
      _ = f 2 * f 3 + f 0 * f 4 + f 1 * f 5 := by rw [h0, h1, h2, h3, h4]; ring
      _ = 0 := hrel
  · -- (0,1,2,3,5): all 5 terms are 0!
    ring
  · -- (0,1,2,4,5):
    have h0 := isUnit_mul_inv up; have h1 := isUnit_mul_inv uq
    have h2 := isUnit_mul_inv ur; have h4 := isUnit_mul_inv us; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 1 * (f 2 * (f 4 * q5))) *
          (-(uq.unit⁻¹.1 * ur.unit⁻¹.1 * ut.unit⁻¹.1) -
            f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 +
            -(f 3 * up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1) - 0 + 0)
        = -((f 1 * uq.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 0 * f 4 +
            (f 0 * up.unit⁻¹.1) * (f 2 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 1 * f 5 +
            (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 2 * f 3) := by
          ring
      _ = -(f 2 * f 3 + f 0 * f 4 + f 1 * f 5) := by rw [h0, h1, h2, h4, h5]; ring
      _ = 0 := by rw [hrel, neg_zero]
  · -- (0,1,3,4,5):
    have h0 := isUnit_mul_inv up; have h1 := isUnit_mul_inv uq
    have h3 := isUnit_mul_inv ur; have h4 := isUnit_mul_inv us; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 1 * (f 3 * (f 4 * q5))) *
          (-(w_u * uq.unit⁻¹.1 * ur.unit⁻¹.1 * ut.unit⁻¹.1) -
            w_u * f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 +
            -(f 3 * up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1) - 0 +
            up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1)
        = -((f 1 * uq.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 0 * f 4) -
          (f 0 * up.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 1 * f 5 -
          (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 3 ^ 2 +
          (f 0 * up.unit⁻¹.1) * (f 1 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * f 3 * q5 := by ring
      _ = -w_u * (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) + f 3 * (q5 - (f 3 - f 2 * w_u)) := by
          rw [h0, h1, h3, h4, h5]; ring
      _ = 0 := by rw [hrel, hq5]; ring
  · -- (0,2,3,4,5):
    have h0 := isUnit_mul_inv up; have h2 := isUnit_mul_inv uq
    have h3 := isUnit_mul_inv ur; have h4 := isUnit_mul_inv us; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul (us.mul ut))))
    calc f 0 * (f 2 * (f 3 * (f 4 * q5))) *
          (0 - w_u * f 5 * up.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 +
            f 5 * up.unit⁻¹.1 * uq.unit⁻¹.1 * us.unit⁻¹.1 * ut.unit⁻¹.1 - 0 +
            (-f 5 * up.unit⁻¹.1 * uq.unit⁻¹.1 * ur.unit⁻¹.1 * us.unit⁻¹.1))
        = -((f 0 * up.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 2 * f 5) +
          (f 0 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 3 * f 5 -
          (f 0 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (f 4 * us.unit⁻¹.1) * q5 * f 5 := by
          ring
      _ = -f 5 * (q5 - (f 3 - f 2 * w_u)) := by rw [h0, h2, h3, h4, h5]; ring
      _ = 0 := by rw [hq5]; ring
  · -- (1,2,3,4,5):
    have h1 := isUnit_mul_inv up; have h2 := isUnit_mul_inv uq
    have h3 := isUnit_mul_inv ur; have h5 := isUnit_mul_inv ut
    apply clear_unit (up.mul (uq.mul (ur.mul ut)))
    calc f 1 * (f 2 * (f 3 * q5)) *
          (0 - -(w_u * up.unit⁻¹.1 * ur.unit⁻¹.1 * ut.unit⁻¹.1) +
            -(up.unit⁻¹.1 * uq.unit⁻¹.1 * ut.unit⁻¹.1) - 0 +
            up.unit⁻¹.1 * uq.unit⁻¹.1 * ur.unit⁻¹.1)
        = (f 1 * up.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * w_u * f 2 -
          (f 1 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (q5 * ut.unit⁻¹.1) * f 3 +
          (f 1 * up.unit⁻¹.1) * (f 2 * uq.unit⁻¹.1) * (f 3 * ur.unit⁻¹.1) * q5 := by ring
      _ = q5 - (f 3 - f 2 * w_u) := by rw [h1, h2, h3, h5]; ring
      _ = 0 := by rw [hq5]; ring

end Bridge6Proof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgBridge6Bundle.{u, v} where
  mu2_swap01 := FptGysinBindAlg.mu2_swap01
  mu2_swap12 := FptGysinBindAlg.mu2_swap12
  mu2_diag01 := FptGysinBindAlg.mu2_diag01
  bridge6_swap01 := FptGysinBindAlg.bridge6_swap01
  bridge6_swap12 := FptGysinBindAlg.bridge6_swap12
  bridge6_swap23 := FptGysinBindAlg.bridge6_swap23
  bridge6_0154 := FptGysinBindAlg.bridge6_0154
  lambda3_add_cech_mu2 := FptGysinBindAlg.lambda3_add_cech_mu2
  bridge6_cech := FptGysinBindAlg.bridge6_cech
