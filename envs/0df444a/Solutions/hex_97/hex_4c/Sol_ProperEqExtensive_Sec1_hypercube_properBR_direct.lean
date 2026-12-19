-- Prove2me | solution 1 for ProperEqExtensive.Sec1.hypercube_properBR_direct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:36:17.309115+00:00
-- url     : https://prove2.me/submissions/3718855b-2675-4e6b-801f-84eef4426120

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_b8.hex_31.Thm_ProperEqExtensive_Sec1_hypercube_mass_shift

noncomputable section

namespace ProperEqExtensive.HPD

open ProperEqExtensive

variable {d : ℕ}

/-- Utility of the vertex `e_A`. -/
def U (u : Fin d → ℝ) (A : Finset (Fin d)) : ℝ := ∑ k ∈ A, u k

/-- Largest (1-based) level whose singleton is strictly better than `e_A` (0 if none). -/
def Lv (u : Fin d → ℝ) (A : Finset (Fin d)) : ℕ :=
  ((Finset.univ.filter (fun i : Fin d => U u A < u i)).image (fun i : Fin d => i.val + 1)).sup id

/-- Largest (1-based) level in `A` (0 if `A = ∅`). -/
def mx (A : Finset (Fin d)) : ℕ := (A.image (fun i : Fin d => i.val + 1)).sup id

def M (u : Fin d → ℝ) (A : Finset (Fin d)) : ℕ := max (Lv u A) (mx A)

/-- Number of vertices with strictly higher utility. -/
def rk (u : Fin d → ℝ) (A : Finset (Fin d)) : ℕ :=
  (Finset.univ.filter (fun B : Finset (Fin d) => U u A < U u B)).card

/-- Integer exponent of the mass of `e_A`. -/
def tau (u : Fin d → ℝ) (A : Finset (Fin d)) : ℕ :=
  if 2 ≤ A.card then 4 * 2 ^ d * M u A + 2 * 2 ^ d + rk u A
  else if A = ∅ then 0 else 4 * 2 ^ d * mx A

lemma le_Lv {u : Fin d → ℝ} {A : Finset (Fin d)} {i : Fin d} (h : U u A < u i) :
    i.val + 1 ≤ Lv u A :=
  Finset.le_sup (f := id) (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)

lemma le_mx {A : Finset (Fin d)} {i : Fin d} (h : i ∈ A) : i.val + 1 ≤ mx A :=
  Finset.le_sup (f := id) (Finset.mem_image.2 ⟨i, h, rfl⟩)

lemma Lv_le {u : Fin d → ℝ} {A : Finset (Fin d)} {n : ℕ}
    (h : ∀ i : Fin d, U u A < u i → i.val + 1 ≤ n) : Lv u A ≤ n := by
  unfold Lv
  refine Finset.sup_le fun l hl => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
  exact h i (Finset.mem_filter.1 hi).2

lemma mx_le {A : Finset (Fin d)} {n : ℕ} (h : ∀ i ∈ A, i.val + 1 ≤ n) : mx A ≤ n := by
  unfold mx
  refine Finset.sup_le fun l hl => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
  exact h i hi

lemma U_le {u : Fin d → ℝ} (hu0 : ∀ i, u i ≤ 0) {A : Finset (Fin d)} {b : Fin d} (hb : b ∈ A) :
    U u A ≤ u b := by
  unfold U
  rw [← Finset.add_sum_erase A u hb]
  have : ∑ k ∈ A.erase b, u k ≤ 0 := Finset.sum_nonpos (fun k _ => hu0 k)
  linarith

lemma rk_le (u : Fin d → ℝ) (A : Finset (Fin d)) : rk u A ≤ 2 ^ d := by
  unfold rk
  calc _ ≤ (Finset.univ : Finset (Finset (Fin d))).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ d := by simp

lemma rk_lt {u : Fin d → ℝ} {A A' : Finset (Fin d)} (h : U u A < U u A') : rk u A' < rk u A := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun B hB => ?_, fun hsub => ?_⟩
  · have := (Finset.mem_filter.1 hB).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans this⟩
  · have := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ A', h⟩))).2
    exact lt_irrefl _ this

lemma mx_single (i : Fin d) : mx {i} = i.val + 1 := by simp [mx]

lemma tau_empty (u : Fin d → ℝ) : tau u ∅ = 0 := by simp [tau]

lemma tau_single (u : Fin d → ℝ) (i : Fin d) : tau u {i} = 4 * 2 ^ d * (i.val + 1) := by
  simp [tau, mx_single]

lemma tau_big (u : Fin d → ℝ) {A : Finset (Fin d)} (h : 2 ≤ A.card) :
    tau u A = 4 * 2 ^ d * M u A + 2 * 2 ^ d + rk u A := by simp [tau, h]

/-- The exponent gap: a strictly worse vertex has a strictly larger exponent. -/
lemma tau_gap {u : Fin d → ℝ} (hu0 : ∀ i, u i ≤ 0) (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i)
    {A A' : Finset (Fin d)} (h : U u A < U u A') : tau u A' + 1 ≤ tau u A := by
  have hsl : ∀ i j : Fin d, u i < u j → j < i := by
    intro i j hij; by_contra hc; exact absurd (hsort i j (not_lt.1 hc)) (not_le.2 hij)
  have hA0 : A ≠ ∅ := by
    intro hA; subst hA
    have : ∑ k ∈ A', u k ≤ 0 := Finset.sum_nonpos (fun k _ => hu0 k)
    simp [U] at h; linarith
  have hrk := rk_le u A'
  have hrk2 := rk_le u A
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  -- key monotonicity facts
  have hLL : Lv u A' ≤ Lv u A := Lv_le fun i hi => le_Lv (h.trans hi)
  have hmL : mx A' ≤ Lv u A := mx_le fun b hb => le_Lv (lt_of_lt_of_le h (U_le hu0 hb))
  have hM : M u A' ≤ M u A := (max_le hLL hmL).trans (le_max_left _ _)
  by_cases h2 : 2 ≤ A.card
  · by_cases h2' : 2 ≤ A'.card
    · have := rk_lt h
      rw [tau_big u h2, tau_big u h2']
      have : 4 * 2 ^ d * M u A' ≤ 4 * 2 ^ d * M u A := Nat.mul_le_mul_left _ hM
      omega
    · by_cases hA'0 : A' = ∅
      · subst hA'0; rw [tau_empty, tau_big u h2]; omega
      · have hc : A'.card = 1 := by
          have : A'.card ≠ 0 := fun hh => hA'0 (Finset.card_eq_zero.1 hh)
          omega
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
        have hi : U u A < u i := by simpa [U] using h
        have h1 : i.val + 1 ≤ M u A := (le_Lv hi).trans (le_max_left _ _)
        rw [tau_big u h2, tau_single]
        have : 4 * 2 ^ d * (i.val + 1) ≤ 4 * 2 ^ d * M u A := Nat.mul_le_mul_left _ h1
        omega
  · have hc : A.card = 1 := by
      have : A.card ≠ 0 := fun hh => hA0 (Finset.card_eq_zero.1 hh)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
    have hi : u i < U u A' := by simpa [U] using h
    by_cases h2' : 2 ≤ A'.card
    · -- `{i}` strictly worse than `A'`: level of `i` exceeds `M A'`
      have h1 : M u A' + 1 ≤ i.val + 1 := by
        have hL : Lv u A' ≤ i.val := Lv_le fun k hk => by
          have := hsl i k (hi.trans hk); exact this
        have hm : mx A' ≤ i.val := mx_le fun b hb => by
          have := hsl i b (lt_of_lt_of_le hi (U_le hu0 hb)); exact this
        have := max_le hL hm
        simp only [M]; omega
      rw [tau_big u h2', tau_single]
      have : 4 * 2 ^ d * (M u A' + 1) ≤ 4 * 2 ^ d * (i.val + 1) := Nat.mul_le_mul_left _ h1
      have e : 4 * 2 ^ d * (M u A' + 1) = 4 * 2 ^ d * M u A' + 4 * 2 ^ d := by ring
      omega
    · by_cases hA'0 : A' = ∅
      · subst hA'0; rw [tau_empty, tau_single]
        have : 4 * 2 ^ d * 1 ≤ 4 * 2 ^ d * (i.val + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have hc' : A'.card = 1 := by
          have : A'.card ≠ 0 := fun hh => hA'0 (Finset.card_eq_zero.1 hh)
          omega
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc'
        have hij : u i < u j := by simpa [U] using h
        have hji := hsl i j hij
        rw [tau_single, tau_single]
        have hji' : j.val + 1 + 1 ≤ i.val + 1 := by have := Fin.lt_def.1 hji; omega
        have : 4 * 2 ^ d * (j.val + 1 + 1) ≤ 4 * 2 ^ d * (i.val + 1) := Nat.mul_le_mul_left _ hji'
        have e : 4 * 2 ^ d * (j.val + 1 + 1) = 4 * 2 ^ d * (j.val + 1) + 4 * 2 ^ d := by ring
        omega

section weights
variable (u : Fin d → ℝ) (θ : ℝ)

/-- Shift amounts `η_B = θ^{τ(B)}`. -/
def eta (B : Finset (Fin d)) : ℝ := θ ^ tau u B

/-- The vertex weights obtained from the mass shift with target `x_i = e^{i+1}`, `e = θ^{4·2^d}`. -/
def lam (A : Finset (Fin d)) : ℝ :=
  (if 2 ≤ A.card then eta u θ A else 0)
    - ∑ i, (if A = {i} then
        (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), eta u θ B)
          - (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1)
        else 0)
    + (if A = ∅ then
        1 - ∑ i : Fin d, (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) +
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card), ((B.card : ℝ) - 1) * eta u θ B
        else 0)

variable {u θ}

lemma eta_small (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) {B : Finset (Fin d)} (hB : 2 ≤ B.card) {i : Fin d}
    (hi : i ∈ B) : eta u θ B ≤ (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) / 2 ^ (d + 1) := by
  have hθ1 : θ ≤ 1 := by linarith
  have ht : 4 * 2 ^ d * ((i : ℕ) + 1) + 2 * 2 ^ d ≤ tau u B := by
    rw [tau_big u hB]
    have h1 : (i : ℕ) + 1 ≤ M u B := (le_mx hi).trans (le_max_right _ _)
    have : 4 * 2 ^ d * ((i : ℕ) + 1) ≤ 4 * 2 ^ d * M u B := Nat.mul_le_mul_left _ h1
    omega
  unfold eta
  calc θ ^ tau u B ≤ θ ^ (4 * 2 ^ d * ((i : ℕ) + 1) + 2 * 2 ^ d) :=
        pow_le_pow_of_le_one hθ0.le hθ1 ht
    _ = (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) * θ ^ (2 * 2 ^ d) := by rw [pow_add, pow_mul]
    _ ≤ (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) * (1 / 2) ^ (d + 1) := by
        gcongr
        calc θ ^ (2 * 2 ^ d) ≤ (1 / 2) ^ (2 * 2 ^ d) := pow_le_pow_left₀ hθ0.le hθ2 _
          _ ≤ (1 / 2) ^ (d + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by have := Nat.lt_two_pow_self (n := d); omega)
    _ = _ := by rw [one_div, inv_pow, div_eq_mul_inv]

lemma lam_big {A : Finset (Fin d)} (h2 : 2 ≤ A.card) : lam u θ A = θ ^ tau u A := by
  have hne : ∀ i : Fin d, A ≠ {i} := by
    intro i h; rw [h, Finset.card_singleton] at h2; omega
  have hA0 : A ≠ ∅ := by intro h; rw [h, Finset.card_empty] at h2; omega
  simp [lam, h2, hne, hA0, eta]

lemma S_bounds (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) (j : Fin d) :
    0 ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B ∧ 2 ≤ B.card), eta u θ B ∧
    ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B ∧ 2 ≤ B.card), eta u θ B ≤
      (θ ^ (4 * 2 ^ d)) ^ ((j : ℕ) + 1) / 2 := by
  refine ⟨Finset.sum_nonneg fun B _ => by unfold eta; positivity, ?_⟩
  calc _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B ∧ 2 ≤ B.card),
        (θ ^ (4 * 2 ^ d)) ^ ((j : ℕ) + 1) / 2 ^ (d + 1) :=
        Finset.sum_le_sum fun B hB => by
          have hB' := (Finset.mem_filter.1 hB).2
          exact eta_small hθ0 hθ2 hB'.2 hB'.1
    _ ≤ ∑ B : Finset (Fin d), (θ ^ (4 * 2 ^ d)) ^ ((j : ℕ) + 1) / 2 ^ (d + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp; ring

lemma lam_single (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) (j : Fin d) :
    θ ^ tau u {j} / 2 ≤ lam u θ {j} ∧ lam u θ {j} ≤ θ ^ tau u {j} := by
  have hS := S_bounds (u := u) hθ0 hθ2 j
  have hv : lam u θ {j} = (θ ^ (4 * 2 ^ d)) ^ ((j : ℕ) + 1) -
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B ∧ 2 ≤ B.card), eta u θ B := by
    unfold lam
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [if_neg]; intro h; exact hij (Finset.singleton_inj.1 h).symm) (by simp), if_pos rfl]
    simp
  have ht : θ ^ tau u {j} = (θ ^ (4 * 2 ^ d)) ^ ((j : ℕ) + 1) := by rw [tau_single, pow_mul]
  rw [hv, ht]
  constructor <;> linarith [hS.1, hS.2]

lemma lam_empty (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) : (1 / 2) ^ d ≤ lam u θ ∅ := by
  have hne : ∀ i : Fin d, (∅ : Finset (Fin d)) ≠ {i} := fun i h =>
    (Finset.singleton_ne_empty i) h.symm
  have he : θ ^ (4 * 2 ^ d) ≤ 1 / 2 :=
    (pow_le_of_le_one hθ0.le (by linarith) (by positivity)).trans hθ2
  have he0 : 0 < θ ^ (4 * 2 ^ d) := by positivity
  have hgeo : ∑ i : Fin d, (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) ≤ 1 - (1 / 2) ^ d := by
    have hle : ∑ i : Fin d, (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) ≤ ∑ i : Fin d, (1 / 2 : ℝ) ^ ((i : ℕ) + 1) :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ he0.le he _
    have hg : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)), hg] at hle
    exact hle
  have hnn : 0 ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
      ((B.card : ℝ) - 1) * eta u θ B := by
    refine Finset.sum_nonneg fun B hB => ?_
    have hc := (Finset.mem_filter.1 hB).2
    have : (1 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 1 ≤ B.card)
    exact mul_nonneg (by linarith) (by unfold eta; positivity)
  have hv : lam u θ ∅ = 1 - ∑ i : Fin d, (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1) +
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card), ((B.card : ℝ) - 1) * eta u θ B := by
    simp [lam, hne]
  rw [hv]; linarith

lemma lam_lower (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) (A : Finset (Fin d)) :
    θ ^ tau u A / 2 ^ d ≤ lam u θ A := by
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hp : 0 ≤ θ ^ tau u A := by positivity
  by_cases h2 : 2 ≤ A.card
  · rw [lam_big h2]; exact div_le_self hp h2d
  · by_cases hA0 : A = ∅
    · subst hA0; rw [tau_empty, pow_zero]
      have := lam_empty (u := u) hθ0 hθ2
      simpa [one_div, inv_pow] using this
    · have hc : A.card = 1 := by
        have : A.card ≠ 0 := fun hh => hA0 (Finset.card_eq_zero.1 hh)
        omega
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc
      have hd : 1 ≤ d := by have := j.2; omega
      have h22 : (2 : ℝ) ≤ 2 ^ d := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
      refine le_trans ?_ (lam_single (u := u) hθ0 hθ2 j).1
      exact div_le_div_of_nonneg_left hp (by norm_num) h22

lemma lam_upper (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2) {A : Finset (Fin d)} (hA0 : A ≠ ∅) :
    lam u θ A ≤ θ ^ tau u A := by
  by_cases h2 : 2 ≤ A.card
  · rw [lam_big h2]
  · have hc : A.card = 1 := by
      have : A.card ≠ 0 := fun hh => hA0 (Finset.card_eq_zero.1 hh)
      omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc
    exact (lam_single hθ0 hθ2 j).2

end weights

/-- Vertex of the hypercube with support `A`. -/
def vtx (A : Finset (Fin d)) : Fin d → ℝ := fun i => if i ∈ A then 1 else 0

lemma vtx_inj : Function.Injective (vtx (d := d)) := by
  intro A B h
  ext i
  have := congrFun h i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all [vtx]

lemma V_eq : (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0)) =
    Finset.univ.image (vtx (d := d)) := by
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨Finset.univ.filter (fun i => b i = true), by funext i; simp [vtx]⟩
  · rintro ⟨A, rfl⟩
    exact ⟨fun i => decide (i ∈ A), by funext i; simp [vtx]⟩

lemma filter_vtx (A : Finset (Fin d)) : Finset.univ.filter (fun i => vtx A i = 1) = A := by
  ext i; by_cases h : i ∈ A <;> simp [vtx, h]

lemma ip_vtx (u : Fin d → ℝ) (A : Finset (Fin d)) : ip u (vtx A) = U u A := by
  unfold ip vtx U
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1; ext; simp

theorem main {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0)
    (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i) (ε : ℝ) (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hθε : θ * 2 ^ d ≤ ε) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun i => (θ ^ (4 * 2 ^ d)) ^ (i.val + 1)) := by
  set w : (Fin d → ℝ) → ℝ := fun s => lam u θ (Finset.univ.filter (fun i => s i = 1)) with hw
  have wv : ∀ A, w (vtx A) = lam u θ A := fun A => by simp only [hw, filter_vtx]
  have hms := Sec1.hypercube_mass_shift d (fun i => (θ ^ (4 * 2 ^ d)) ^ ((i : ℕ) + 1)) (eta u θ)
    (lam u θ) (fun A => rfl)
  have hinj : ∀ A ∈ (Finset.univ : Finset (Finset (Fin d))), ∀ B ∈ (Finset.univ : Finset (Finset (Fin d))),
      vtx A = vtx B → A = B := fun A _ B _ h => vtx_inj h
  have hpos : ∀ A, 0 < lam u θ A := fun A =>
    lt_of_lt_of_le (by positivity) (lam_lower (u := u) hθ0 hθ2 A)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [V_eq] at hs
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hs
    rw [wv]; exact hpos A
  · rw [V_eq, Finset.sum_image hinj]
    simp_rw [wv]; exact hms.1
  · rw [V_eq, Finset.sum_image hinj]
    funext k
    rw [Finset.sum_apply]
    simp_rw [wv, Pi.smul_apply, smul_eq_mul, vtx]
    exact (hms.2.1 k).symm
  · intro s hs s' hs' hlt
    rw [V_eq] at hs hs'
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨A', -, rfl⟩ := Finset.mem_image.1 hs'
    rw [ip_vtx, ip_vtx] at hlt
    rw [wv, wv]
    have hgap := tau_gap hu0 hsort hlt
    have hA0 : A ≠ ∅ := by
      intro hA; subst hA
      have : ∑ k ∈ A', u k ≤ 0 := Finset.sum_nonpos (fun k _ => hu0 k)
      simp [U] at hlt; linarith
    have h1 := lam_upper (u := u) hθ0 hθ2 hA0
    have h2 := lam_lower (u := u) hθ0 hθ2 A'
    have hθ1 : θ ≤ 1 := by linarith
    have h3 : θ ^ tau u A ≤ θ * θ ^ tau u A' := by
      calc θ ^ tau u A ≤ θ ^ (tau u A' + 1) := pow_le_pow_of_le_one hθ0.le hθ1 hgap
        _ = θ * θ ^ tau u A' := by ring
    have h2d : (0 : ℝ) < 2 ^ d := by positivity
    have h4 : θ ^ tau u A' ≤ 2 ^ d * lam u θ A' := by
      rw [div_le_iff₀ h2d] at h2; linarith
    have hl := hpos A'
    calc lam u θ A ≤ θ * θ ^ tau u A' := h1.trans h3
      _ ≤ θ * (2 ^ d * lam u θ A') := by gcongr
      _ = (θ * 2 ^ d) * lam u θ A' := by ring
      _ ≤ ε * lam u θ A' := by gcongr

end ProperEqExtensive.HPD

end

open ProperEqExtensive in
theorem solution {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0)
    (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i) (ε θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hθε : θ * 2 ^ d ≤ ε) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun i => (θ ^ (4 * 2 ^ d)) ^ (i.val + 1)) :=
  ProperEqExtensive.HPD.main u hu0 hsort ε θ hθ0 hθ2 hθε
