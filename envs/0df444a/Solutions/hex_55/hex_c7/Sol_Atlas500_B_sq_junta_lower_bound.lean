-- Prove2me | solution 1 for Atlas500.B.sq_junta_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:55:53.094045+00:00
-- url     : https://prove2.me/submissions/fcc0a90b-5ebf-4a2b-98d6-d6c65870b196

import Mathlib
import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
open Atlas500.B
open scoped BigOperators

namespace SQJunta

/-- the ±1 parity character on coordinates `S` -/
noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i, (if i ∈ S ∧ x i = true then -1 else 1)

theorem chi_pm {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x = 1 ∨ chi S x = -1 := by
  unfold chi
  refine Finset.prod_induction _ (fun v => v = 1 ∨ v = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · intro i _; split_ifs <;> simp

theorem chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x * chi S x = 1 := by
  rcases chi_pm S x with h | h <;> rw [h] <;> norm_num

theorem sum_chi_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, chi S x * chi T x = if S = T then (2:ℝ) ^ n else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (if i ∈ S ∧ b = true then (-1:ℝ) else 1) *
    (if i ∈ T ∧ b = true then -1 else 1))]
  simp only [Fintype.sum_bool]
  split_ifs with hST
  · subst hST
    rw [Finset.prod_congr rfl (fun i _ => show _ = (2:ℝ) by split_ifs <;> simp_all <;> norm_num)]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra h; push Not at h; exact hST (Finset.ext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all


/-- Bessel's inequality for parity characters (unnormalised sums) -/
theorem bessel {n : ℕ} (F : Finset (Finset (Fin n))) (h : Cube n → ℝ) :
    ∑ S ∈ F, (∑ x, chi S x * h x) ^ 2 ≤ (2:ℝ) ^ n * ∑ x, h x ^ 2 := by
  set N : ℝ := (2:ℝ) ^ n with hN
  have hNpos : 0 < N := by positivity
  set c : Finset (Fin n) → ℝ := fun S => ∑ x, chi S x * h x with hc
  have h1 : ∑ x, h x * (∑ S ∈ F, c S * chi S x) = ∑ S ∈ F, c S ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [sq, hc]; simp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have h2 : ∑ x, (∑ S ∈ F, c S * chi S x) ^ 2 = N * ∑ S ∈ F, c S ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ S ∈ F, ∑ x, ∑ T ∈ F, c S * chi S x * (c T * chi T x) = N * c S * c S := by
      intro S hS
      rw [Finset.sum_comm]
      have e : ∀ T ∈ F, ∑ x, c S * chi S x * (c T * chi T x) = c S * c T * (if S = T then N else 0) := by
        intro T _
        rw [← sum_chi_mul S T, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [Finset.sum_congr rfl e]
      simp [Finset.sum_ite_eq, hS]; ring
    rw [Finset.sum_congr rfl this, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  have h0 : 0 ≤ ∑ x, (N * h x - ∑ S ∈ F, c S * chi S x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have expand : ∑ x, (N * h x - ∑ S ∈ F, c S * chi S x) ^ 2 =
      N ^ 2 * ∑ x, h x ^ 2 - 2 * N * ∑ x, h x * (∑ S ∈ F, c S * chi S x)
        + ∑ x, (∑ S ∈ F, c S * chi S x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [expand, h1, h2] at h0
  have : N * ∑ S ∈ F, c S ^ 2 ≤ N * (N * ∑ x, h x ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hNpos


/-- one query rules out at most `1/τ²` parities -/
theorem eliminate {n : ℕ} (F : Finset (Finset (Fin n))) (h : Cube n → ℝ) (hh : ∀ x, |h x| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ((F.filter (fun S => τ < |dollars n (fun x => chi S x * h x)|)).card : ℝ) * τ ^ 2 ≤ 1 := by
  set N : ℝ := (2:ℝ) ^ n with hN
  have hNpos : 0 < N := by positivity
  set Bad := F.filter (fun S => τ < |dollars n (fun x => chi S x * h x)|)
  have hb : ∀ S ∈ Bad, (τ * N) ^ 2 ≤ (∑ x, chi S x * h x) ^ 2 := by
    intro S hS
    simp only [Bad, Finset.mem_filter, dollars] at hS
    have := hS.2
    rw [abs_div, abs_of_pos hNpos, lt_div_iff₀ hNpos] at this
    have h0 : 0 ≤ τ * N := by positivity
    calc (τ * N) ^ 2 ≤ |∑ x, chi S x * h x| ^ 2 := pow_le_pow_left₀ h0 this.le 2
      _ = _ := sq_abs _
  have hsum : (Bad.card : ℝ) * (τ * N) ^ 2 ≤ ∑ S ∈ Bad, (∑ x, chi S x * h x) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hb
  have hbes := bessel Bad h
  have hh2 : ∑ x : Cube n, h x ^ 2 ≤ N := by
    calc ∑ x : Cube n, h x ^ 2 ≤ ∑ _x : Cube n, (1:ℝ) :=
          Finset.sum_le_sum (fun x _ => by
            have := hh x; rw [← sq_abs]; nlinarith [abs_nonneg (h x)])
      _ = N := by simp [hN, Finset.card_univ]
  have : (Bad.card : ℝ) * τ ^ 2 * N ^ 2 ≤ 1 * N ^ 2 := by
    have := le_trans hsum (le_trans hbes (mul_le_mul_of_nonneg_left hh2 hNpos.le))
    nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-! ### parities are juntas -/

noncomputable def par {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : Bool := decide (chi S x < 0)

theorem sign_par {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    (if par S x then (-1:ℝ) else 1) = chi S x := by
  unfold par; rcases chi_pm S x with h | h <;> rw [h] <;> norm_num

theorem par_junta {n s : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ s) : junta n s (par S) := by
  refine ⟨S, hS, fun x y hxy => ?_⟩
  unfold par chi
  congr 2
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ S
  · rw [hxy i hi]
  · simp [hi]

theorem dollars_add {n : ℕ} (f g : Cube n → ℝ) :
    dollars n (fun x => f x + g x) = dollars n f + dollars n g := by
  unfold dollars; rw [Finset.sum_add_distrib, add_div]

theorem dollars_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) : dollars n f ≤ dollars n g := by
  unfold dollars; exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

theorem disagree {n : ℕ} {S T : Finset (Fin n)} (hST : S ≠ T) :
    dollars n (fun x => indicator (par S x ≠ par T x)) = 1 / 2 := by
  have e : ∀ x, indicator (par S x ≠ par T x) = (1 - chi S x * chi T x) / 2 := by
    intro x
    rw [← sign_par S x, ← sign_par T x]
    cases par S x <;> cases par T x <;> simp [indicator]
  simp only [e, dollars]
  have : ∑ x : Cube n, (1 - chi S x * chi T x) / 2 = (2:ℝ) ^ n / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_chi_mul, if_neg hST]
    simp [Finset.card_univ]
  rw [this]; field_simp


/-! ### the adversary -/

section adversary
variable {n : ℕ} (query : List ℝ → Cube n → Bool → ℝ)

/-- target-independent part of a query -/
noncomputable def gq (a : List ℝ) (x : Cube n) : ℝ := (query a x false + query a x true) / 2
/-- target-dependent part of a query -/
noncomputable def hq (a : List ℝ) (x : Cube n) : ℝ := (query a x false - query a x true) / 2

/-- the adversary always answers the target-independent mean -/
noncomputable def adv : ℕ → List ℝ
  | 0 => []
  | k + 1 => adv k ++ [dollars n (gq query (adv k))]

theorem adv_length : ∀ k, (adv query k).length = k
  | 0 => rfl
  | k + 1 => by simp [adv, adv_length k]

theorem adv_take : ∀ m k, k ≤ m → (adv query m).take k = adv query k := by
  intro m
  induction m with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            rfl
  | succ m ih =>
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp [adv_length]
    · simp only [adv]
      rw [List.take_append_of_le_length (by rw [adv_length]; omega), ih k (by omega)]

theorem adv_getD (q k : ℕ) (hk : k < q) :
    (adv query q).getD k 0 = dollars n (gq query (adv query k)) := by
  have h1 : (adv query q).getD k 0 = ((adv query q).take (k + 1)).getD k 0 := by
    simp [List.getD_eq_getElem?_getD]
  rw [h1, adv_take query q (k + 1) (by omega)]
  simp [adv, List.getD_eq_getElem?_getD, adv_length]

theorem query_split (a : List ℝ) (S : Finset (Fin n)) (x : Cube n) :
    query a x (par S x) = gq query a x + chi S x * hq query a x := by
  rw [← sign_par S x]
  cases par S x <;> simp [gq, hq] <;> ring

end adversary

/-! ### main theorem -/

theorem sq_junta_lower_bound (n s q : ℕ) (τ ε : ℝ) (hτ : 0 < τ) (hε : ε < 1 / 4)
    (query : List ℝ → Cube n → Bool → ℝ) (hqb : ∀ a x y, |query a x y| ≤ 1)
    (output : List ℝ → Cube n → Bool)
    (hlearn : ∀ f : Cube n → Bool, junta n s f → ∀ a : List ℝ, a.length = q →
      (∀ k, k < q → |a.getD k 0 - dollars n (fun x => query (a.take k) x (f x))| ≤ τ) →
      dollars n (fun x => indicator (output a x ≠ f x)) ≤ ε) :
    (n.choose s : ℝ) ≤ q / τ ^ 2 + 1 := by
  by_contra hcon
  push Not at hcon
  set F : Finset (Finset (Fin n)) := Finset.univ.powersetCard s
  set Bad : ℕ → Finset (Finset (Fin n)) := fun k =>
    F.filter (fun S => τ < |dollars n (fun x => chi S x * hq query (adv query k) x)|)
  set U := (Finset.range q).biUnion Bad
  have hhq : ∀ k x, |hq query (adv query k) x| ≤ 1 := by
    intro k x
    simp only [hq, abs_div]
    have := abs_sub (query (adv query k) x false) (query (adv query k) x true)
    have h1 := hqb (adv query k) x false
    have h2 := hqb (adv query k) x true
    rw [abs_two]; linarith
  have hU : (U.card : ℝ) ≤ q / τ ^ 2 := by
    have hc : (U.card : ℝ) ≤ ∑ k ∈ Finset.range q, ((Bad k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hb : ∀ k, ((Bad k).card : ℝ) ≤ 1 / τ ^ 2 := by
      intro k
      rw [le_div_iff₀ (by positivity)]
      exact eliminate F _ (hhq k) hτ
    calc (U.card : ℝ) ≤ ∑ k ∈ Finset.range q, ((Bad k).card : ℝ) := hc
      _ ≤ ∑ _k ∈ Finset.range q, 1 / τ ^ 2 := Finset.sum_le_sum (fun k _ => hb k)
      _ = q / τ ^ 2 := by simp [div_eq_mul_inv]
  have hF : (F.card : ℝ) = n.choose s := by simp [F, Finset.card_powersetCard]
  have hsurv : 1 < (F \ U).card := by
    have h1 : F.card - U.card ≤ (F \ U).card := Finset.le_card_sdiff U F
    have h2 : (U.card : ℝ) + 1 < F.card := by rw [hF]; linarith
    have h3 : U.card + 1 < F.card := by exact_mod_cast h2
    omega
  obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.mp hsurv
  -- the adversary transcript is valid for every survivor
  have valid : ∀ R ∈ F \ U, dollars n (fun x => indicator (output (adv query q) x ≠ par R x)) ≤ ε := by
    intro R hR
    rw [Finset.mem_sdiff] at hR
    have hRs : R.card ≤ s := le_of_eq (Finset.mem_powersetCard.mp hR.1).2
    refine hlearn (par R) (par_junta R hRs) (adv query q) (adv_length query q) (fun k hk => ?_)
    rw [adv_getD query q k hk, adv_take query q k hk.le]
    simp only [query_split]
    rw [dollars_add]
    have hnb : R ∉ Bad k := fun h => hR.2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, h⟩)
    simp only [Bad, Finset.mem_filter, not_and, not_lt] at hnb
    have := hnb hR.1
    rw [show dollars n (gq query (adv query k)) - (dollars n (fun x => gq query (adv query k) x) +
      dollars n (fun x => chi R x * hq query (adv query k) x)) =
      -dollars n (fun x => chi R x * hq query (adv query k) x) by ring, abs_neg]
    exact this
  have h12 := disagree hST
  have tri : dollars n (fun x => indicator (par S x ≠ par T x)) ≤
      dollars n (fun x => indicator (output (adv query q) x ≠ par S x)) +
      dollars n (fun x => indicator (output (adv query q) x ≠ par T x)) := by
    rw [← dollars_add]
    refine dollars_mono (fun x => ?_)
    cases par S x <;> cases par T x <;> cases output (adv query q) x <;> simp [indicator]
  linarith [valid S hS, valid T hT]

end SQJunta

theorem solution (n s q : ℕ) (τ ε : ℝ) (hτ : 0 < τ) (hε : ε < 1 / 4)
    (query : List ℝ → Cube n → Bool → ℝ) (hqb : ∀ a x y, |query a x y| ≤ 1)
    (output : List ℝ → Cube n → Bool)
    (hlearn : ∀ f : Cube n → Bool, junta n s f → ∀ a : List ℝ, a.length = q →
      (∀ k, k < q → |a.getD k 0 - dollars n (fun x => query (a.take k) x (f x))| ≤ τ) →
      dollars n (fun x => indicator (output a x ≠ f x)) ≤ ε) :
    (n.choose s : ℝ) ≤ q / τ ^ 2 + 1 :=
  SQJunta.sq_junta_lower_bound n s q τ ε hτ hε query hqb output hlearn
