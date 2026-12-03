-- Prove2me | solution 1 for ExactPatternStream.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:05:47.452227+00:00
-- url     : https://prove2.me/submissions/f5d92fa1-fcbf-4ece-9175-a5c21bb10d03

import Mathlib
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps

open ExactPatternStream
open scoped BigOperators

private def shift {A : Type*} (z : ℕ → A) (j : ℕ) := z (j + 1)
private def period {A : Type*} (z : ℕ → A) (p : ℕ) := ∀ j, z (j + p) = z j
private noncomputable def leastPeriod {A : Type*} (z : ℕ → A) := Function.minimalPeriod shift z

private theorem iterate_shift {A : Type*} (z : ℕ → A) (p j : ℕ) :
    shift^[p] z j = z (j + p) := by
  induction p generalizing j with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    change shift^[p] z (j+1) = _
    rw [ih]; congr 1; omega

private theorem period_iff_pt {A : Type*} (z : ℕ → A) (p : ℕ) :
    period z p ↔ Function.IsPeriodicPt shift p z := by
  change (∀ j, z (j + p) = z j) ↔ shift^[p] z = z
  simp only [funext_iff, iterate_shift]

private theorem period_iff_dvd {A : Type*} (z : ℕ → A) (p : ℕ) :
    period z p ↔ leastPeriod z ∣ p :=
  (period_iff_pt z p).trans Function.isPeriodicPt_iff_minimalPeriod_dvd

private theorem period_of_multiple {A : Type*} {z : ℕ → A} {a b : ℕ}
    (ha : period z a) (hd : a ∣ b) : period z b :=
  (period_iff_dvd z b).2 (((period_iff_dvd z a).1 ha).trans hd)

private def extension {A : Type*} {n : ℕ} (Y : Fin n → A) (p : ℕ)
    (hp : 0 < p) (hn : p ≤ n) (j : ℕ) : A :=
  Y ⟨j % p, (Nat.mod_lt _ hp).trans_le hn⟩

private theorem extension_period {A : Type*} {n : ℕ} (Y : Fin n → A) (p : ℕ)
    (hp : 0 < p) (hn : p ≤ n) : period (extension Y p hp hn) p := by
  intro j
  simp [extension]

private theorem extension_agrees {A : Type*} {n : ℕ} (Y : Fin n → A) (p : ℕ)
    (hp : 0 < p) (hn : p ≤ n)
    (hY : ∀ j (h : j + p < n), Y ⟨j + p, h⟩ = Y ⟨j, by omega⟩) (j : ℕ) (hj : j < n) :
    extension Y p hp hn j = Y ⟨j, hj⟩ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < p
    · simp [extension, Nat.mod_eq_of_lt h]
    · have he : j - p + p = j := by omega
      have h₀ := hY (j - p) (by omega)
      have h₁ := ih (j - p) (by omega) (by omega)
      simpa [he] using
        ((extension_period Y p hp hn (j - p)).trans (h₁.trans h₀.symm))

private theorem delta_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (T : Fin n → V) (p j : ℕ) (h : j + p < n) :
    T ⟨j + p, h⟩ - T ⟨j, by omega⟩ ∈ deltaSpan F T p :=
  Submodule.subset_span ⟨j, h, rfl⟩

/- The two periodic projections yield a recurrence of order a+b for any
   difference sequence, even after passing to the quotient by a third line. -/
private theorem extend_difference {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A B : ℕ → V) (a b p N : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hA : period A a) (hB : period B b) (D : Submodule F V) (hlen : a + b ≤ N)
    (hinit : ∀ j < N, (A (j+p) + B (j+p)) - (A j + B j) ∈ D) :
    ∀ j, (A (j+p) + B (j+p)) - (A j + B j) ∈ D := by
  let d := fun j => (A (j+p) + B (j+p)) - (A j + B j)
  have hrec (j : ℕ) : d (j+a+b) = d (j+a) + d (j+b) - d j := by
    dsimp [d]
    have hA₁ : A (j+a+b+p) = A (j+b+p) := by convert hA (j+b+p) using 2; omega
    have hA₂ : A (j+a+b) = A (j+b) := by convert hA (j+b) using 2; omega
    have hA₃ : A (j+a+p) = A (j+p) := by convert hA (j+p) using 2; omega
    have hB₁ : B (j+a+b+p) = B (j+a+p) := by convert hB (j+a+p) using 2; omega
    have hB₃ : B (j+b+p) = B (j+p) := by convert hB (j+p) using 2; omega
    rw [hA₁, hA₂, hA₃, hA j, hB₁, hB (j+a), hB₃, hB j]
    abel
  change ∀ j, d j ∈ D
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < N
    · exact hinit _ h
    · let t := j - (a + b)
      have hj : j = t + a + b := by dsimp [t]; omega
      rw [hj, hrec]
      exact D.sub_mem (D.add_mem (ih (t+a) (by omega)) (ih (t+b) (by omega))) (ih t (by omega))

private def infiniteDelta (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Z : ℕ → V) (p : ℕ) : Submodule F V :=
  Submodule.span F (Set.range fun j => Z (j+p) - Z j)

private theorem infiniteDelta_le_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Z : ℕ → V) (p : ℕ) (D : Submodule F V) :
    infiniteDelta F Z p ≤ D ↔ period (fun j => D.mkQ (Z j)) p := by
  rw [infiniteDelta, Submodule.span_le]
  constructor
  · intro h j
    exact (Submodule.Quotient.eq D).2 (h ⟨j, rfl⟩)
  · rintro h _ ⟨j, rfl⟩
    exact (Submodule.Quotient.eq D).1 (h j)

private theorem infiniteDelta_ne_bot {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Z : ℕ → V) {p : ℕ} (h : ¬ period Z p) : infiniteDelta F Z p ≠ ⊥ := by
  intro hb
  apply h
  intro j
  have hx : Z (j+p) - Z j ∈ infiniteDelta F Z p := Submodule.subset_span ⟨j, rfl⟩
  rw [hb] at hx
  exact sub_eq_zero.mp hx

/- For a nonzero line of differences, the quotient has a proper divisor of
   the full period. One prime divisor q singles out this line as Δ_(r/q). -/
private theorem line_of_prime {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Z : ℕ → V) (r p : ℕ) (hr : leastPeriod Z = r) (hrpos : 0 < r)
    (D : Submodule F V) (hdim : Module.finrank F D = 1)
    (hquot : period (fun j => D.mkQ (Z j)) p) (hp : ¬ period Z p) :
    ∃ q ∈ r.primeFactors, infiniteDelta F Z (r / q) = D := by
  let z := fun j => D.mkQ (Z j)
  let d := leastPeriod z
  have hR : period Z r := (period_iff_dvd Z r).2 (by rw [hr])
  have hdr : d ∣ r := (period_iff_dvd z r).1 (fun j => congrArg D.mkQ (hR j))
  have hdp : d ∣ p := (period_iff_dvd z p).1 hquot
  obtain ⟨k, hk⟩ := hdr
  have hk₁ : k ≠ 1 := by
    rintro rfl
    apply hp
    apply (period_iff_dvd Z p).2
    simpa [hr, hk] using hdp
  obtain ⟨q, hq, u, hu⟩ := Nat.exists_prime_and_dvd hk₁
  have hr' : r = (d * u) * q := by rw [hk, hu]; ring
  have hqr : q ∣ r := by rw [hr']; exact dvd_mul_left _ _
  have hdiv : r / q = d*u := by rw [hr', Nat.mul_div_cancel _ hq.pos]
  have hper : period z (r / q) := (period_iff_dvd z _).2 (hdiv ▸ dvd_mul_right d u)
  have hne : ¬ period Z (r / q) := by
    intro he
    have hle := (period_iff_pt Z _).1 he |>.minimalPeriod_le (n := r/q) (Nat.div_pos (Nat.le_of_dvd hrpos hqr) hq.pos)
    change leastPeriod Z ≤ _ at hle
    rw [hr] at hle
    exact (Nat.div_lt_self hrpos hq.one_lt).not_ge hle
  have hle := (infiniteDelta_le_iff Z (r/q) D).2 hper
  have hatom := Submodule.isAtom_iff_finrank_eq_one.mpr hdim
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqr, hrpos.ne'⟩, hle.eq_of_not_lt (fun hl => infiniteDelta_ne_bot Z hne (hatom.2 _ hl))⟩

private theorem prime_count_bound {r n : ℕ} (hr : 0 < r) (h : r ≤ n ^ 2) :
    (r.primeFactors.card : ℝ) ≤ 2 * Real.logb 2 n := by
  have hpow : 2 ^ r.primeFactors.card ≤ r := calc
    _ = ∏ _p ∈ r.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ r.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ r := Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0 : ℝ) < (2 : ℝ) ^ r.primeFactors.card by positivity)
    (show (2 : ℝ) ^ r.primeFactors.card ≤ (n : ℝ) ^ 2 by exact_mod_cast hpow.trans h)
  simpa [Real.logb_pow] using hlog

private theorem projection_period {F : Type*} [Field F] {n a : ℕ}
    (T : Fin n → Fin 2 → F) {U W : Submodule F (Fin 2 → F)} (h : IsCompl U W)
    (hspan : deltaSpan F T a = W) (j : ℕ) (hj : j+a < n) :
    U.projection W h (T ⟨j+a, hj⟩) = U.projection W h (T ⟨j, by omega⟩) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.projection_apply_eq_zero_iff h).2
  rw [← hspan]
  apply delta_mem

/-- Lemma 6.1, with at most 2 log₂ n distinct lines over every field. -/
theorem solution : ∃ K : ℝ, ∀ (F : Type*) [Field F] (n : ℕ) (T : Fin n → Fin 2 → F), 0 < n →
    (({S : Submodule F (Fin 2 → F) | Module.finrank F S = 1 ∧
        ∃ p : ℕ, 1 ≤ p ∧ 3 * p ≤ n ∧ deltaSpan F T p = S}.ncard : ℕ) : ℝ) ≤
      K * Real.logb 2 n := by
  classical
  refine ⟨2, ?_⟩
  intro F _ n T hn
  let lines := {S : Submodule F (Fin 2 → F) | Module.finrank F S = 1 ∧
      ∃ p : ℕ, 1 ≤ p ∧ 3*p ≤ n ∧ deltaSpan F T p = S}
  change (lines.ncard : ℝ) ≤ _
  by_cases htwo : ∃ U ∈ lines, ∃ W ∈ lines, U ≠ W
  · obtain ⟨U, ⟨hU, a, ha, han, haU⟩, W, ⟨hW, b, hb, hbn, hbW⟩, hUW⟩ := htwo
    have comp : IsCompl U W := (Submodule.isCompl_iff_disjoint U W (by simp [hU, hW])).2
      ((Submodule.isAtom_iff_finrank_eq_one.mpr hU).disjoint_of_ne (Submodule.isAtom_iff_finrank_eq_one.mpr hW) hUW)
    let Ya := fun i => W.projection U comp.symm (T i)
    let Yb := fun i => U.projection W comp (T i)
    let A := extension Ya a ha (by omega : a ≤ n)
    let B := extension Yb b hb (by omega : b ≤ n)
    let Z := fun j => A j + B j
    have hA : period A a := extension_period Ya a ha (by omega)
    have hB : period B b := extension_period Yb b hb (by omega)
    have hz (j : ℕ) (hj : j < n) : Z j = T ⟨j, hj⟩ := by
      change A j + B j = _
      have hpa := extension_agrees Ya a ha (by omega) (projection_period T comp.symm haU) j hj
      have hpb := extension_agrees Yb b hb (by omega) (projection_period T comp hbW) j hj
      change A j = _ at hpa
      change B j = _ at hpb
      rw [hpa, hpb]
      exact Submodule.projection_add_projection_eq_self comp.symm _
    have hcommon : period Z (a*b) := fun j => congrArg₂ (· + ·)
      (period_of_multiple hA (dvd_mul_right a b) j) (period_of_multiple hB (dvd_mul_left b a) j)
    let r := leastPeriod Z
    have hab : 0 < a*b := Nat.mul_pos ha hb
    have hr : 0 < r := ((period_iff_pt Z _).mp hcommon).minimalPeriod_pos hab
    have hrbound : r ≤ n^2 := calc
      _ ≤ a*b := ((period_iff_pt Z _).mp hcommon).minimalPeriod_le hab
      _ ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
    let cover := r.primeFactors.image fun q => infiniteDelta F Z (r/q)
    have hc : lines ⊆ (cover : Set _) := by
      rintro D ⟨hdim, p, hp, hpn, hspan⟩
      have hd : ∀ j, Z (j+p) - Z j ∈ D := by
        apply extend_difference A B a b p (n-p) ha hb hA hB D (by omega)
        intro j hj
        change Z (j+p) - Z j ∈ D
        rw [hz (j+p) (by omega), hz j (by omega), ← hspan]
        apply delta_mem
      have hnot : ¬ period Z p := by
        intro hper
        have hbot : deltaSpan F T p = ⊥ := by
          apply le_antisymm _ bot_le
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          rw [← hz (j+p) hj, ← hz j (by omega), hper j, sub_self]
          exact Submodule.zero_mem _
        have : D = ⊥ := hspan.symm.trans hbot
        exact (Submodule.isAtom_iff_finrank_eq_one.mpr hdim).ne_bot this
      have hquo : period (fun j => D.mkQ (Z j)) p :=
        fun j => (Submodule.Quotient.eq D).2 (hd j)
      obtain ⟨q, hq, he⟩ := line_of_prime Z r p rfl hr D hdim hquo hnot
      exact Finset.mem_image.mpr ⟨q, hq, he⟩
    have hcard : lines.ncard ≤ r.primeFactors.card := calc
      _ ≤ (cover : Set _).ncard := Set.ncard_le_ncard hc cover.finite_toSet
      _ = cover.card := by simp
      _ ≤ _ := Finset.card_image_le
    exact (show (lines.ncard : ℝ) ≤ r.primeFactors.card by exact_mod_cast hcard).trans (prime_count_bound hr hrbound)
  · by_cases hne : lines.Nonempty
    · obtain ⟨U, hU⟩ := hne
      obtain ⟨p, hp, hpn, _⟩ := hU.2
      have hs : lines ⊆ ({U} : Set _) := by
        intro W hW
        exact Set.mem_singleton_iff.mpr (by_contra fun h => htwo ⟨W, hW, U, ‹U ∈ lines›, h⟩)
      have hc : lines.ncard ≤ 1 := by simpa using Set.ncard_le_ncard hs (Set.finite_singleton U)
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show (0 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega))
      norm_num at hlog
      exact (show (lines.ncard : ℝ) ≤ 1 by exact_mod_cast hc).trans (by linarith)
    · have hempty := Set.not_nonempty_iff_eq_empty.mp hne
      have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      simp [hempty, hlog]
