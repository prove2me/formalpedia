-- Prove2me | solution 1 for AdessoEoF.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:19:59.592337+00:00
-- url     : https://prove2.me/submissions/5a71d661-1b2f-49e6-a098-deff30b572d8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Theorems.hex_f3.hex_83.Thm_AdessoEoF_theorem_2

open scoped ENNReal ComplexConjugate

open AdessoEoF

namespace WT1

section Sandwich

variable {ι : Type}

/-- `⟨x, y⟩ = ∑ conj(x a) y a`. -/
noncomputable def ip (x y : ι → ℂ) : ℂ := ∑' a, conj (x a) * y a

lemma summ_mul_norm (x u : ι → ℂ) (hx : Summable (fun a => ‖x a‖ ^ 2))
    (hu : Summable (fun a => ‖u a‖ ^ 2)) : Summable (fun a => ‖x a‖ * ‖u a‖) := by
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) ((hx.add hu).div_const 2)
  nlinarith [sq_nonneg (‖x a‖ - ‖u a‖)]

lemma tsum_mul_norm_le (x u : ι → ℂ) (hx : Summable (fun a => ‖x a‖ ^ 2))
    (hu : Summable (fun a => ‖u a‖ ^ 2)) :
    ∑' a, ‖x a‖ * ‖u a‖ ≤ (∑' a, ‖x a‖ ^ 2 + ∑' a, ‖u a‖ ^ 2) / 2 := by
  rw [← hx.tsum_add hu, ← tsum_div_const]
  refine (summ_mul_norm x u hx hu).tsum_le_tsum (fun a => ?_) ((hx.add hu).div_const 2)
  nlinarith [sq_nonneg (‖x a‖ - ‖u a‖)]

lemma summ_ip (x u : ι → ℂ) (hx : Summable (fun a => ‖x a‖ ^ 2))
    (hu : Summable (fun a => ‖u a‖ ^ 2)) : Summable (fun a => conj (x a) * u a) := by
  refine Summable.of_norm_bounded (summ_mul_norm x u hx hu) (fun a => ?_)
  rw [norm_mul, Complex.norm_conj]

/-- The general sandwich identity `⟨x, ρ y⟩ = ∑ₖ μₖ ⟨x, vₖ⟩⟨vₖ, y⟩`. -/
lemma sandwich (ρ : ι → ι → ℂ) (μ : ℕ → ℝ) (v : ℕ → ι → ℂ) (hμ0 : ∀ k, 0 ≤ μ k)
    (hon : IsOrthonormalOn μ v)
    (hρ : ∀ a b, HasSum (fun k => (μ k : ℂ) * v k a * conj (v k b)) (ρ a b))
    (hμs : Summable μ) (x y : ι → ℂ) (hx : Summable (fun a => ‖x a‖ ^ 2))
    (hy : Summable (fun a => ‖y a‖ ^ 2)) :
    ∑' a, conj (x a) * ∑' b, ρ a b * y b = ∑' k, (μ k : ℂ) * ip x (v k) * ip (v k) y := by
  -- unit norms
  have hv : ∀ k, μ k ≠ 0 → HasSum (fun a => ‖v k a‖ ^ 2) 1 := by
    intro k hk
    have := Complex.hasSum_re (hon k k hk hk)
    rw [if_pos rfl, Complex.one_re] at this
    have e : (fun a => (conj (v k a) * v k a).re) = fun a => ‖v k a‖ ^ 2 := by
      funext a; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [e] at this; exact this
  set Mx := (∑' a, ‖x a‖ ^ 2 + 1) / 2 with hMx
  set My := (∑' a, ‖y a‖ ^ 2 + 1) / 2 with hMy
  set F : ℕ × (ι × ι) → ℂ := fun p =>
    conj (x p.2.1) * ((μ p.1 : ℂ) * v p.1 p.2.1 * conj (v p.1 p.2.2)) * y p.2.2 with hF
  set G : ℕ × (ι × ι) → ℝ := fun p =>
    μ p.1 * ((‖x p.2.1‖ * ‖v p.1 p.2.1‖) * (‖v p.1 p.2.2‖ * ‖y p.2.2‖)) with hG
  have hG0 : 0 ≤ G := fun p => by simp only [hG]; exact mul_nonneg (hμ0 _) (by positivity)
  have hGk : ∀ k, Summable (fun p : ι × ι => G (k, p)) ∧
      ∑' p : ι × ι, G (k, p) ≤ μ k * (Mx * My) := by
    intro k
    by_cases hk : μ k = 0
    · simp only [hG, hk, zero_mul]
      exact ⟨summable_zero, by simp⟩
    have h1 := summ_mul_norm x (v k) hx (hv k hk).summable
    have h2 : Summable (fun b => ‖v k b‖ * ‖y b‖) := summ_mul_norm (v k) y (hv k hk).summable hy
    have hprod := h1.mul_of_nonneg h2 (fun a => by positivity) (fun b => by positivity)
    have hs : Summable (fun p : ι × ι => G (k, p)) := by
      simp only [hG]; exact hprod.mul_left _
    refine ⟨hs, ?_⟩
    simp only [hG]
    rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm (f := fun a => ‖x a‖ * ‖v k a‖)
      (g := fun b => ‖v k b‖ * ‖y b‖) (by simpa only [Real.norm_eq_abs] using h1.abs)
      (by simpa only [Real.norm_eq_abs] using h2.abs)]
    apply mul_le_mul_of_nonneg_left _ (hμ0 k)
    have b1 := tsum_mul_norm_le x (v k) hx (hv k hk).summable
    have b2 := tsum_mul_norm_le (v k) y (hv k hk).summable hy
    rw [(hv k hk).tsum_eq] at b1 b2
    apply mul_le_mul (by simpa [hMx] using b1) (by rw [hMy]; linarith) (tsum_nonneg fun b => by positivity)
      (by positivity)
  have hGs : Summable G := by
    rw [summable_prod_of_nonneg hG0]
    refine ⟨fun k => (hGk k).1, ?_⟩
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun p => hG0 _) (fun k => (hGk k).2)
      (hμs.mul_right _)
  have hFs : Summable F := by
    refine Summable.of_norm_bounded hGs (fun p => ?_)
    simp only [hF, hG, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hμ0 _)]
    apply le_of_eq; ring
  -- RHS as iterated sum over k then (a, b)
  have hR : ∀ k, (μ k : ℂ) * ip x (v k) * ip (v k) y = ∑' p : ι × ι, F (k, p) := by
    intro k
    by_cases hk : μ k = 0
    · simp [hF, hk]
    have h1 := summ_ip x (v k) hx (hv k hk).summable
    have h2 := summ_ip (v k) y (hv k hk).summable hy
    unfold ip
    have n1 : Summable (fun a => ‖conj (x a) * v k a‖) :=
      (summ_mul_norm x (v k) hx (hv k hk).summable).congr (fun a => by rw [norm_mul, Complex.norm_conj])
    have n2 : Summable (fun b => ‖conj (v k b) * y b‖) :=
      (summ_mul_norm (v k) y (hv k hk).summable hy).congr (fun b => by rw [norm_mul, Complex.norm_conj])
    rw [mul_assoc, tsum_mul_tsum_of_summable_norm n1 n2, ← tsum_mul_left]
    congr 1; funext p
    simp only [hF]; ring
  -- LHS as iterated sum over (a, b) then k
  have hL : ∀ a b, conj (x a) * (ρ a b * y b) = ∑' k, F (k, (a, b)) := by
    intro a b
    rw [← (hρ a b).tsum_eq, ← tsum_mul_right, ← tsum_mul_left]
    congr 1; funext k
    simp only [hF]; ring
  have hFs' : Summable (fun p : (ι × ι) × ℕ => F (p.2, p.1)) :=
    hFs.comp_injective (Equiv.prodComm (ι × ι) ℕ).injective
  calc ∑' a, conj (x a) * ∑' b, ρ a b * y b
      = ∑' a, ∑' b, ∑' k, F (k, (a, b)) := by
        congr 1; funext a
        rw [← tsum_mul_left]
        congr 1; funext b
        exact hL a b
    _ = ∑' p : ι × ι, ∑' k, F (k, p) := by
        rw [(hFs'.prod).tsum_prod]
    _ = ∑' p : (ι × ι) × ℕ, F (p.2, p.1) := by
        rw [hFs'.tsum_prod]
    _ = ∑' p : ℕ × (ι × ι), F p := by
        exact (Equiv.prodComm (ι × ι) ℕ).tsum_eq F
    _ = ∑' k, ∑' p : ι × ι, F (k, p) := hFs.tsum_prod
    _ = ∑' k, (μ k : ℂ) * ip x (v k) * ip (v k) y := by
        congr 1; funext k; exact (hR k).symm

end Sandwich

section Unique

variable {ι : Type}

lemma ip_conj (x y : ι → ℂ) : ip y x = conj (ip x y) := by
  unfold ip
  rw [Complex.conj_tsum]
  congr 1; funext a
  simp [mul_comm]

lemma unit_of_on (μ : ℕ → ℝ) (v : ℕ → ι → ℂ) (hon : IsOrthonormalOn μ v) (k : ℕ) (hk : μ k ≠ 0) :
    HasSum (fun a => ‖v k a‖ ^ 2) 1 := by
  have := Complex.hasSum_re (hon k k hk hk)
  rw [if_pos rfl, Complex.one_re] at this
  have e : (fun a => (conj (v k a) * v k a).re) = fun a => ‖v k a‖ ^ 2 := by
    funext a; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [e] at this; exact this

lemma ip_on (μ : ℕ → ℝ) (v : ℕ → ι → ℂ) (hon : IsOrthonormalOn μ v) (n n0 : ℕ) (hn : μ n ≠ 0)
    (hn0 : μ n0 ≠ 0) : ip (v n) (v n0) = if n = n0 then 1 else 0 :=
  (hon n n0 hn hn0).tsum_eq

lemma collapse_r (μ : ℕ → ℝ) (v : ℕ → ι → ℂ) (hon : IsOrthonormalOn μ v) (n0 : ℕ) (hn0 : μ n0 ≠ 0)
    (c : ℕ → ℂ) : ∑' n, (μ n : ℂ) * c n * ip (v n) (v n0) = (μ n0 : ℂ) * c n0 := by
  rw [tsum_eq_single n0]
  · rw [ip_on μ v hon n0 n0 hn0 hn0, if_pos rfl, mul_one]
  · intro n hn
    by_cases h : μ n = 0
    · simp [h]
    · rw [ip_on μ v hon n n0 h hn0, if_neg hn, mul_zero]

lemma collapse_l (μ : ℕ → ℝ) (v : ℕ → ι → ℂ) (hon : IsOrthonormalOn μ v) (n0 : ℕ) (hn0 : μ n0 ≠ 0)
    (c : ℕ → ℂ) : ∑' n, (μ n : ℂ) * ip (v n0) (v n) * c n = (μ n0 : ℂ) * c n0 := by
  rw [tsum_eq_single n0]
  · rw [ip_on μ v hon n0 n0 hn0 hn0, if_pos rfl, mul_one]
  · intro n hn
    by_cases h : μ n = 0
    · simp [h]
    · rw [ip_on μ v hon n0 n hn0 h, if_neg (Ne.symm hn), mul_zero, zero_mul]

lemma bessel2 (μ : ℕ → ℝ) (w : ℕ → ι → ℂ) (hon : IsOrthonormalOn μ w) (x : ι → ℂ)
    (hx : HasSum (fun a => ‖x a‖ ^ 2) 1) (L : Finset ℕ) (hL : ∀ l ∈ L, μ l ≠ 0) :
    ∑ l ∈ L, ‖ip (w l) x‖ ^ 2 ≤ 1 := by
  set c : ℕ → ℂ := fun l => ip (w l) x with hc
  set g : ι → ℂ := fun a => ∑ l ∈ L, c l * w l a with hg
  have hw : ∀ l ∈ L, HasSum (fun a => ‖w l a‖ ^ 2) 1 := fun l hl => unit_of_on μ w hon l (hL l hl)
  have h1 : HasSum (fun a => conj (x a) * x a) 1 := by
    have e : (fun a => conj (x a) * x a) = fun a => ((‖x a‖ ^ 2 : ℝ) : ℂ) := by
      funext a; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e]
    have := hx.mapL Complex.ofRealCLM
    simpa using this
  have h2 : HasSum (fun a => conj (x a) * g a) (∑ l ∈ L, c l * conj (c l)) := by
    have e : (fun a => conj (x a) * g a) = fun a => ∑ l ∈ L, c l * (conj (x a) * w l a) := by
      funext a; simp only [hg, Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    rw [e]
    apply hasSum_sum; intro l hl
    have := (summ_ip x (w l) hx.summable (hw l hl).summable).hasSum.mul_left (c l)
    have e2 : ∑' a, conj (x a) * w l a = conj (c l) := by
      rw [hc]
      show ip x (w l) = conj (ip (w l) x)
      rw [ip_conj x (w l), Complex.conj_conj]
    rw [e2] at this; exact this
  have h3 : HasSum (fun a => conj (g a) * x a) (∑ l ∈ L, conj (c l) * c l) := by
    have e : (fun a => conj (g a) * x a) = fun a => ∑ l ∈ L, conj (c l) * (conj (w l a) * x a) := by
      funext a; simp only [hg, map_sum, map_mul, Finset.sum_mul]; apply Finset.sum_congr rfl
      intro l _; ring
    rw [e]
    apply hasSum_sum; intro l hl
    exact (summ_ip (w l) x (hw l hl).summable hx.summable).hasSum.mul_left (conj (c l))
  have h4 : HasSum (fun a => conj (g a) * g a)
      (∑ l ∈ L, ∑ l' ∈ L, conj (c l) * c l' * (if l = l' then 1 else 0)) := by
    have e : (fun a => conj (g a) * g a) = fun a =>
        ∑ l ∈ L, ∑ l' ∈ L, conj (c l) * c l' * (conj (w l a) * w l' a) := by
      funext a
      simp only [hg, map_sum, map_mul, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro l' _
      ring
    rw [e]
    apply hasSum_sum; intro l hl
    apply hasSum_sum; intro l' hl'
    exact (hon l l' (hL l hl) (hL l' hl')).mul_left _
  have hS : ∑ l ∈ L, ∑ l' ∈ L, conj (c l) * c l' * (if l = l' then (1 : ℂ) else 0) =
      ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl; intro l hl
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd hl h
  have hS2 : ∑ l ∈ L, c l * conj (c l) = ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl; intro l _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hS3 : ∑ l ∈ L, conj (c l) * c l = ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hS2]; apply Finset.sum_congr rfl; intro l _; ring
  have htot : HasSum (fun a => conj (x a - g a) * (x a - g a))
      (1 - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ)) := by
    have := ((h1.sub h2).sub h3).add h4
    rw [hS, hS2, hS3] at this
    have hfun : (fun a => conj (x a - g a) * (x a - g a)) = (fun a =>
        conj (x a) * x a - conj (x a) * g a - conj (g a) * x a + conj (g a) * g a) := by
      funext a; simp only [map_sub]; ring
    rw [hfun]
    have e2 : (1 : ℂ) - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) +
        ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) = 1 - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) := by ring
    rw [e2] at this
    exact this
  have hre := Complex.hasSum_re htot
  have hnn : 0 ≤ (1 - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ)).re := by
    refine HasSum.nonneg (fun a => ?_) hre
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_re]
    positivity
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hnn
  linarith

lemma ip_norm_le (x y : ι → ℂ) (hx : HasSum (fun a => ‖x a‖ ^ 2) 1)
    (hy : HasSum (fun a => ‖y a‖ ^ 2) 1) : ‖ip x y‖ ≤ 1 := by
  unfold ip
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact (summ_mul_norm x y hx.summable hy.summable).congr fun a => by rw [norm_mul, Complex.norm_conj]
  · have := tsum_mul_norm_le x y hx.summable hy.summable
    rw [hx.tsum_eq, hy.tsum_eq] at this
    calc ∑' a, ‖conj (x a) * y a‖ = ∑' a, ‖x a‖ * ‖y a‖ := by
          congr 1; funext a; rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 := by linarith

lemma ent_le (ρ : ι → ι → ℂ) (μ : ℕ → ℝ) (v : ℕ → ι → ℂ) (μ' : ℕ → ℝ) (w : ℕ → ι → ℂ)
    (hμ0 : ∀ k, 0 ≤ μ k) (hon : IsOrthonormalOn μ v)
    (hρ : ∀ a b, HasSum (fun k => (μ k : ℂ) * v k a * conj (v k b)) (ρ a b))
    (hμs : Summable μ) (hμ1 : ∀ k, μ k ≤ 1)
    (hμ0' : ∀ k, 0 ≤ μ' k) (hon' : IsOrthonormalOn μ' w)
    (hρ' : ∀ a b, HasSum (fun k => (μ' k : ℂ) * w k a * conj (w k b)) (ρ a b))
    (hμs' : Summable μ') (hμ1' : ∀ k, μ' k ≤ 1) :
    ∑' l, ENNReal.ofReal (Real.negMulLog (μ' l)) ≤ ∑' k, ENNReal.ofReal (Real.negMulLog (μ k)) := by
  set G : ℕ → ℕ → ℂ := fun k l => ip (v k) (w l) with hG
  have hv := unit_of_on μ v hon
  have hw := unit_of_on μ' w hon'
  have C1 : ∀ k l, μ k ≠ 0 → μ' l ≠ 0 → (μ k : ℂ) * G k l = (μ' l : ℂ) * G k l := by
    intro k l hk hl
    have s1 := sandwich ρ μ v hμ0 hon hρ hμs (v k) (w l) (hv k hk).summable (hw l hl).summable
    have s2 := sandwich ρ μ' w hμ0' hon' hρ' hμs' (v k) (w l) (hv k hk).summable (hw l hl).summable
    rw [collapse_l μ v hon k hk (fun n => ip (v n) (w l))] at s1
    rw [collapse_r μ' w hon' l hl (fun m => ip (v k) (w m))] at s2
    rw [← s1, ← s2]
  have C1' : ∀ k l, μ k ≠ 0 → μ' l ≠ 0 → G k l ≠ 0 → μ k = μ' l := by
    intro k l hk hl hG0
    have := C1 k l hk hl
    have h2 : ((μ k : ℂ) - μ' l) * G k l = 0 := by rw [sub_mul, this, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · exact absurd h hG0
  have I1 : ∀ l, μ' l ≠ 0 → HasSum (fun k => μ k * ‖G k l‖ ^ 2) (μ' l) := by
    intro l hl
    have s1 := sandwich ρ μ v hμ0 hon hρ hμs (w l) (w l) (hw l hl).summable (hw l hl).summable
    have s2 := sandwich ρ μ' w hμ0' hon' hρ' hμs' (w l) (w l) (hw l hl).summable (hw l hl).summable
    rw [collapse_r μ' w hon' l hl (fun m => ip (w l) (w m)), ip_on μ' w hon' l l hl hl, if_pos rfl,
      mul_one] at s2
    have hsum : Summable (fun k => μ k * ‖G k l‖ ^ 2) := by
      refine hμs.of_nonneg_of_le (fun k => mul_nonneg (hμ0 k) (sq_nonneg _)) (fun k => ?_)
      by_cases hk : μ k = 0
      · rw [hk]; simp
      · have := ip_norm_le (v k) (w l) (hv k hk) (hw l hl)
        have h2 : ‖G k l‖ ^ 2 ≤ 1 := by
          have h0 : 0 ≤ ‖G k l‖ := norm_nonneg _
          nlinarith
        nlinarith [hμ0 k]
    have e : ∀ k, (μ k : ℂ) * ip (w l) (v k) * ip (v k) (w l) = ((μ k * ‖G k l‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [ip_conj (v k) (w l), mul_assoc, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    simp_rw [e] at s1
    rw [← Complex.ofReal_tsum, s2] at s1
    have := Complex.ofReal_injective s1
    rw [this]; exact hsum.hasSum
  set W : ℕ → ℕ → ℝ := fun k l => if μ k = 0 then 0 else ‖G k l‖ ^ 2 with hWdef
  have hW0 : ∀ k l, 0 ≤ W k l := fun k l => by simp only [hWdef]; split_ifs <;> positivity
  have C3 : ∀ l, μ' l ≠ 0 → HasSum (fun k => W k l) 1 := by
    intro l hl
    have h1 := I1 l hl
    have e : (fun k => μ k * ‖G k l‖ ^ 2) = fun k => μ' l * W k l := by
      funext k
      simp only [hWdef]
      split_ifs with hk
      · rw [hk]; ring
      · by_cases hg : G k l = 0
        · rw [hg]; simp
        · rw [C1' k l hk hl hg]
    rw [e] at h1
    have := h1.div_const (μ' l)
    simp only [mul_div_cancel_left₀ _ hl, div_self hl] at this
    exact this
  set W' : ℕ → ℕ → ℝ := fun k l => if μ' l = 0 then 0 else ‖G k l‖ ^ 2 with hW'def
  have hW'0 : ∀ k l, 0 ≤ W' k l := fun k l => by simp only [hW'def]; split_ifs <;> positivity
  have bes : ∀ k, μ k ≠ 0 → Summable (fun l => W' k l) ∧ ∑' l, W' k l ≤ 1 := by
    intro k hk
    have hb : ∀ L : Finset ℕ, ∑ l ∈ L, W' k l ≤ 1 := by
      intro L
      have : ∑ l ∈ L, W' k l = ∑ l ∈ L.filter (fun l => μ' l ≠ 0), ‖ip (w l) (v k)‖ ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro l _
        simp only [hW'def, hG]
        split_ifs with h1 <;> simp_all [ip_conj (v k) (w l)]
      rw [this]
      exact bessel2 μ' w hon' (v k) (hv k hk) _ (fun l hl => (Finset.mem_filter.mp hl).2)
    have hs := summable_of_sum_le (fun l => hW'0 k l) hb
    exact ⟨hs, hs.tsum_le_of_sum_le hb⟩
  have hη : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ Real.negMulLog x := fun x h0 h1 => Real.negMulLog_nonneg h0 h1
  calc ∑' l, ENNReal.ofReal (Real.negMulLog (μ' l))
      = ∑' l, ∑' k, ENNReal.ofReal (W k l * Real.negMulLog (μ' l)) := by
        congr 1; funext l
        by_cases hl : μ' l = 0
        · simp [hl]
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hW0 k l) (hη _ (hμ0' l) (hμ1' l)))
            ((C3 l hl).summable.mul_right _), tsum_mul_right, (C3 l hl).tsum_eq, one_mul]
    _ = ∑' k, ∑' l, ENNReal.ofReal (W k l * Real.negMulLog (μ' l)) := ENNReal.tsum_comm
    _ ≤ ∑' k, ENNReal.ofReal (Real.negMulLog (μ k)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        by_cases hk : μ k = 0
        · simp [hWdef, hk]
        · have e : ∀ l, W k l * Real.negMulLog (μ' l) = W' k l * Real.negMulLog (μ k) := by
            intro l
            simp only [hWdef, hW'def, if_neg hk]
            by_cases hl : μ' l = 0
            · simp [hl]
            · rw [if_neg hl]
              by_cases hg : G k l = 0
              · rw [hg]; simp
              · rw [C1' k l hk hl hg]
          simp_rw [e]
          obtain ⟨hs, hle⟩ := bes k hk
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (hW'0 k l) (hη _ (hμ0 k) (hμ1 k)))
            (hs.mul_right _), tsum_mul_right]
          apply ENNReal.ofReal_le_ofReal
          have := hη _ (hμ0 k) (hμ1 k)
          nlinarith

end Unique

section Transport

variable {ιA ιB : Type}

/-- Trace normalization of spectral decompositions of a reduced pure state. -/
lemma spec_trace (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) (μ : ℕ → ℝ) (v : ℕ → ιA → ℂ)
    (hs : IsSpectral (ptraceB (pureMat ψ)) μ v) : HasSum μ 1 := by
  obtain ⟨hμ0, hon, hρ⟩ := hs
  have hv := unit_of_on μ v hon
  have hslice : ∀ a, Summable (fun b => ‖ψ (a, b)‖ ^ 2) := fun a => hψ.summable.prod_factor a
  have hdiag : ∀ a, HasSum (fun k => μ k * ‖v k a‖ ^ 2) (∑' b, ‖ψ (a, b)‖ ^ 2) := by
    intro a
    have := Complex.hasSum_re (hρ a a)
    have e : (fun k => ((μ k : ℂ) * v k a * conj (v k a)).re) = fun k => μ k * ‖v k a‖ ^ 2 := by
      funext k
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [e] at this
    have hsm : Summable (fun b => ψ (a, b) * conj (ψ (a, b))) :=
      Summable.of_norm_bounded (hslice a) (fun b => le_of_eq (by rw [norm_mul, Complex.norm_conj]; ring))
    have e2 : (ptraceB (pureMat ψ) a a).re = ∑' b, ‖ψ (a, b)‖ ^ 2 := by
      unfold ptraceB pureMat
      rw [Complex.re_tsum hsm]
      congr 1; funext b
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [e2] at this; exact this
  have hE : ∑' k, ENNReal.ofReal (μ k) = 1 := by
    calc ∑' k, ENNReal.ofReal (μ k)
        = ∑' k, ∑' a, ENNReal.ofReal (μ k * ‖v k a‖ ^ 2) := by
          congr 1; funext k
          by_cases hk : μ k = 0
          · simp [hk]
          · rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (hμ0 k) (sq_nonneg _))
              ((hv k hk).summable.mul_left _), tsum_mul_left, (hv k hk).tsum_eq, mul_one]
      _ = ∑' a, ∑' k, ENNReal.ofReal (μ k * ‖v k a‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑' a, ∑' b, ENNReal.ofReal (‖ψ (a, b)‖ ^ 2) := by
          congr 1; funext a
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hμ0 k) (sq_nonneg _))
            (hdiag a).summable |>.symm, (hdiag a).tsum_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun b => sq_nonneg _) (hslice a)]
      _ = ∑' p, ENNReal.ofReal (‖ψ p‖ ^ 2) := (ENNReal.tsum_prod (f := fun a b => ENNReal.ofReal (‖ψ (a, b)‖ ^ 2))).symm
      _ = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => sq_nonneg _) hψ.summable, hψ.tsum_eq,
            ENNReal.ofReal_one]
  have hsμ : Summable μ := by
    have := ENNReal.summable_toReal (f := fun k => ENNReal.ofReal (μ k)) (by rw [hE]; exact ENNReal.one_ne_top)
    exact this.congr fun k => ENNReal.toReal_ofReal (hμ0 k)
  have : ∑' k, μ k = 1 := by
    have h := ENNReal.ofReal_tsum_of_nonneg hμ0 hsμ
    rw [hE] at h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (tsum_nonneg hμ0), ENNReal.toReal_one] at h2
    exact h2
  rw [← this]; exact hsμ.hasSum

lemma spec_le_one (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) (μ : ℕ → ℝ) (v : ℕ → ιA → ℂ)
    (hs : IsSpectral (ptraceB (pureMat ψ)) μ v) (k : ℕ) : μ k ≤ 1 := by
  have h := spec_trace ψ hψ μ v hs
  exact le_hasSum h k (fun j _ => hs.1 j)

end Transport


section Relabel

/-- `Unit → ℕ ≃ Fin 1 → ℕ`. -/
def eA : (Unit → ℕ) ≃ (Fin 1 → ℕ) where
  toFun f := fun _ => f ()
  invFun g := fun _ => g 0
  left_inv f := by funext u; rfl
  right_inv g := by funext i; fin_cases i; rfl

def e2 : TwoModeIdx ≃ BiIdx (Fin 1) (Fin 1) := Equiv.prodCongr eA eA

variable (ψ : TwoModeIdx → ℂ)

/-- The relabelled state on `BiIdx (Fin 1) (Fin 1)`. -/
def psi1 : BiIdx (Fin 1) (Fin 1) → ℂ := fun x => ψ (e2.symm x)

lemma unit1 (hψ : IsUnitVec ψ) : IsUnitVec (psi1 ψ) := by
  unfold IsUnitVec psi1
  exact (e2.symm.hasSum_iff (f := fun x => ‖ψ x‖ ^ 2)).mpr hψ

lemma totalN_e2 (y : TwoModeIdx) : totalN (e2 y) = totalN y := by
  simp [totalN, e2, eA]

lemma energy1 : energyVec (psi1 ψ) = energyVec ψ := by
  unfold energyVec psi1
  rw [← e2.tsum_eq]
  congr 1

lemma rho1 (a' a'' : Fin 1 → ℕ) :
    ptraceB (pureMat (psi1 ψ)) a' a'' = ptraceB (pureMat ψ) (eA.symm a') (eA.symm a'') := by
  unfold ptraceB pureMat psi1
  rw [← eA.tsum_eq]
  rfl

lemma spec_to1 (μ : ℕ → ℝ) (v : ℕ → (Unit → ℕ) → ℂ)
    (hs : IsSpectral (ptraceB (pureMat ψ)) μ v) :
    IsSpectral (ptraceB (pureMat (psi1 ψ))) μ (fun k a' => v k (eA.symm a')) := by
  obtain ⟨h0, hon, hρ⟩ := hs
  refine ⟨h0, fun l l' hl hl' => ?_, fun a' a'' => ?_⟩
  · exact (eA.symm.hasSum_iff (f := fun a => conj (v l a) * v l' a)).mpr (hon l l' hl hl')
  · rw [rho1]; exact hρ _ _

lemma spec_from1 (μ : ℕ → ℝ) (w : ℕ → (Fin 1 → ℕ) → ℂ)
    (hs : IsSpectral (ptraceB (pureMat (psi1 ψ))) μ w) :
    IsSpectral (ptraceB (pureMat ψ)) μ (fun k a => w k (eA a)) := by
  obtain ⟨h0, hon, hρ⟩ := hs
  refine ⟨h0, fun l l' hl hl' => ?_, fun a a'' => ?_⟩
  · exact (eA.hasSum_iff (f := fun a' => conj (w l a') * w l' a')).mpr (hon l l' hl hl')
  · have := hρ (eA a) (eA a'')
    rw [rho1, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact this

lemma ent1 (hψ : IsUnitVec ψ) : entEntropy (psi1 ψ) ≤ entEntropy ψ := by
  unfold entEntropy vnEntropy
  by_cases h : ∃ (lam : ℕ → ℝ) (u : ℕ → (Unit → ℕ) → ℂ), IsSpectral (ptraceB (pureMat ψ)) lam u
  · have h' : ∃ (lam : ℕ → ℝ) (u : ℕ → (Fin 1 → ℕ) → ℂ),
        IsSpectral (ptraceB (pureMat (psi1 ψ))) lam u :=
      ⟨h.choose, _, spec_to1 ψ _ _ h.choose_spec.choose_spec⟩
    rw [dif_pos h, dif_pos h']
    have hs := h.choose_spec.choose_spec
    have hs' := h'.choose_spec.choose_spec
    generalize h.choose_spec.choose = v at hs
    generalize h.choose = μ at hs ⊢
    generalize h'.choose_spec.choose = w at hs'
    generalize h'.choose = μ' at hs' ⊢
    have hsT := spec_trace ψ hψ μ v hs
    have hsT' := spec_trace (psi1 ψ) (unit1 ψ hψ) μ' w hs'
    have hs'' := spec_from1 ψ μ' w hs'
    exact ent_le (ptraceB (pureMat ψ)) μ v μ' (fun k a => w k (eA a)) hs.1 hs.2.1 hs.2.2
      hsT.summable (spec_le_one ψ hψ μ v hs) hs''.1 hs''.2.1 hs''.2.2 hsT'.summable
      (spec_le_one (psi1 ψ) (unit1 ψ hψ) μ' w hs')
  · rw [dif_neg h]; exact le_top

lemma upd_eA (f : Unit → ℕ) (v : ℕ) :
    eA.symm (Function.update (eA f) 0 v) = Function.update f () v := by
  funext u; cases u; simp [eA]

lemma epr1 (t : ℝ) : eprExp false t 0 0 (psi1 ψ) = eprExp false t () () ψ := by
  unfold eprExp
  rw [← e2.tsum_eq]
  congr 1

end Relabel

section Final

lemma lam_pos (q t : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1) : 0 < lam q t := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have hl : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1 : 0 < t - q := by linarith
  have h2 : 0 < 1 - t * q := by nlinarith
  unfold lam
  apply div_pos
  · nlinarith
  · positivity

lemma part1 (ψ : TwoModeIdx → ℂ) (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (q t : ℝ)
    (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * dt t q) ≤
      entEntropy ψ + ENNReal.ofReal (lam q t) * eprExp false t () () ψ := by
  have h2 := AdessoEoF.theorem_2 1 le_rfl (psi1 ψ) (unit1 ψ hψ) (by rw [energy1]; exact hE)
    (fun _ => q) (fun _ => t) (fun _ => hq) (fun _ => hqt) (fun _ => ht) (fun _ => false)
  simp only [Fin.sum_univ_one] at h2
  rw [epr1] at h2
  exact h2.trans (add_le_add (ent1 ψ hψ) le_rfl)

lemma dt_min (t q : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t < 1) : dt t t ≤ dt t q := by
  unfold dt
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have h2 : 0 < 1 - t ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [sq_nonneg (t - q), sq_nonneg t, mul_pos h1 h2]

lemma calE_cont (t : ℝ) (ht1 : t < 1) (ht0 : 0 < t) : ContinuousAt calE t := by
  have hd : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hf : ContinuousAt (fun q : ℝ => q ^ 2 / (1 - q ^ 2)) t :=
    (continuousAt_id.pow 2).div (continuousAt_const.sub (continuousAt_id.pow 2)) hd
  unfold calE gFun
  exact (Real.continuous_negMulLog.continuousAt.comp hf).sub
    (Real.continuous_negMulLog.continuousAt.comp (hf.add continuousAt_const))

end Final

end WT1

theorem solution (ψ : TwoModeIdx → ℂ) (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) :
    (∀ q t : ℝ, 0 < q → q < t → t ≤ 1 →
      0 < lam q t ∧
      ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        entEntropy ψ + ENNReal.ofReal (lam q t) * eprExp false t () () ψ) ∧
    (∀ t : ℝ, 0 < t → t < 1 → eprExp false t () () ψ = ENNReal.ofReal (dt t t) →
      ENNReal.ofReal (calE t) ≤ entEntropy ψ) := by
  refine ⟨fun q t hq hqt ht => ⟨WT1.lam_pos q t hq hqt ht, WT1.part1 ψ hψ hE q t hq hqt ht⟩, ?_⟩
  intro t ht0 ht1 hD
  by_cases htop : entEntropy ψ = ⊤
  · rw [htop]; exact le_top
  set E := (entEntropy ψ).toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hEeq : entEntropy ψ = ENNReal.ofReal E := (ENNReal.ofReal_toReal htop).symm
  have hdt0 : 0 ≤ dt t t := by
    unfold dt; apply div_nonneg (sq_nonneg _); nlinarith
  have hbound : ∀ q, 0 < q → q < t → calE q ≤ E := by
    intro q hq hqt
    have hl := WT1.lam_pos q t hq hqt ht1.le
    have h := WT1.part1 ψ hψ hE q t hq hqt ht1.le
    rw [hD, hEeq, ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add hE0 (mul_nonneg hl.le hdt0)] at h
    have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hE0 (mul_nonneg hl.le hdt0))).mp h
    have h3 := WT1.dt_min t q hq hqt ht1
    nlinarith [mul_le_mul_of_nonneg_left h3 hl.le]
  have hlim : Filter.Tendsto calE (nhdsWithin t (Set.Iio t)) (nhds (calE t)) :=
    (WT1.calE_cont t ht1 ht0).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ q in nhdsWithin t (Set.Iio t), calE q ≤ E := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with q hq
    exact hbound q hq.1 hq.2
  have hle : calE t ≤ E := le_of_tendsto hlim hev
  rw [hEeq]
  exact ENNReal.ofReal_le_ofReal hle
