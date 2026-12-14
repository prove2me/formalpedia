-- Prove2me | solution 1 for TCS500.Atlas.TCS7167
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:18:22.916318+00:00
-- url     : https://prove2.me/submissions/bdf33ab7-7b5d-41d9-a73b-379fe84f6017
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_19.hex_2a.Thm_TCS7167PRG_exists_doubling_prg
import Mathlib.Analysis.SpecificLimits.Normed

namespace TCS7167PRG
open Atlas500.B
open scoped BigOperators
noncomputable section

private theorem dollars_const (n : ℕ) (c : ℝ) : dollars n (fun _ => c) = c := by
  simp [dollars, Cube, nsmul_eq_mul]

private theorem dollars_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    dollars n f ≤ dollars n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Even an unbounded randomized inverter accepts a uniform challenge with
probability at most 2⁻ⁿ when acceptance requires re-evaluation to match. -/
theorem uniform_check_bound (G : Word → Word) (hg : FP G)
    (hlen : ∀ z, (G z).length = 2 * z.length) (S : Sampler Word Word) (n : ℕ) :
    dollars (2*n) (fun y => test S (.compute G hg .reply) .challenge n (List.ofFn y))
      ≤ 1 / (2:ℝ)^n := by
  classical
  let seeds := (Finset.univ : Finset (Cube n)).image (fun x => G (List.ofFn x))
  let hits := Finset.univ.filter (fun y : Cube (2*n) => List.ofFn y ∈ seeds)
  have card_hits : hits.card ≤ 2^n := calc
    hits.card ≤ seeds.card := Finset.card_le_card_of_injOn List.ofFn
      (fun _ hy => (Finset.mem_filter.mp hy).2) List.ofFn_injective.injOn
    _ ≤ (Finset.univ : Finset (Cube n)).card := Finset.card_image_le
    _ = 2^n := by simp [Cube]
  have supported (y : Cube (2*n)) (z : Word) (hz : G z = List.ofFn y) :
      List.ofFn y ∈ seeds := by
    have hl : z.length = n := by
      have := hlen z
      rw [hz, List.length_ofFn] at this
      omega
    obtain ⟨x, hx⟩ : ∃ x : Cube n, List.ofFn x = z := by
      subst n
      exact ⟨z.get, List.ofFn_get z⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by rw [hx, hz]⟩
  calc
    _ ≤ dollars (2*n) (fun y => indicator (List.ofFn y ∈ seeds)) := by
      apply dollars_mono
      intro y
      unfold test mean
      rw [← dollars_const (randLen S id (tuple [unary n, List.ofFn y, []]))
        (indicator (List.ofFn y ∈ seeds))]
      apply dollars_mono
      intro r
      simp only [Readout.run]
      unfold indicator
      split_ifs with h₁ h₂ h₃
      all_goals norm_num
      exact h₂ (supported y _ h₁)
    _ = (hits.card : ℝ) / (2:ℝ)^(2*n) := by
      unfold dollars indicator hits
      congr 1
      convert Finset.sum_boole (R := ℝ) (fun y : Cube (2*n) => List.ofFn y ∈ seeds)
        Finset.univ using 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : List.ofFn i ∈ seeds <;> simp [hi]
    _ ≤ (2:ℝ)^n / (2:ℝ)^(2*n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_hits) (by positivity)
    _ = _ := by rw [two_mul, pow_add]; field_simp

private theorem exponential_negligible : negligible (fun n => 1 / (2:ℝ)^n) := by
  intro d _
  obtain ⟨N, hN⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)
    ).eventually_lt_const (by norm_num : (0:ℝ)<1)).exists_forall_of_atTop
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp (hN n (by omega))
  apply one_div_le_one_div_of_le (pow_pos hn' d)
  linarith

theorem owf_of_doubling_prg (h : ExistsDoublingPRG) : Atlas500.B.tcs7167 := by
  obtain ⟨G, hg, hl, hprg⟩ := h
  refine ⟨G, hg, ?_⟩
  intro I hI ad _ had
  have ha : ad = fun _ => [] := funext (had rfl)
  subst ad
  let check := test I (.compute G hg .reply) .challenge
  let p := fun n => dollars n (fun x => check n (G (List.ofFn x)))
  let q := fun n => dollars (2*n) (fun y => check n (List.ofFn y))
  suffices hsmall : negligible p by
    simpa only [p, check, test, Readout.run, Bool.false_eq_true, false_implies,
      true_and] using hsmall
  intro d hd
  obtain ⟨A, hA⟩ := hprg I hI (.compute G hg .reply) .challenge (d+1) (by omega)
  obtain ⟨B, hB⟩ := exponential_negligible (d+1) (by omega)
  refine ⟨max 2 (max A B), fun n hn => ?_⟩
  have h₁ : |p n - q n| ≤ 1 / (n:ℝ)^(d+1) := hA n (by omega)
  have h₂ : q n ≤ 1 / (n:ℝ)^(d+1) := (uniform_check_bound G hg hl I n).trans (hB n (by omega))
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  calc
    p n ≤ 1 / (n:ℝ)^(d+1) + 1 / (n:ℝ)^(d+1) := by linarith [le_abs_self (p n - q n)]
    _ ≤ _ := by
      rw [pow_succ]
      have hn₀ : (0:ℝ) < n := by linarith
      field_simp
      linarith

end
end TCS7167PRG

theorem solution : Atlas500.B.tcs7167 :=
  TCS7167PRG.owf_of_doubling_prg TCS7167PRG.exists_doubling_prg
