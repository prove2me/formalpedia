-- Prove2me | solution 1 for TCS500.Atlas.TCS0022
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T05:34:12.435885+00:00
-- url     : https://prove2.me/submissions/b6330ebb-d04e-4190-9020-a161b6e91ff0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b9.hex_21.Thm_TCS500_Atlas_TCS7167

set_option autoImplicit false

namespace TCS0022Research
open Atlas500.B
open scoped BigOperators

theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  classical
  by_cases hP : P
  · simp [indicator, hP, h hP]
  · by_cases hQ : Q <;> simp [indicator, hP, hQ]

theorem dollars_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    dollars n f ≤ dollars n g := by
  unfold dollars
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (pow_nonneg (by norm_num) n)

theorem mean_mono {α β : Type} (s : Sampler α β) (enc : α → Word) (x : α)
    {F G : β → ℝ} (h : ∀ y, F y ≤ G y) : mean s enc x F ≤ mean s enc x G := by
  exact dollars_mono fun r => h _

theorem negligible_mono {p q : ℕ → ℝ} (h : ∀ n, p n ≤ q n)
    (hq : negligible q) : negligible p := by
  intro d hd
  obtain ⟨N, hN⟩ := hq d hd
  exact ⟨N, fun n hn => (h n).trans (hN n hn)⟩

/-- Security against any preimage implies security against same-length preimages.
The function, sampler, advice, and randomness distributions are unchanged. -/
theorem oneWay_sameLength {nonuniform : Bool} {f : Word → Word}
    (hf : oneWay false nonuniform f) : oneWay true nonuniform f := by
  refine ⟨hf.1, ?_⟩
  intro I hI ad had hallowed
  apply negligible_mono (q := fun n => dollars n (fun x =>
    let v := f (List.ofFn x)
    mean I id (tuple [unary n, v, ad n]) (fun z =>
      indicator ((false = true → z.length = n) ∧ f z = v))))
  · intro n
    apply dollars_mono
    intro x
    apply mean_mono
    intro z
    apply indicator_mono
    intro hz
    exact ⟨by simp, hz.2⟩
  · exact hf.2 I hI ad had hallowed

/-- A conditional transfer only: this does not prove one-way functions exist. -/
theorem tcs0022_of_tcs7167 (h : tcs7167) : tcs0022 := by
  intro _
  obtain ⟨f, hf⟩ := h
  exact ⟨f, oneWay_sameLength hf⟩

end TCS0022Research


theorem solution : Atlas500.B.tcs0022 := by
  exact TCS0022Research.tcs0022_of_tcs7167 TCS500.Atlas.TCS7167
