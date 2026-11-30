-- Prove2me | solution 1 for CasiniHuerta.Current.infrared_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:18.830728+00:00
-- url     : https://prove2.me/submissions/7bd96a1c-0ff8-4439-afb3-ad260accb23b

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

section  -- helper module CHGoalHelpers
namespace CHGoalHelpers
open CasiniHuerta.Current

theorem minkowski_diff {D : ℕ} :
    Differentiable ℝ (fun s : Fin D → ℝ => minkowski s s) := by
  unfold minkowski; fun_prop

theorem biCurrent_diff {D : ℕ} (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (s : Fin D → ℝ) (hs : IsSpacelike s) (μ ν : Fin D) :
    DifferentiableAt ℝ (fun s' => biCurrent D F G s' μ ν) s := by
  have hq := (minkowski_diff (D := D)) s
  have hqs : (0:ℝ) < minkowski s s := hs
  have hsq : DifferentiableAt ℝ (fun s' : Fin D → ℝ => lorentzLength s') s := by
    unfold lorentzLength; exact hq.sqrt hqs.ne'
  have hl : 0 < lorentzLength s := Real.sqrt_pos.mpr hqs
  have hGc : DifferentiableAt ℝ (fun s' : Fin D → ℝ => G (lorentzLength s')) s :=
    (hG _ hl).comp s hsq
  have hFc : DifferentiableAt ℝ (fun s' : Fin D → ℝ => F (lorentzLength s')) s :=
    (hF _ hl).comp s hsq
  have h1 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => minkowski s' s' ^ D) s := by fun_prop
  have h2 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => minkowski s' s' ^ (D-1)) s := by fun_prop
  have h3 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => s' μ * s' ν) s := by fun_prop
  have h4 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => s' μ * s' ν / minkowski s' s' ^ D) s := by
    fun_prop (disch := exact pow_ne_zero _ hqs.ne')
  have h5 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => metric μ ν / minkowski s' s' ^ (D-1)) s := by
    fun_prop (disch := exact pow_ne_zero _ hqs.ne')
  exact (h4.mul hGc).sub (h5.mul hFc)

end CHGoalHelpers

namespace CHGoalHelpers
open CasiniHuerta.Current Filter

theorem fderiv_line {D : ℕ} (f : (Fin D → ℝ) → ℝ) (s v : Fin D → ℝ) (hf : DifferentiableAt ℝ f s)
    (c : ℝ) (h : HasDerivAt (fun t : ℝ => f (s + t • v)) c 0) : fderiv ℝ f s v = c := by
  have hl : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add s
  have h2 : HasDerivAt (fun t : ℝ => f (s + t • v)) (fderiv ℝ f s v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  exact h2.unique h

theorem metricSign_one {D : ℕ} (i1 : Fin D) (h : i1.val = 1) : metricSign i1 = 1 := by
  simp [metricSign, h]

theorem mink_single {D : ℕ} (i1 : Fin D) (h : i1.val = 1) (x : ℝ) :
    minkowski (Pi.single i1 x) (Pi.single i1 x) = x ^ 2 := by
  unfold minkowski
  rw [Fintype.sum_eq_single i1]
  · simp [metricSign_one i1 h]; ring
  · intro μ hμ; simp [Pi.single_apply, hμ]

theorem len_single {D : ℕ} (i1 : Fin D) (h : i1.val = 1) (x : ℝ) (hx : 0 < x) :
    lorentzLength (Pi.single i1 x) = x := by
  unfold lorentzLength; rw [mink_single i1 h, Real.sqrt_sq hx.le]

theorem pos_imp {D : ℕ} [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ) (l : ℝ) (hl : 0 < l)
    (hpos : IsLightConePositiveAt D F G (Pi.single (⟨1, by omega⟩ : Fin D) l)) :
    G l ≤ 2 * F l := by
  set i1 : Fin D := ⟨1, by omega⟩ with hi1
  have h1 : i1.val = 1 := rfl
  have h0ne : (0 : Fin D) ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  have hs0 : metricSign (0 : Fin D) = -1 := by simp [metricSign]
  have hs1 : metricSign i1 = 1 := metricSign_one i1 h1
  set η₁ : Fin D → ℝ := Pi.single 0 1 + Pi.single i1 1
  set η₂ : Fin D → ℝ := Pi.single 0 1 - Pi.single i1 1
  have hm1 : η₁ ∈ futureLightCone D := by
    refine ⟨by simp [η₁, Pi.single_apply, h0ne], ?_⟩
    unfold minkowski
    rw [Fintype.sum_eq_add 0 i1 h0ne]
    · simp [η₁, hs0, hs1, h0ne, h0ne.symm]
    · rintro x ⟨hx0, hx1⟩; simp [η₁, Pi.single_apply, hx0, hx1]
  have hm2 : η₂ ∈ futureLightCone D := by
    refine ⟨by simp [η₂, Pi.single_apply, h0ne], ?_⟩
    unfold minkowski
    rw [Fintype.sum_eq_add 0 i1 h0ne]
    · simp [η₂, hs0, hs1, h0ne, h0ne.symm]
    · rintro x ⟨hx0, hx1⟩; simp [η₂, Pi.single_apply, hx0, hx1]
  have H := hpos η₁ hm1 η₂ hm2
  have hz : ∀ x : Fin D, x ≠ 0 ∧ x ≠ i1 → lower η₁ x = 0 := by
    rintro x ⟨hx0, hx1⟩; simp [lower, η₁, Pi.single_apply, hx0, hx1]
  have hz2 : ∀ x : Fin D, x ≠ 0 ∧ x ≠ i1 → lower η₂ x = 0 := by
    rintro x ⟨hx0, hx1⟩; simp [lower, η₂, Pi.single_apply, hx0, hx1]
  rw [Fintype.sum_eq_add 0 i1 h0ne] at H
  swap
  · intro x hx; simp [hz x hx]
  rw [Fintype.sum_eq_add 0 i1 h0ne, Fintype.sum_eq_add 0 i1 h0ne] at H
  rotate_left
  · intro x hx; simp [hz2 x hx]
  · intro x hx; simp [hz2 x hx]
  have hm : minkowski (Pi.single i1 l) (Pi.single i1 l) = l ^ 2 := mink_single i1 h1 l
  have hL : lorentzLength (Pi.single i1 l) = l := len_single i1 h1 l hl
  simp only [biCurrent, hm, hL] at H
  have a1 : lower η₁ 0 = -1 := by simp [lower, η₁, hs0, h0ne]
  have a2 : lower η₁ i1 = 1 := by simp [lower, η₁, hs1, h0ne.symm]
  have a3 : lower η₂ 0 = -1 := by simp [lower, η₂, hs0, h0ne]
  have a4 : lower η₂ i1 = -1 := by simp [lower, η₂, hs1, h0ne.symm]
  have b1 : metric (0 : Fin D) 0 = -1 := by simp [metric, hs0]
  have b2 : metric (0 : Fin D) i1 = 0 := by simp [metric, h0ne]
  have b3 : metric i1 (0 : Fin D) = 0 := by simp [metric, h0ne.symm]
  have b4 : metric i1 i1 = 1 := by simp [metric, hs1]
  have c1 : (Pi.single i1 l : Fin D → ℝ) 0 = 0 := by simp [h0ne]
  have c2 : (Pi.single i1 l : Fin D → ℝ) i1 = l := by simp
  rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2] at H
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl] at H
  have hP : (0:ℝ) < (l^2)^(n+1) := by positivity
  have : l * l / (l ^ 2) ^ (n + 2) = 1 / (l^2)^(n+1) := by
    field_simp; ring
  rw [this] at H
  have H2 : 0 ≤ (2 * F l - G l) / (l^2)^(n+1) := by
    convert H using 1; field_simp; ring
  have := (div_nonneg_iff.mp H2)
  rcases this with ⟨h, _⟩ | ⟨_, h⟩
  · linarith
  · linarith


end CHGoalHelpers

namespace CHGoalHelpers
open CasiniHuerta.Current Filter Topology

theorem single_add_self {D : ℕ} (i1 : Fin D) (l t : ℝ) :
    (Pi.single i1 l : Fin D → ℝ) + t • Pi.single i1 1 = Pi.single i1 (l + t) := by
  funext x; by_cases h : x = i1 <;> simp [Pi.single_apply, h]

theorem mink_two {D : ℕ} (i1 μ : Fin D) (h : i1.val = 1) (hμ : μ ≠ i1) (l t : ℝ) :
    minkowski ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1)
      ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1) = l ^ 2 + metricSign μ * t ^ 2 := by
  unfold minkowski
  rw [Fintype.sum_eq_add i1 μ hμ.symm]
  · simp [metricSign_one i1 h, hμ, hμ.symm]; ring
  · rintro x ⟨h1, h2⟩; simp [Pi.single_apply, h1, h2]

/-- The diagonal term. -/
theorem deriv_diag {D : ℕ} (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (i1 : Fin D) (h1 : i1.val = 1) (l : ℝ) (hl : 0 < l) :
    HasDerivAt (fun t : ℝ => biCurrent D F G ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single i1 1) i1 i1)
      ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l) 0 := by
  have hC : DifferentiableAt ℝ (cFunction F G) l := (hG l hl).sub (hF l hl)
  have hP : HasDerivAt (fun x : ℝ => (x ^ 2) ^ (D - 1))
      (((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) l := by
    have := (hasDerivAt_pow (D - 1) (l ^ 2)).comp l ((hasDerivAt_pow 2 l))
    simpa [Function.comp_def] using this
  have hP0 : (l ^ 2) ^ (D - 1) ≠ 0 := by positivity
  have hφ : HasDerivAt (fun x : ℝ => ((x ^ 2) ^ (D - 1))⁻¹ * cFunction F G x)
      ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l) l :=
    (hP.inv hP0).mul hC.hasDerivAt
  have hφ' : HasDerivAt (fun t : ℝ => (((l + t) ^ 2) ^ (D - 1))⁻¹ * cFunction F G (l + t))
      ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l) 0 := by
    have := HasDerivAt.comp_const_add l 0 (by simpa using hφ)
    simpa using this
  apply hφ'.congr_of_eventuallyEq
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), 0 < l + t := by
    have : Set.Ioi (-l) ∈ 𝓝 (0:ℝ) := Ioi_mem_nhds (by linarith)
    filter_upwards [this] with t ht; simp at ht; linarith
  filter_upwards [hev] with t ht
  rw [single_add_self]
  simp only [biCurrent, mink_single i1 h1, len_single i1 h1 _ ht, cFunction]
  have hs1 : metric i1 i1 = 1 := by simp [metric, metricSign_one i1 h1]
  simp only [Pi.single_eq_same, hs1]
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl]
  have : (0:ℝ) < l + t := ht
  field_simp
  ring

theorem deriv_off {D : ℕ} (F G : ℝ → ℝ)
    (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (i1 μ : Fin D) (h1 : i1.val = 1) (hμ : μ ≠ i1) (l : ℝ) (hl : 0 < l) :
    HasDerivAt (fun t : ℝ => biCurrent D F G ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1) μ i1)
      (l / (l ^ 2) ^ D * G l) 0 := by
  set σ := metricSign μ
  set k : ℝ → ℝ := fun t => l / (l ^ 2 + σ * t ^ 2) ^ D * G (Real.sqrt (l ^ 2 + σ * t ^ 2)) with hk
  have heq : (fun t : ℝ => biCurrent D F G ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1) μ i1)
      = fun t => t * k t := by
    funext t
    simp only [biCurrent, lorentzLength, mink_two i1 μ h1 hμ l t, hk]
    have hm : metric μ i1 = 0 := by simp [metric, hμ]
    simp [hm, hμ, hμ.symm]
    ring
  have hq : DifferentiableAt ℝ (fun t : ℝ => l ^ 2 + σ * t ^ 2) 0 := by fun_prop
  have hq0 : (0:ℝ) < l ^ 2 + σ * 0 ^ 2 := by simp; positivity
  have hsq : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (l ^ 2 + σ * t ^ 2)) 0 := hq.sqrt hq0.ne'
  have hsq0 : Real.sqrt (l ^ 2 + σ * 0 ^ 2) = l := by simp [Real.sqrt_sq hl.le]
  have hGc : DifferentiableAt ℝ (fun t : ℝ => G (Real.sqrt (l ^ 2 + σ * t ^ 2))) 0 := by
    apply DifferentiableAt.comp (g := G) 0 _ hsq
    rw [hsq0]; exact hG l hl
  have hk1 : DifferentiableAt ℝ (fun t : ℝ => l / (l ^ 2 + σ * t ^ 2) ^ D) 0 := by
    fun_prop (disch := exact pow_ne_zero _ hq0.ne')
  have hkd : DifferentiableAt ℝ k 0 := hk1.mul hGc
  rw [heq]
  have : HasDerivAt (fun t : ℝ => t * k t) (1 * k 0 + 0 * deriv k 0) 0 :=
    (hasDerivAt_id' (0:ℝ)).mul hkd.hasDerivAt
  convert this using 1
  simp [hk, Real.sqrt_sq hl.le]

theorem cons_imp {D : ℕ} (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hcons : IsConserved D F G) : ConservationODE D F G := by
  intro l hl
  set i1 : Fin D := ⟨1, by omega⟩
  have h1 : i1.val = 1 := rfl
  set s : Fin D → ℝ := Pi.single i1 l
  have hs : IsSpacelike s := by
    show 0 < minkowski s s
    rw [mink_single i1 h1]; positivity
  have H := hcons s hs i1
  have hterm : ∀ μ : Fin D, partialDeriv (fun s' => biCurrent D F G s' μ i1) μ s =
      if μ = i1 then
        ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l)
      else l / (l ^ 2) ^ D * G l := by
    intro μ
    unfold partialDeriv
    split_ifs with hμ
    · subst hμ
      exact fderiv_line _ _ _ (biCurrent_diff F G hF hG s hs _ _) _ (deriv_diag hD F G hF hG _ h1 l hl)
    · exact fderiv_line _ _ _ (biCurrent_diff F G hF hG s hs _ _) _ (deriv_off F G hG i1 μ h1 hμ l hl)
  simp only [hterm] at H
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)] at H
  rw [Finset.sum_congr rfl (g := fun _ => l / (l ^ 2) ^ D * G l)] at H
  swap
  · intro x hx; simp [Finset.ne_of_mem_erase hx]
  simp only [if_pos rfl, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl] at H
  simp only [cFunction] at H ⊢
  push_cast at H ⊢
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  field_simp at H
  set C' := deriv (cFunction F G) l
  set X := (l ^ 2) ^ n with hX
  have hX0 : 0 < X := by positivity
  have e1 : (l ^ 2) ^ (n + 1) = X * l ^ 2 := by rw [pow_succ]
  have e2 : (l ^ 2) ^ (n + 2) = X * l ^ 4 := by rw [pow_succ, pow_succ, hX]; ring
  rw [e1, e2] at H
  have e : (X ^ 2 * l ^ 5) * (l * C' + ((n:ℝ) + 1) * (2 * F l - G l)) = 0 := by
    linear_combination H
  have hne : X ^ 2 * l ^ 5 ≠ 0 := by positivity
  have br := (mul_eq_zero.mp e).resolve_left hne
  rw [eq_div_iff hl.ne']
  linear_combination br

end CHGoalHelpers
end

section  -- helper module CHGoalHelpers2
namespace CHGoalHelpers
open CasiniHuerta.Current

theorem pos_imp2 {D : ℕ} [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ) (l : ℝ) (hl : 0 < l)
    (hpos : IsLightConePositiveAt D F G (Pi.single (⟨1, by omega⟩ : Fin D) l)) :
    0 ≤ G l := by
  set i1 : Fin D := ⟨1, by omega⟩ with hi1
  have h1 : i1.val = 1 := rfl
  have h0ne : (0 : Fin D) ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  have hs0 : metricSign (0 : Fin D) = -1 := by simp [metricSign]
  have hs1 : metricSign i1 = 1 := metricSign_one i1 h1
  set η₁ : Fin D → ℝ := Pi.single 0 1 + Pi.single i1 1
  set η₂ : Fin D → ℝ := Pi.single 0 1 + Pi.single i1 1
  have hm1 : η₁ ∈ futureLightCone D := by
    refine ⟨by simp [η₁, Pi.single_apply, h0ne], ?_⟩
    unfold minkowski
    rw [Fintype.sum_eq_add 0 i1 h0ne]
    · simp [η₁, hs0, hs1, h0ne, h0ne.symm]
    · rintro x ⟨hx0, hx1⟩; simp [η₁, Pi.single_apply, hx0, hx1]
  have hm2 : η₂ ∈ futureLightCone D := by
    refine ⟨by simp [η₂, Pi.single_apply, h0ne], ?_⟩
    unfold minkowski
    rw [Fintype.sum_eq_add 0 i1 h0ne]
    · simp [η₂, hs0, hs1, h0ne, h0ne.symm]
    · rintro x ⟨hx0, hx1⟩; simp [η₂, Pi.single_apply, hx0, hx1]
  have H := hpos η₁ hm1 η₂ hm2
  have hz : ∀ x : Fin D, x ≠ 0 ∧ x ≠ i1 → lower η₁ x = 0 := by
    rintro x ⟨hx0, hx1⟩; simp [lower, η₁, Pi.single_apply, hx0, hx1]
  have hz2 : ∀ x : Fin D, x ≠ 0 ∧ x ≠ i1 → lower η₂ x = 0 := by
    rintro x ⟨hx0, hx1⟩; simp [lower, η₂, Pi.single_apply, hx0, hx1]
  rw [Fintype.sum_eq_add 0 i1 h0ne] at H
  swap
  · intro x hx; simp [hz x hx]
  rw [Fintype.sum_eq_add 0 i1 h0ne, Fintype.sum_eq_add 0 i1 h0ne] at H
  rotate_left
  · intro x hx; simp [hz2 x hx]
  · intro x hx; simp [hz2 x hx]
  have hm : minkowski (Pi.single i1 l) (Pi.single i1 l) = l ^ 2 := mink_single i1 h1 l
  have hL : lorentzLength (Pi.single i1 l) = l := len_single i1 h1 l hl
  simp only [biCurrent, hm, hL] at H
  have a1 : lower η₁ 0 = -1 := by simp [lower, η₁, hs0, h0ne]
  have a2 : lower η₁ i1 = 1 := by simp [lower, η₁, hs1, h0ne.symm]
  have a3 : lower η₂ 0 = -1 := by simp [lower, η₂, hs0, h0ne]
  have a4 : lower η₂ i1 = 1 := by simp [lower, η₂, hs1, h0ne.symm]
  have b1 : metric (0 : Fin D) 0 = -1 := by simp [metric, hs0]
  have b2 : metric (0 : Fin D) i1 = 0 := by simp [metric, h0ne]
  have b3 : metric i1 (0 : Fin D) = 0 := by simp [metric, h0ne.symm]
  have b4 : metric i1 i1 = 1 := by simp [metric, hs1]
  have c1 : (Pi.single i1 l : Fin D → ℝ) 0 = 0 := by simp [h0ne]
  have c2 : (Pi.single i1 l : Fin D → ℝ) i1 = l := by simp
  rw [a1, a2, b1, b2, b3, b4, c1, c2] at H
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl] at H
  have hP : (0:ℝ) < (l^2)^(n+1) := by positivity
  have : l * l / (l ^ 2) ^ (n + 2) = 1 / (l^2)^(n+1) := by
    field_simp; ring
  rw [this] at H
  have H2 : 0 ≤ G l / (l^2)^(n+1) := by
    convert H using 1; field_simp; ring
  have := (div_nonneg_iff.mp H2)
  rcases this with ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · linarith

end CHGoalHelpers
end

open Filter Topology
open CasiniHuerta.Current

theorem solution (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    (∀ F G : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) →
      (∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l) →
      IsConserved D F G → IsLightConePositive D F G →
      (∃ a : ℝ, Tendsto F atTop (𝓝 a)) → (∃ b : ℝ, Tendsto G atTop (𝓝 b)) →
      (∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l) ∧
        Tendsto (fun l => F l - cFunction F G l) atTop (𝓝 0)) ∧
    (∀ f g : ℝ, ConservationODE D (fun _ => f) (fun _ => g) → g ≤ 2 * f → 0 ≤ g →
      g - f = f ∧ 0 ≤ f) := by
  have hD1 : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  refine ⟨?_, ?_⟩
  · intro F G hF hG hcons hpos ⟨a, ha⟩ ⟨b, hb⟩
    have hode := CHGoalHelpers.cons_imp hD F G hF hG hcons
    have hsp : ∀ l : ℝ, 0 < l → IsSpacelike (Pi.single (⟨1, by omega⟩ : Fin D) l) := by
      intro l hl
      show 0 < minkowski _ _
      rw [CHGoalHelpers.mink_single _ rfl]; positivity
    have hGF : ∀ l : ℝ, 0 < l → G l ≤ 2 * F l := fun l hl =>
      CHGoalHelpers.pos_imp hD F G l hl (hpos _ (hsp l hl))
    have hG0 : ∀ l : ℝ, 0 < l → 0 ≤ G l := fun l hl =>
      CHGoalHelpers.pos_imp2 hD F G l hl (hpos _ (hsp l hl))
    have hd : ∀ l : ℝ, 0 < l → deriv (cFunction F G) l ≤ 0 := by
      intro l hl
      rw [hode l hl]
      apply div_nonpos_of_nonpos_of_nonneg _ hl.le
      nlinarith [hGF l hl]
    have hdiff : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ (cFunction F G) l :=
      fun l hl => (hG l hl).sub (hF l hl)
    have hanti : AntitoneOn (cFunction F G) (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]; exact fun x hx => (hdiff x hx).differentiableWithinAt
      · rw [interior_Ioi]; exact hd
    have hC : Tendsto (cFunction F G) atTop (𝓝 (b - a)) := hb.sub ha
    have hpos_ev : ∀ᶠ l in atTop, (0:ℝ) < l := eventually_gt_atTop 0
    have hba : b ≤ 2 * a := by
      apply le_of_tendsto_of_tendsto hb (ha.const_mul 2)
      filter_upwards [hpos_ev] with l hl using hGF l hl
    have hb0 : 0 ≤ b := ge_of_tendsto hb (by filter_upwards [hpos_ev] with l hl using hG0 l hl)
    have hkey : 2 * a - b = 0 := by
      by_contra hne
      have hδ : 0 < 2 * a - b := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      set δ := 2 * a - b
      have h2 : Tendsto (fun l => 2 * F l - G l) atTop (𝓝 δ) := (ha.const_mul 2).sub hb
      have hev : ∀ᶠ l in atTop, δ / 2 < 2 * F l - G l :=
        h2.eventually (lt_mem_nhds (by linarith))
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
      set L := max L₀ 1
      have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
      -- φ = C + δ/2 log is antitone on Ici L
      set φ : ℝ → ℝ := fun l => cFunction F G l + δ / 2 * Real.log l
      have hφd : ∀ x ∈ Set.Ioi L, HasDerivAt φ (deriv (cFunction F G) x + δ / 2 * x⁻¹) x := by
        intro x hx
        have hx0 : 0 < x := lt_trans hL hx
        exact (hdiff x hx0).hasDerivAt.add ((Real.hasDerivAt_log hx0.ne').const_mul _)
      have hφanti : AntitoneOn φ (Set.Ici L) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici L)
        · intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le hL hx
          exact ((hdiff x hx0).continuousAt.add
            (continuousAt_const.mul (Real.continuousAt_log hx0.ne'))).continuousWithinAt
        · rw [interior_Ici]; exact fun x hx => (hφd x hx).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro x hx
          have hx0 : 0 < x := lt_trans hL hx
          rw [(hφd x hx).deriv, hode x hx0]
          have hxL : L₀ ≤ x := le_trans (le_max_left _ _) hx.le
          have := hL₀ x hxL
          have e : -((D:ℝ) - 1) * (2 * F x - G x) / x + δ / 2 * x⁻¹
              = (-((D:ℝ) - 1) * (2 * F x - G x) + δ / 2) / x := by field_simp
          rw [e]
          apply div_nonpos_of_nonpos_of_nonneg _ hx0.le
          have hD2 : (0:ℝ) ≤ (D:ℝ) - 2 := by
            have : (2:ℝ) ≤ D := by exact_mod_cast hD
            linarith
          nlinarith [mul_nonneg hD2 (le_of_lt (lt_trans (half_pos hδ) this))]
      have hbound : ∀ l, L ≤ l → cFunction F G l ≤ φ L - δ / 2 * Real.log l := by
        intro l hl
        have := hφanti (Set.mem_Ici.mpr le_rfl) hl hl
        simp only [φ] at this ⊢
        linarith
      have hbot : Tendsto (fun l => φ L - δ / 2 * Real.log l) atTop atBot := by
        apply tendsto_atBot_add_const_left
        have := (Real.tendsto_log_atTop.const_mul_atTop (by linarith : 0 < δ / 2))
        exact tendsto_neg_atTop_atBot.comp this |>.congr (fun x => by simp [neg_mul])
      have hCbot : Tendsto (cFunction F G) atTop atBot :=
        tendsto_atBot_mono' atTop (eventually_atTop.mpr ⟨L, hbound⟩) hbot
      exact not_tendsto_nhds_of_tendsto_atBot hCbot _ hC
    refine ⟨?_, ?_⟩
    · intro l hl
      have : b - a ≤ cFunction F G l := by
        apply le_of_tendsto hC
        filter_upwards [eventually_ge_atTop l] with m hm
        exact hanti hl (lt_of_lt_of_le hl hm) hm
      linarith
    · have := ha.sub hC
      convert this using 2
      linarith
  · intro f g hode hg2 hg0
    have h := hode 1 one_pos
    have hc : cFunction (fun _ => f) (fun _ => g) = fun _ => g - f := rfl
    rw [hc, deriv_const] at h
    have h' : ((D:ℝ) - 1) * (2 * f - g) = 0 := by linarith
    have hD' : (D:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ D := by exact_mod_cast hD
      linarith
    have := (mul_eq_zero.mp h').resolve_left hD'
    constructor <;> linarith
