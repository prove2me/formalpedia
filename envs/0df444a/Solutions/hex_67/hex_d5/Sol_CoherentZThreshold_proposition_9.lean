-- Prove2me | solution 1 for CoherentZThreshold.proposition_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:14:46.511528+00:00
-- url     : https://prove2.me/submissions/60fecf67-7da3-47ff-aec5-a5f5fcca1bf2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_98.hex_c8.Thm_CoherentZThreshold_lemma_5
import Theorems.hex_ec.hex_46.Thm_CoherentZThreshold_eq_144
import Theorems.hex_47.hex_0b.Thm_CoherentZThreshold_eq_101_102
import Theorems.hex_c5.hex_bf.Thm_CoherentZThreshold_eq_133_134
import Theorems.hex_69.hex_00.Thm_CoherentZThreshold_eq_143

open Matrix Filter Topology

open CoherentZThreshold

namespace P9

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem sgn_mul (a b : ZMod 2) : sgn a * sgn b = sgn (a + b) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, h10, h11]

theorem star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  unfold sgn; split_ifs <;> simp

theorem sum_sgn {m : ℕ} (t : F2Vec m) :
    ∑ y : F2Vec m, sgn (t ⬝ᵥ y) = if t = 0 then (2 : ℂ) ^ m else 0 := by
  split_ifs with ht
  · subst ht
    simp [sgn, F2Vec]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact ht (funext hcon)
    have hti : t i = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hi
    set S := ∑ y : F2Vec m, sgn (t ⬝ᵥ y)
    have hS : S = -S := by
      have e : ∑ y : F2Vec m, sgn (t ⬝ᵥ (y + Pi.single i 1)) = S :=
        Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2) : F2Vec m)) _ _ (fun y => rfl)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc S = ∑ y : F2Vec m, sgn (t ⬝ᵥ (y + Pi.single i 1)) := e.symm
        _ = ∑ y : F2Vec m, -sgn (t ⬝ᵥ y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [dotProduct_add, dotProduct_single, hti, mul_one]
          rcases zmod2_cases (t ⬝ᵥ y) with h | h <;> rw [h] <;> simp [sgn, h10, h11]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this


variable {N : ℕ}

theorem fourier_add (f g : F2Vec N → ℂ) : CoherentZThreshold.fourier (f + g) = CoherentZThreshold.fourier f + CoherentZThreshold.fourier g := by
  funext ξ; unfold CoherentZThreshold.fourier; simp [mul_add, Finset.sum_add_distrib]

theorem fourier_smul (c : ℂ) (f : F2Vec N → ℂ) : CoherentZThreshold.fourier (c • f) = c • CoherentZThreshold.fourier f := by
  funext ξ; unfold CoherentZThreshold.fourier; simp [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_); ring

theorem fourier_sub (f g : F2Vec N → ℂ) : CoherentZThreshold.fourier (f - g) = CoherentZThreshold.fourier f - CoherentZThreshold.fourier g := by
  funext ξ; unfold CoherentZThreshold.fourier; simp [mul_sub, Finset.sum_sub_distrib]

theorem fnorm_add_le (f g : F2Vec N → ℂ) : fourierOneNorm (f + g) ≤ fourierOneNorm f + fourierOneNorm g := by
  unfold fourierOneNorm
  rw [fourier_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun ξ _ => _root_.norm_add_le _ _)

theorem fnorm_sub_le (f g : F2Vec N → ℂ) : fourierOneNorm (f - g) ≤ fourierOneNorm f + fourierOneNorm g := by
  unfold fourierOneNorm
  rw [fourier_sub, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun ξ _ => norm_sub_le _ _)

theorem fnorm_smul (c : ℂ) (f : F2Vec N → ℂ) : fourierOneNorm (c • f) = ‖c‖ * fourierOneNorm f := by
  unfold fourierOneNorm
  rw [fourier_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]

theorem fnorm_sum_le {ι : Type} (s : Finset ι) (f : ι → F2Vec N → ℂ) :
    fourierOneNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, fourierOneNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold fourierOneNorm CoherentZThreshold.fourier
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (fnorm_add_le _ _).trans (by linarith)

theorem char_mul (ξ η y : F2Vec N) : character ξ y * character η y = character (ξ + η) y := by
  unfold character; rw [sgn_mul, add_dotProduct]

theorem inversion (f : F2Vec N → ℂ) (y : F2Vec N) : f y = ∑ ξ, character ξ y * CoherentZThreshold.fourier f ξ := by
  unfold CoherentZThreshold.fourier
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ y' : F2Vec N, ∑ ξ : F2Vec N, character ξ y * (((2 : ℂ) ^ N)⁻¹ * (character ξ y' * f y')) =
      ((2 : ℂ) ^ N)⁻¹ * f y' * ∑ ξ : F2Vec N, sgn ((y + y') ⬝ᵥ ξ) := by
    intro y'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    unfold character
    have : sgn (ξ ⬝ᵥ y) * sgn (ξ ⬝ᵥ y') = sgn ((y + y') ⬝ᵥ ξ) := by
      rw [sgn_mul, ← dotProduct_add, dotProduct_comm]
    rw [← this]; ring
  simp_rw [e, sum_sgn]
  rw [Finset.sum_eq_single y]
  · have : y + y = 0 := by
      funext i; simp only [Pi.add_apply, Pi.zero_apply]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2 _
    rw [if_pos this]
    field_simp
  · intro y' _ hy'
    rw [if_neg]
    · simp
    · intro h; apply hy'
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact h2 _ _ this
  · simp

theorem fourier_mul (f g : F2Vec N → ℂ) (ξ : F2Vec N) :
    CoherentZThreshold.fourier (f * g) ξ =
      ∑ η, CoherentZThreshold.fourier f η * CoherentZThreshold.fourier g (ξ + η) := by
  have hg : ∀ η, CoherentZThreshold.fourier g (ξ + η) =
      ((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * character η y * g y := by
    intro η
    unfold CoherentZThreshold.fourier
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [char_mul]
  simp_rw [hg]
  have hL : CoherentZThreshold.fourier (f * g) ξ = ((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * (f y * g y) := rfl
  rw [hL]
  have hR : ∑ η, CoherentZThreshold.fourier f η * (((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * character η y * g y) =
      ((2 : ℂ) ^ N)⁻¹ * ∑ y, character ξ y * ((∑ η, character η y * CoherentZThreshold.fourier f η) * g y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun η _ => ?_))
    ring
  rw [hR]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← inversion f y]

theorem fnorm_mul_le (f g : F2Vec N → ℂ) : fourierOneNorm (f * g) ≤ fourierOneNorm f * fourierOneNorm g := by
  unfold fourierOneNorm
  simp_rw [fourier_mul]
  calc ∑ ξ, ‖∑ η, CoherentZThreshold.fourier f η * CoherentZThreshold.fourier g (ξ + η)‖ ≤ ∑ ξ, ∑ η, ‖CoherentZThreshold.fourier f η‖ * ‖CoherentZThreshold.fourier g (ξ + η)‖ := by
        apply Finset.sum_le_sum; intro ξ _
        refine (_root_.norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum (fun η _ => (norm_mul _ _).le)
    _ = ∑ η, ‖CoherentZThreshold.fourier f η‖ * ∑ ξ, ‖CoherentZThreshold.fourier g (ξ + η)‖ := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = ∑ η, ‖CoherentZThreshold.fourier f η‖ * ∑ ξ, ‖CoherentZThreshold.fourier g ξ‖ := by
        refine Finset.sum_congr rfl (fun η _ => ?_)
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight η) _ _ (fun ξ => rfl)
    _ = (∑ η, ‖CoherentZThreshold.fourier f η‖) * ∑ ξ, ‖CoherentZThreshold.fourier g ξ‖ := by rw [Finset.sum_mul]

end P9

open P9 in
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    ∀ α μ : F2Vec k,
      fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) ≤
        (1 - ((2 : ℝ) ^ k)⁻¹) *
          max (Real.exp (2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b)) - 1) 2 *
            (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by
  classical
  intro α μ
  have hdm0 : 0 ≤ deltaMax θ := by
    unfold deltaMax
    exact Real.iSup_nonneg (fun j => abs_nonneg _)
  set x := xb θ b with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; unfold xb; positivity
  have hD : 0 < (Real.exp 1 + 1) * Δ + 1 := by have := Real.exp_pos 1; positivity
  have hx1 : x * ((Real.exp 1 + 1) * Δ + 1) < 1 := by rw [← lt_div_iff₀ hD]; exact h128
  have hden : 0 < 1 - Real.exp 1 * Δ * x := by
    have : Real.exp 1 * Δ * x ≤ x * ((Real.exp 1 + 1) * Δ + 1) := by nlinarith [Real.exp_pos 1]
    linarith
  set c := 2 * x / (1 - Real.exp 1 * Δ * x) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  set s := (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) with hsdef
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  set M := max (Real.exp c - 1) 2 with hMdef
  have hM2 : 2 ≤ M := le_max_right _ _
  have hMe : Real.exp c - 1 ≤ M := le_max_left _ _
  set g : F2Vec k → (F2Vec mX → ℂ) := fun α' => gConv C θ α' (α' + μ) with hgdef
  have h133 := (eq_133_134 C θ hθ Δ hΔ hdeg b hb h128).1
  have hgx : ∀ α' (y : F2Vec mX), g α' y = (Cmu C θ μ y : ℂ) * Complex.exp (clusterL C θ α' μ y) := by
    intro α' y
    simp only [hgdef]
    rw [lemma_5 C θ hθ α' (α' + μ) y]
    have hμ : α' + (α' + μ) = μ := by
      funext i; simp only [Pi.add_apply]
      have h2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
      exact h2 _ _
    rw [hμ, (h133 α' μ y).2]
  -- the per-term bound
  have hterm : ∀ α', fourierOneNorm (g α - g α') ≤ if α' = α then 0 else M * s := by
    intro α'
    by_cases hα : α' = α
    · rw [if_pos hα, hα, sub_self]
      unfold fourierOneNorm CoherentZThreshold.fourier
      simp
    · rw [if_neg hα]
      have hb1 : fourierOneNorm (g α - g α') ≤ 2 := by
        have h1 := (eq_101_102 C θ hθ).2 α (α + μ)
        have h2 := (eq_101_102 C θ hθ).2 α' (α' + μ)
        have := fnorm_sub_le (g α) (g α')
        simp only [hgdef] at this ⊢
        linarith
      have hb2 : fourierOneNorm (g α - g α') ≤ Real.exp (c * s) - 1 := by
        set h : F2Vec mX → ℂ := fun y => clusterL C θ α' μ y - clusterL C θ α μ y with hhdef
        have hfun : g α - g α' = (-1 : ℂ) • (g α * (fun y => Complex.exp (h y) - 1)) := by
          funext y
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hgx, hhdef]
          rw [Complex.exp_sub]
          field_simp
          ring
        rw [hfun, fnorm_smul, norm_neg, norm_one, one_mul]
        have h1 := (eq_101_102 C θ hθ).2 α (α + μ)
        have h2 := (eq_144 h).2
        have h3 := eq_143 C hk θ hθ Δ hΔ hdeg b hb h128 α α' μ
        have hge : 0 ≤ Real.exp (fourierOneNorm h) - 1 := by
          have : 0 ≤ fourierOneNorm h := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
          linarith [Real.add_one_le_exp (fourierOneNorm h)]
        calc fourierOneNorm (g α * fun y => Complex.exp (h y) - 1)
            ≤ fourierOneNorm (g α) * fourierOneNorm (fun y => Complex.exp (h y) - 1) := fnorm_mul_le _ _
          _ ≤ 1 * (Real.exp (fourierOneNorm h) - 1) := by
              apply mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by norm_num)
          _ = Real.exp (fourierOneNorm h) - 1 := one_mul _
          _ ≤ Real.exp (c * s) - 1 := by
              have : fourierOneNorm h ≤ c * s := by
                rw [hcdef, hsdef]
                convert h3 using 1
                ring
              linarith [Real.exp_le_exp.mpr this]
      by_cases hs1 : s ≤ 1
      · -- convexity
        have hconv : Real.exp (c * s) ≤ s * Real.exp c + (1 - s) * Real.exp 0 := by
          have := convexOn_exp.2 (Set.mem_univ c) (Set.mem_univ 0) hs0 (by linarith : 0 ≤ 1 - s)
            (by ring : s + (1 - s) = 1)
          simp only [smul_eq_mul, mul_zero, add_zero] at this
          rw [mul_comm] at this
          exact this
        rw [Real.exp_zero] at hconv
        have : Real.exp (c * s) - 1 ≤ M * s := by nlinarith
        linarith
      · push Not at hs1
        nlinarith
  have hsplit : gConv C θ α (α + μ) - gAve C θ μ = ((2 : ℂ) ^ k)⁻¹ • ∑ α' : F2Vec k, (g α - g α') := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hgdef]
    unfold gAve
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsplit, fnorm_smul]
  have hcount : ∑ α' : F2Vec k, (if α' = α then (0 : ℝ) else M * s) = ((2 : ℝ) ^ k - 1) * (M * s) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter (fun α' : F2Vec k => ¬α' = α)) = Finset.univ.erase α := by
      ext a; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    ring
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc ‖((2 : ℂ) ^ k)⁻¹‖ * fourierOneNorm (∑ α' : F2Vec k, (g α - g α'))
      ≤ ‖((2 : ℂ) ^ k)⁻¹‖ * ∑ α' : F2Vec k, fourierOneNorm (g α - g α') :=
        mul_le_mul_of_nonneg_left (fnorm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖((2 : ℂ) ^ k)⁻¹‖ * ∑ α' : F2Vec k, (if α' = α then (0 : ℝ) else M * s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun α' _ => hterm α')) (norm_nonneg _)
    _ = ((2 : ℝ) ^ k)⁻¹ * (((2 : ℝ) ^ k - 1) * (M * s)) := by
        rw [hcount, norm_inv, norm_pow, Complex.norm_ofNat]
    _ = (1 - ((2 : ℝ) ^ k)⁻¹) * M * s := by field_simp
    _ = (1 - ((2 : ℝ) ^ k)⁻¹) * M * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by rw [hsdef]; ring
