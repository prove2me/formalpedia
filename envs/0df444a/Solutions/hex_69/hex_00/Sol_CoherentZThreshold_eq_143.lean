-- Prove2me | solution 1 for CoherentZThreshold.eq_143
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:38:42.97851+00:00
-- url     : https://prove2.me/submissions/289ef3c3-e681-4443-9c01-21717bc9ffe5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_0a.hex_f1.Thm_CoherentZThreshold_eq_118_119
import Theorems.hex_c5.hex_bf.Thm_CoherentZThreshold_eq_133_134

open Matrix Filter Topology

open CoherentZThreshold

set_option autoImplicit false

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


namespace P9

variable {N : ℕ}

theorem fnorm_one : fourierOneNorm (fun _ : F2Vec N => (1 : ℂ)) = 1 := by
  unfold fourierOneNorm CoherentZThreshold.fourier
  have h : ∀ ξ : F2Vec N, ((2 : ℂ) ^ N)⁻¹ * ∑ y : F2Vec N, character ξ y * 1 = if ξ = 0 then 1 else 0 := by
    intro ξ
    simp only [mul_one]
    unfold character
    rw [sum_sgn]
    split_ifs
    · field_simp
    · simp
  simp_rw [h]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro ξ _ hξ; simp [hξ]
  · simp

theorem fnorm_prod_le {ι : Type} (s : Finset ι) (F : ι → F2Vec N → ℂ) :
    fourierOneNorm (∏ i ∈ s, F i) ≤ ∏ i ∈ s, fourierOneNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have : (1 : F2Vec N → ℂ) = fun _ => (1 : ℂ) := rfl
    rw [this, fnorm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (fnorm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem prod_sgn {ι : Type} (s : Finset ι) (v : ι → ZMod 2) : ∏ j ∈ s, sgn (v j) = sgn (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn_mul]

end P9

namespace P9

variable {n mX mZ k : ℕ}

theorem wt_indicator (γ : Finset (Fin n)) : wt (indicator γ) = γ.card := by
  unfold wt supp indicator
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; by_contra hj; rw [if_neg hj] at h; exact absurd h (by decide)
  · intro hj; rw [if_pos hj]

theorem act_indep (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α α' μ : F2Vec k) (γ : Finset (Fin n))
    (hHX : C.HX *ᵥ indicator γ = 0) (hsmall : γ.card < C.dZ) (x : F2Vec mX) :
    activity C θ α' μ γ x = activity C θ α μ γ x := by
  have hOX : C.OX *ᵥ indicator γ = 0 := by
    by_contra hne
    have hmem : wt (indicator γ) ∈ {w : ℕ | ∃ e : F2Vec n, C.HX *ᵥ e = 0 ∧ C.OX *ᵥ e ≠ 0 ∧ w = wt e} :=
      ⟨indicator γ, hHX, hne, rfl⟩
    have := Nat.sInf_le hmem
    rw [wt_indicator] at this
    unfold CSSCode.dZ at hsmall
    omega
  have hsign : ∀ β : F2Vec k, ∏ j ∈ γ, sgn ((β ᵥ* C.OX) j) = 1 := by
    intro β
    rw [prod_sgn]
    have : ∑ j ∈ γ, (β ᵥ* C.OX) j = (β ᵥ* C.OX) ⬝ᵥ indicator γ := by
      unfold indicator
      simp [dotProduct, Finset.sum_ite_mem]
    rw [this, ← Matrix.dotProduct_mulVec, hOX, dotProduct_zero]
    simp [sgn]
  have hsplit : ∀ β : F2Vec k, activity C θ β μ γ x =
      (∏ j ∈ γ, sgn ((β ᵥ* C.OX) j)) * ∏ j ∈ γ, (Complex.I * (Real.tan (2 * θ j) : ℂ) * (Iind C μ j x : ℂ)) := by
    intro β
    unfold activity
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    ring
  rw [hsplit, hsplit, hsign, hsign]

end P9

open P9 in
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    ∀ α α' μ : F2Vec k,
      fourierOneNorm (fun x => clusterL C θ α' μ x - clusterL C θ α μ x) ≤
        2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by
  classical
  intro α α' μ
  obtain ⟨hA, hS, _, hd, he, hf⟩ := eq_133_134 C θ hθ Δ hΔ hdeg b hb h128
  have hdm0 : 0 ≤ deltaMax θ := by
    unfold deltaMax
    exact Real.iSup_nonneg (fun j => abs_nonneg _)
  set z : Polymer C.HX → ℝ := fun γ => zMaj θ b γ.1 with hzdef
  set T : F2Vec k → RandKSATSample.Main.ClusterLabel (Polymer C.HX) → F2Vec mX → ℂ :=
    fun β Γ y => RandKSATSample.Main.clusterTerm (Incompatible C.HX) (fun γ => activity C θ β μ γ.1 y) Γ
    with hTdef
  have hTsum : ∀ β y, Summable (fun Γ => T β Γ y) := fun β y => (hA β μ y).1.of_norm
  set D : RandKSATSample.Main.ClusterLabel (Polymer C.HX) → F2Vec mX → ℂ := fun Γ y => T α' Γ y - T α Γ y
    with hDdef
  have hDsum : ∀ y, Summable (fun Γ => D Γ y) := fun y => (hTsum α' y).sub (hTsum α y)
  have hfun : (fun x => clusterL C θ α' μ x - clusterL C θ α μ x) = fun y => ∑' Γ, D Γ y := by
    funext y
    unfold clusterL RandKSATSample.Main.clusterSeries
    rw [← (hTsum α' y).tsum_sub (hTsum α y)]
  -- bound for one cluster term
  have hTnorm : ∀ β Γ, fourierOneNorm (T β Γ) ≤
      (1 / ((Γ.1 + 1).factorial : ℝ)) * |((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℝ)| *
        ∏ i, deltaMax θ ^ (Γ.2 i).1.card := by
    intro β Γ
    set c : ℂ := ((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℂ) / ((Γ.1 + 1).factorial : ℂ)
      with hcdef
    have hT : T β Γ = c • ∏ i, (activity C θ β μ (Γ.2 i).1) := by
      funext y
      simp only [hTdef, hcdef, RandKSATSample.Main.clusterTerm, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
    rw [hT, fnorm_smul]
    have hc : ‖c‖ = (1 / ((Γ.1 + 1).factorial : ℝ)) *
        |((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℝ)| := by
      rw [hcdef, norm_div, Complex.norm_intCast, Complex.norm_natCast]; ring
    rw [hc]
    have hprodb : fourierOneNorm (∏ i, (activity C θ β μ (Γ.2 i).1)) ≤ ∏ i, deltaMax θ ^ (Γ.2 i).1.card := by
      refine (fnorm_prod_le _ _).trans ?_
      apply Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      intro i _
      have h1 := ((eq_118_119 C θ hθ).2 β μ (Γ.2 i).1)
      exact h1.1.trans h1.2
    exact mul_le_mul_of_nonneg_left hprodb (by positivity)
  have hcl0 : ∀ Γ, 0 ≤ clusterAbsTerm C.HX z Γ := by
    intro Γ
    unfold clusterAbsTerm
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro i _
    simp only [hzdef]; unfold zMaj; positivity
  have hDbound : ∀ Γ, fourierOneNorm (D Γ) ≤ 2 * Real.exp (-b * (C.dZ : ℝ)) * clusterAbsTerm C.HX z Γ := by
    intro Γ
    by_cases hbig : ∃ i, C.dZ ≤ (Γ.2 i).1.card
    · obtain ⟨i0, hi0⟩ := hbig
      have h1 : fourierOneNorm (D Γ) ≤ fourierOneNorm (T α' Γ) + fourierOneNorm (T α Γ) := by
        have : D Γ = T α' Γ - T α Γ := rfl
        rw [this]; exact fnorm_sub_le _ _
      have hprod : ∏ i, deltaMax θ ^ (Γ.2 i).1.card ≤
          Real.exp (-b * (C.dZ : ℝ)) * ∏ i, z (Γ.2 i) := by
        have e1 : ∏ i, z (Γ.2 i) = (∏ i, deltaMax θ ^ (Γ.2 i).1.card) *
            Real.exp (b * ∑ i, ((Γ.2 i).1.card : ℝ)) := by
          simp only [hzdef, zMaj, mul_pow, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [← Real.exp_nat_mul]; ring_nf
        rw [e1]
        have hsum : (C.dZ : ℝ) ≤ ∑ i, ((Γ.2 i).1.card : ℝ) := by
          have : ((Γ.2 i0).1.card : ℝ) ≤ ∑ i, ((Γ.2 i).1.card : ℝ) :=
            Finset.single_le_sum (f := fun i => ((Γ.2 i).1.card : ℝ)) (fun i _ => Nat.cast_nonneg _)
              (Finset.mem_univ i0)
          have h2 : (C.dZ : ℝ) ≤ ((Γ.2 i0).1.card : ℝ) := by exact_mod_cast hi0
          linarith
        have hP : 0 ≤ ∏ i, deltaMax θ ^ (Γ.2 i).1.card := Finset.prod_nonneg (fun i _ => pow_nonneg hdm0 _)
        have hE : 1 ≤ Real.exp (-b * (C.dZ : ℝ)) * Real.exp (b * ∑ i, ((Γ.2 i).1.card : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith
        calc ∏ i, deltaMax θ ^ (Γ.2 i).1.card = (∏ i, deltaMax θ ^ (Γ.2 i).1.card) * 1 := (mul_one _).symm
          _ ≤ (∏ i, deltaMax θ ^ (Γ.2 i).1.card) *
              (Real.exp (-b * (C.dZ : ℝ)) * Real.exp (b * ∑ i, ((Γ.2 i).1.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hE hP
          _ = Real.exp (-b * (C.dZ : ℝ)) *
              ((∏ i, deltaMax θ ^ (Γ.2 i).1.card) * Real.exp (b * ∑ i, ((Γ.2 i).1.card : ℝ))) := by ring
      have hcoef : 0 ≤ (1 / ((Γ.1 + 1).factorial : ℝ)) *
          |((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℝ)| := by positivity
      have h2 := hTnorm α' Γ
      have h3 := hTnorm α Γ
      have h4 := mul_le_mul_of_nonneg_left hprod hcoef
      have hcl : clusterAbsTerm C.HX z Γ = (1 / ((Γ.1 + 1).factorial : ℝ)) *
          |((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℝ)| * ∏ i, z (Γ.2 i) := rfl
      rw [hcl]
      nlinarith
    · push Not at hbig
      have hzero : D Γ = 0 := by
        funext y
        simp only [hDdef, hTdef, Pi.zero_apply]
        unfold RandKSATSample.Main.clusterTerm
        rw [sub_eq_zero]
        congr 1
        refine Finset.prod_congr rfl (fun i _ => ?_)
        exact act_indep C θ α α' μ (Γ.2 i).1 (Γ.2 i).2.2.2 (hbig i) y
      rw [hzero]
      have : fourierOneNorm (0 : F2Vec mX → ℂ) = 0 := by
        unfold fourierOneNorm CoherentZThreshold.fourier; simp
      rw [this]
      have := hcl0 Γ
      positivity
  have hsumB : Summable (fun Γ => 2 * Real.exp (-b * (C.dZ : ℝ)) * clusterAbsTerm C.HX z Γ) := hS.mul_left _
  have hDnn : ∀ Γ, 0 ≤ fourierOneNorm (D Γ) := fun Γ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsumD : Summable (fun Γ => fourierOneNorm (D Γ)) := Summable.of_nonneg_of_le hDnn hDbound hsumB
  have hinter : fourierOneNorm (fun y => ∑' Γ, D Γ y) ≤ ∑' Γ, fourierOneNorm (D Γ) := by
    have hcoef : ∀ ξ, CoherentZThreshold.fourier (fun y => ∑' Γ, D Γ y) ξ =
        ∑' Γ, CoherentZThreshold.fourier (D Γ) ξ := by
      intro ξ
      unfold CoherentZThreshold.fourier
      have : ∀ y, character ξ y * ∑' Γ, D Γ y = ∑' Γ, character ξ y * D Γ y := fun y => by
        rw [tsum_mul_left]
      simp_rw [this]
      rw [← Summable.tsum_finsetSum (fun y _ => (hDsum y).mul_left (character ξ y))]
      rw [← tsum_mul_left]
    have hsumξ : ∀ ξ, Summable (fun Γ => ‖CoherentZThreshold.fourier (D Γ) ξ‖) := by
      intro ξ
      refine Summable.of_nonneg_of_le (fun Γ => norm_nonneg _) (fun Γ => ?_) hsumD
      exact Finset.single_le_sum (f := fun ξ' => ‖CoherentZThreshold.fourier (D Γ) ξ'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ ξ)
    unfold fourierOneNorm
    simp_rw [hcoef]
    calc ∑ ξ, ‖∑' Γ, CoherentZThreshold.fourier (D Γ) ξ‖
        ≤ ∑ ξ, ∑' Γ, ‖CoherentZThreshold.fourier (D Γ) ξ‖ :=
          Finset.sum_le_sum (fun ξ _ => norm_tsum_le_tsum_norm (hsumξ ξ))
      _ = ∑' Γ, ∑ ξ, ‖CoherentZThreshold.fourier (D Γ) ξ‖ :=
          (Summable.tsum_finsetSum (fun ξ _ => hsumξ ξ)).symm
  have hchain : ∑' Γ, clusterAbsTerm C.HX z Γ ≤ (n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b)) :=
    hd.trans (he.trans hf)
  rw [hfun]
  calc fourierOneNorm (fun y => ∑' Γ, D Γ y) ≤ ∑' Γ, fourierOneNorm (D Γ) := hinter
    _ ≤ ∑' Γ, 2 * Real.exp (-b * (C.dZ : ℝ)) * clusterAbsTerm C.HX z Γ :=
        Summable.tsum_le_tsum hDbound hsumD hsumB
    _ = 2 * Real.exp (-b * (C.dZ : ℝ)) * ∑' Γ, clusterAbsTerm C.HX z Γ := tsum_mul_left
    _ ≤ 2 * Real.exp (-b * (C.dZ : ℝ)) * ((n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b))) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
    _ = 2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by ring

