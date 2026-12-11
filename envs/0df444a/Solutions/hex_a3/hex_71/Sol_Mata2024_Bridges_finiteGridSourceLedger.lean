-- Prove2me | solution 1 for Mata2024.Bridges.finiteGridSourceLedger
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:18.377171+00:00
-- url     : https://prove2.me/submissions/4aa138c5-02bb-4038-9848-3ef5ed8c6d5f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_bc.hex_53.Thm_Mata2024_Bridges_admissibleVerificationSourceStep
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_dd.hex_96.Thm_Noba2021_Bridges_expectedRightGridCashBounds
import Theorems.hex_1b.hex_5f.Thm_Noba2021_Bridges_finiteDiscountedLedger
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (δ : ℝ≥0) (E : ℝ) (hE : 0 ≤ E)
    (p : ℝ → ℝ) (hp : ∀ s, Integrable (fun ω => p (reserve M x π s ω)) P)
    (hStep : ∀ y ≥ 0, (∫ ω, w (y+M.X δ ω) ∂P) ≤
      Real.exp (q*(δ:ℝ))*(w y+E-(δ:ℝ)*p y)) (N : ℕ) :
    let T : ℝ≥0 := (N:ℝ≥0)*δ
    let Q (n : ℕ) := Real.exp (-q*(n:ℝ)*(δ:ℝ))*(δ:ℝ)*(∫ ω, p (reserve M x π ((n:ℝ≥0)*δ) ω) ∂P)
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      Real.exp (-q*(δ:ℝ))*(V π.L).toReal - β*(V π.R).toReal +
        Real.exp (-q*(T:ℝ))*w 0 + (∑ n ∈ Finset.range N,Q n) ≤ w x+(N:ℝ)*E := by
  dsimp only
  let t (n : ℕ) : ℝ≥0 := (n:ℝ≥0)*δ
  let U := reserve M x π
  let b (s : ℝ≥0) := Real.exp (-q*(s:ℝ))
  have ht : Monotone t := by
    intro m n h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) bot_le
  have ht0 : t 0 = 0 := by simp [t]
  have hs (n : ℕ) : t (n+1)=t n+δ := by simp [t,add_mul]
  have hm (n : ℕ) : (t (n+1):ℝ) ≤ (t n:ℝ)+(δ:ℝ) := by rw [hs,NNReal.coe_add]
  have hI (t : ℝ≥0) := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq π hπ t
  have hS := Noba2021.Bridges.controlSlopeConsequences w β hβ hw
  let βn : ℝ≥0 := ⟨β,hβ⟩
  have hLip : LipschitzWith βn w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x-w y| ≤ β*|x-y|
    exact hS.1 x y
  have hU (s : ℝ≥0) : Integrable (fun ω => w (U s ω)) P := by
    refine ((integrable_const |w 0|).add ((hI s).2.2.abs.const_mul β)).mono'
      (hLip.continuous.measurable.comp_aemeasurable (hI s).2.2.aemeasurable).aestronglyMeasurable ?_
    refine Eventually.of_forall (fun ω => ?_)
    change |w (U s ω)| ≤ |w 0|+β*|U s ω|
    have hc := hS.1 (U s ω) 0
    rw [sub_zero] at hc
    have H := abs_add_le (w (U s ω)-w 0) (w 0)
    rw [sub_add_cancel] at H
    linarith
  let W (n : ℕ) := b (t n) * ∫ ω, w (U (t n) ω) ∂P
  let L (n : ℕ) := b (t (n+1)) * ∫ ω, π.L (t (n+1)) ω-π.L (t n) ω ∂P
  let R (n : ℕ) := β * (b (t (n+1)) * ∫ ω, π.R (t (n+1)) ω-π.R (t n) ω ∂P)
  let Q (n : ℕ) := b (t n)*(δ:ℝ)*(∫ ω, p (U (t n) ω) ∂P)
  let err (n : ℕ) := b (t n)*E
  have hi : W 0 ≤ w x-(∫ ω, π.L 0 ω ∂P)+β*(∫ ω, π.R 0 ω ∂P) := by
    have H : ∀ᵐ ω ∂P, w (U 0 ω) ≤ w x-π.L 0 ω+β*π.R 0 ω := by
      filter_upwards [hπ.1.2.2] with ω ho
      have hh := hS.2.1 x (π.L 0 ω) (π.R 0 ω) ho.2.2.1 ho.2.2.2.1
      have he : U 0 ω = x-π.L 0 ω+π.R 0 ω := by simp [U,reserve,M.levy.start_zero]
      rw [he]
      linarith
    have hC : Integrable (fun ω => w x-π.L 0 ω+β*π.R 0 ω) P :=
      ((integrable_const _).sub (hI 0).1).add ((hI 0).2.1.const_mul _)
    have J := integral_mono_ae (hU 0) hC H
    have hSub : Integrable (fun ω => w x-π.L 0 ω) P :=
      (integrable_const (w x)).sub (hI 0).1
    rw [integral_add hSub ((hI 0).2.1.const_mul β),
      integral_sub (integrable_const (w x)) (hI 0).1,integral_const_mul,
      integral_const,probReal_univ,one_smul] at J
    simpa [W,b,ht0] using J
  have hf : b (t N)*w 0 ≤ W N := by
    have H := integral_mono_ae (integrable_const (w 0)) (hU (t N))
      ((hπ.2.1).mono (fun ω ho => hS.2.2.1 (U (t N) ω) (ho (t N))))
    rw [integral_const,probReal_univ,one_smul] at H
    exact mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
  have hstep (n : ℕ) (_hn : n < N) : W (n+1)-W n ≤ -L n+R n+(err n-Q n) := by
    have H := Mata2024.Bridges.admissibleVerificationSourceStep M hM q x β hq hβ π hπ w hw
      (t n) δ E p (hp _) hStep
    dsimp only at H
    change b (t n+δ)*((∫ ω, w (U (t n+δ) ω) ∂P) +
      (∫ ω, π.L (t n+δ) ω-π.L (t n) ω ∂P) -
      β*(∫ ω, π.R (t n+δ) ω-π.R (t n) ω ∂P)) ≤
      b (t n)*((∫ ω, w (U (t n) ω) ∂P)+E-(δ:ℝ)*(∫ ω, p (U (t n) ω) ∂P)) at H
    rw [← hs n] at H
    dsimp [W,L,R,err,Q]
    nlinarith
  have hW := Noba2021.Bridges.finiteDiscountedLedger
    (β*(∫ ω, π.R 0 ω ∂P)) (∫ ω, π.L 0 ω ∂P) (w x) (b (t N)*w 0) N W L R (fun n => err n-Q n) hi hf hstep
  rw [Finset.sum_sub_distrib] at hW
  have hErr : (∑ n ∈ Finset.range N, err n) ≤ (N:ℝ)*E := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, E := Finset.sum_le_sum (fun n _ => by
        apply mul_le_of_le_one_left hE
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (t n).coe_nonneg))
      _ = _ := by simp
  have hLA : ∀ᵐ ω ∂P, Monotone (fun s => π.L s ω) ∧ 0 ≤ π.L 0 ω ∧
      ∀ s, ContinuousWithinAt (fun u => π.L u ω) (Ici s) s :=
    hπ.1.2.2.mono fun ω ho => ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
  have hRA : ∀ᵐ ω ∂P, Monotone (fun s => π.R s ω) ∧ 0 ≤ π.R 0 ω ∧
      ∀ s, ContinuousWithinAt (fun u => π.R u ω) (Ici s) s :=
    hπ.1.2.2.mono fun ω ho => ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
  obtain ⟨hLF,hGL,_⟩ := Noba2021.Bridges.expectedRightGridCashBounds P π.L
    (fun s => (hI s).1) hLA q δ hq δ.coe_nonneg t ht ht0 hm N
  obtain ⟨hRF,_,hGR⟩ := Noba2021.Bridges.expectedRightGridCashBounds P π.R
    (fun s => (hI s).2.1) hRA q δ hq δ.coe_nonneg t ht ht0 hm N
  have hR := mul_le_mul_of_nonneg_left hGR hβ
  simp only [R,← Finset.mul_sum] at hW
  rw [← mul_add] at hW
  refine ⟨hLF,hRF,?_⟩
  dsimp only [L,b] at hW
  have hQ (n : ℕ) : Real.exp (-q*(n:ℝ)*(δ:ℝ))*(δ:ℝ)*
      (∫ ω, p (reserve M x π ((n:ℝ≥0)*δ) ω) ∂P) = Q n := by
    dsimp [Q,b,t,U]
    push_cast
    rw [mul_assoc (-q)]
  simp_rw [hQ]
  linarith
