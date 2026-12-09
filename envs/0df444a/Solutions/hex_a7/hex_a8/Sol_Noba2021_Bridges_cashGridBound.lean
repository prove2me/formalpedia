-- Prove2me | solution 1 for Noba2021.Bridges.cashGridBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:14.439302+00:00
-- url     : https://prove2.me/submissions/26a5d001-c726-444b-b6f3-1b9749bbbe90

import Theorems.hex_7e.hex_ab.Thm_Noba2021_Bridges_cashGridRecursion
import Theorems.hex_fa.hex_5c.Thm_Noba2021_Bridges_cashGridLinearLedger
import Theorems.hex_1e.hex_c8.Thm_Noba2021_Bridges_clippedQuadraticCashIdentity
import Theorems.hex_5c.hex_95.Thm_Noba2021_Bridges_clippedStepCashExpectation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (hY : Adapted F Y) (hIY : ∀ i, Integrable (Y i) P)
    (a x m K : ℝ) (ha : 0 < a) (h₀ : ∀ ω, Y 0 ω = x)
    (hInd : ∀ (i : ℕ) (g : Ω → ℝ), Measurable[F i] g →
      IndepFun g (fun ω => Y (i+1) ω-Y i ω) P)
    (hm : ∀ i, (∫ ω, Y (i+1) ω-Y i ω ∂P) = m)
    (hK : ∀ i, (∫ ω, min ((Y (i+1) ω-Y i ω)^2) (2*a*|Y (i+1) ω-Y i ω|) ∂P) ≤ K) :
    ∃ L R : ℕ → Ω → ℝ,
      Adapted F L ∧ Adapted F R ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ i ω, 0 ≤ L i ω ∧ 0 ≤ R i ω ∧ Y i ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ i, (∫⁻ ω, ENNReal.ofReal (L i ω+R i ω) ∂P) ≤
        ENNReal.ofReal (|x|+a/4+(i:ℝ)*(a*|m|+K)/a) := by
  obtain ⟨L,R,hL,hR,hmono,hinit,hband,hrec⟩ :=
    Noba2021.Bridges.cashGridRecursion F Y hY a ha
  have hn (i : ℕ) (ω : Ω) : 0 ≤ L i ω ∧ 0 ≤ R i ω := by
    refine ⟨?_,?_⟩
    · exact ((hinit ω).1 ▸ le_max_left (0:ℝ) _).trans ((hmono ω).1 (Nat.zero_le i))
    · exact ((hinit ω).2 ▸ le_max_left (0:ℝ) _).trans ((hmono ω).2 (Nat.zero_le i))
  refine ⟨L,R,hL,hR,hmono,fun i ω => ⟨(hn i ω).1,(hn i ω).2,hband i ω⟩,?_⟩
  let U (i : ℕ) (ω : Ω) := Y i ω-L i ω+R i ω
  let f (z : ℝ) := z*(a-z)
  let A (i : ℕ) := ∫ ω, L i ω+R i ω ∂P
  let B (i : ℕ) := ∫ ω, f (U i ω) ∂P
  have hM (i : ℕ) : Measurable[F i] (U i) := ((hY i).sub (hL i)).add (hR i)
  have hc := Noba2021.Bridges.clippedQuadraticCashIdentity a ha
  let W (u : ℝ) := if u < 0 then a*u else if a < u then a*(a-u) else u*(a-u)
  have hfb (i : ℕ) (ω : Ω) : 0 ≤ f (U i ω) ∧ f (U i ω) ≤ a^2/4 := by
    have hu := hband i ω
    change U i ω ∈ Icc 0 a at hu
    have hf := hc.2.2 (U i ω) hu
    change 0 ≤ W (U i ω) ∧ W (U i ω) ≤ a^2/4 at hf
    simpa [W,f,if_neg hu.1.not_gt,if_neg hu.2.not_gt] using hf
  have hBI (i : ℕ) : Integrable (fun ω => f (U i ω)) P := by
    have hf : Continuous f := by unfold f; fun_prop
    refine (integrable_const (a^2/4)).mono' (hf.measurable.comp
      ((hM i).mono (F.le i) le_rfl)).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hfb i ω).1]; exact (hfb i ω).2)
  have hLI (i : ℕ) : Integrable (L i) P ∧ Integrable (R i) P := by
    induction i with
    | zero =>
      have h := funext h₀
      have hhL : L 0 = fun _ => max 0 (x-a) := funext fun ω => by rw [(hinit ω).1,h₀]
      have hhR : R 0 = fun _ => max 0 (-x) := funext fun ω => by rw [(hinit ω).2,h₀]
      rw [hhL,hhR]
      exact ⟨integrable_const _,integrable_const _⟩
    | succ i ih =>
      have hj := ((hIY (i+1)).sub ih.1).add ih.2
      have hLA : L (i+1) = fun ω => L i ω+max 0 (Y (i+1) ω-L i ω+R i ω-a) :=
        funext fun ω => by linarith [(hrec i ω).1]
      have hRA : R (i+1) = fun ω => R i ω+max 0 (-(Y (i+1) ω-L i ω+R i ω)) :=
        funext fun ω => by linarith [(hrec i ω).2.1]
      rw [hLA,hRA]
      exact ⟨ih.1.add ((integrable_const (0:ℝ)).sup (hj.sub (integrable_const _))),
        ih.2.add ((integrable_const (0:ℝ)).sup hj.neg)⟩
  have hA₀ : A 0 ≤ |x| := by
    unfold A
    simp_rw [fun ω => (hinit ω).1,fun ω => (hinit ω).2,h₀]
    -- For admissible initial clipping, the total initial adjustment is distance to the band.
    have hs : max 0 (x-a)+max 0 (-x) ≤ |x| := by
      by_cases h : 0 ≤ x
      · rw [max_eq_left (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
        exact max_le h (by linarith)
      · rw [max_eq_left (show x-a ≤ 0 by linarith [lt_of_not_ge h]),
          max_eq_right (neg_nonneg.mpr (le_of_not_ge h)),zero_add,abs_of_nonpos (le_of_not_ge h)]
    simpa using hs
  have hB₀ : 0 ≤ B 0 := integral_nonneg (fun ω => (hfb 0 ω).1)
  have hB (i : ℕ) : B i ≤ a^2/4 := by
    have hh := integral_mono (hBI i) (integrable_const (a^2/4)) (fun ω => (hfb i ω).2)
    simpa using hh
  have hstep (i : ℕ) : a*(A (i+1)-A i) ≤ B (i+1)-B i + a*|m|+K := by
    let V (ω : Ω) := Y (i+1) ω-Y i ω
    have hV : Integrable V P := (hIY (i+1)).sub (hIY i)
    have hI : IndepFun (fun ω => a-2*U i ω) V P :=
      hInd i _ (measurable_const.sub (measurable_const.mul (hM i)))
    have hh := Noba2021.Bridges.clippedStepCashExpectation P a ha (U i) V
      ((hM i).mono (F.le i) le_rfl) (hband i) hV hI
    have hVE (ω : Ω) : U i ω+V ω = Y (i+1) ω-L i ω+R i ω := by dsimp [U,V]; ring
    simp_rw [hVE,← (fun ω => (hrec i ω).1),← (fun ω => (hrec i ω).2.1),
      ← (fun ω => (hrec i ω).2.2)] at hh
    have hCash (ω : Ω) :
        (L (i+1) ω-L i ω)+(R (i+1) ω-R i ω) =
          (L (i+1) ω+R (i+1) ω)-(L i ω+R i ω) := by ring
    simp_rw [hCash] at hh
    have hsub :
        (∫ ω, L (i+1) ω+R (i+1) ω-(L i ω+R i ω) ∂P) = A (i+1)-A i :=
      integral_sub (f := fun ω => L (i+1) ω+R (i+1) ω)
        (g := fun ω => L i ω+R i ω) ((hLI (i+1)).1.add (hLI (i+1)).2)
        ((hLI i).1.add (hLI i).2)
    have hVmean : (∫ ω, V ω ∂P) = m := hm i
    rw [hsub,hVmean] at hh
    exact hh.trans (add_le_add le_rfl (hK i))
  have hbound := Noba2021.Bridges.cashGridLinearLedger A B a x (a*|m|) K hA₀ hB₀ hB hstep ha
  intro i
  have he : ENNReal.ofReal (A i) = ∫⁻ ω, ENNReal.ofReal (L i ω+R i ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal
      (f := fun ω => L i ω+R i ω) ((hLI i).1.add (hLI i).2)
      (Eventually.of_forall (fun ω => add_nonneg (hn i ω).1 (hn i ω).2))
  rw [← he]
  exact ENNReal.ofReal_le_ofReal (hbound i)
