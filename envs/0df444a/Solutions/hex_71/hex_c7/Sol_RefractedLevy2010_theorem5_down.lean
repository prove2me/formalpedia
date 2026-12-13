-- Prove2me | solution 1 for RefractedLevy2010.theorem5_down
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:50:13.802413+00:00
-- url     : https://prove2.me/submissions/4f4d78ab-bd75-4505-aeab-0e70955833ad

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_df.hex_2a.Thm_RefractedLevy2010_Bridges_downDensityCoefficientIntegral
import Theorems.hex_f2.hex_95.Thm_RefractedLevy2010_Bridges_integratedRefractedKernel
import Theorems.hex_32.hex_3f.Thm_RefractedLevy2010_Bridges_bandKernelSplitIntegral
import Theorems.hex_7a.hex_b8.Thm_RefractedLevy2010_Bridges_exitBudgetUsingDensity
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    exitValue P q (lower U 0) Set.univ =
      z W V q δ b x -
        q * tailLaplace W r b / tailLaplace (deriv W) r b * w W V δ b x 0 := by
  classical
  letI := X.isProbability
  obtain ⟨W',V',p,r',hW',hV',hp,hr',hRoots⟩ := RefractedLevy2010.scalePair X δ hδ q hq.le
  obtain ⟨hp0,hpr,_,_,hI,_,_⟩ := Bridges.rootTiltScalesAndTails X δ b q hδ hb hq W V hW hV p r hp hr
  have hr0 := hp0.trans hpr
  have hrψ : X.ψ r-q = δ*r := by
    have h := hr.1.2
    change X.ψ r-δ*r = q at h
    linarith
  have hXN : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  let c (y : ℝ) := if b ≤ y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b
  let N := tailLaplace (deriv W) r b
  let K := kernel W V δ b x
  let w₀ := w W V δ b x 0
  obtain ⟨hc,hC⟩ := Bridges.downDensityCoefficientIntegral X hXN δ q r b hδ.1 hq.le hr0 hb hrψ W hW hI
  let A := max b x
  have hxA : x ≤ A := le_max_right _ _
  have hbA : b ≤ A := le_max_left _ _
  have hA0 := hx.trans hxA
  have hB := (Bridges.bandKernelSplitIntegral X hXN q δ b A hq.le hδ.1.le hb hbA W V hW hV univ MeasurableSet.univ
    x ⟨hx,hxA⟩).1
  simp only [univ_inter] at hB
  have hZero (y : ℝ) (hy : y ∈ Ioi A) : K y = 0 := by
    dsimp [K]
    rw [kernel,if_pos (hbA.trans hy.le),hV.1 _ (sub_neg.mpr (hxA.trans_lt hy))]
  have hUnion : Icc (0 : ℝ) A ∪ Ioi A = Ici 0 := by
    ext y
    simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
    constructor
    · rintro (H|H); exact H.1; exact hA0.trans H.le
    · intro H
      by_cases hy : y ≤ A
      · exact Or.inl ⟨H,hy⟩
      · exact Or.inr (lt_of_not_ge hy)
  have hDis : Disjoint (Icc (0 : ℝ) A) (Ioi A) := disjoint_left.mpr fun _ H H' => H'.not_ge H.2
  have hZae : K =ᵐ[volume.restrict (Ioi A)] 0 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hZero y hy
  have hZ : IntegrableOn K (Ioi A) := (integrable_zero _ _ _).congr hZae.symm
  have hK : IntegrableOn K (Ici 0) := hUnion ▸ hB.union hZ
  have hKE : (∫ y in Ici (0 : ℝ), K y) =
      (∫ y in (0 : ℝ)..x,W y)+δ*(∫ y in b..x,V (x-y)*W y) := by
    rw [← hUnion,setIntegral_union hDis measurableSet_Ioi hB hZ,integral_eq_zero_of_ae hZae,add_zero]
    exact Bridges.integratedRefractedKernel X δ b q A x hδ hq.le hx hxA hb hbA W V hW hV
  have heq : downDensity W V δ b r x = (Ici 0).indicator (fun y => w₀/N*c y-K y) := by
    funext y
    by_cases hy : 0 ≤ y <;> simp [downDensity,c,N,K,w₀,hy]
  have hf : Integrable (downDensity W V δ b r x) volume := by
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ici).2 ((hc.const_mul _).sub hK)
  have hF := RefractedLevy2010.theorem6_down X hcomplete δ hδ b x U hU q hq W V hW hV r hr hx hb
  have hT := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  rw [Bridges.exitBudgetUsingDensity P U q hq (lower U 0)
    (hT.measurable.mono hT.measurableSpace_le le_rfl) _ hF hf,heq,integral_indicator measurableSet_Ici,
    integral_sub (hc.const_mul _) hK,integral_const_mul,hC,hKE]
  unfold z Z
  dsimp [w₀,N]
  ring
