-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.signedCharacteristicRootsClosedUnderWeakLimitsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:57:29.51914+00:00
-- url     : https://prove2.me/submissions/2f40303b-9a81-4cdc-818e-99f842f803c3

import Mathlib
import Theorems.hex_e1.hex_df.Thm_Kyprianou_Ch06_Bridges_signedConvolutionRootRectangularTailBoundV2
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

private theorem charLimit (l : Filter Nat) (m : Nat → ProbabilityMeasure (NNReal × Real))
    (mu : ProbabilityMeasure (NNReal × Real)) (hm : Tendsto m l (𝓝 mu))
    (v t : Real) :
    Tendsto (fun n => ∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(m n : Measure (NNReal × Real))) l
      (𝓝 (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(mu : Measure (NNReal × Real)))) := by
  let f (z : NNReal × Real) := Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex))
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hfn (z : NNReal × Real) : ‖f z‖ = 1 := by simp [f,Complex.norm_exp,Complex.mul_re]
  let r := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (f z).re)
    (Complex.continuous_re.comp hfc) 1 (fun z => (Complex.abs_re_le_norm _).trans_eq (hfn z))
  let i := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (f z).im)
    (Complex.continuous_im.comp hfc) 1 (fun z => (Complex.abs_im_le_norm _).trans_eq (hfn z))
  let g := BoundedContinuousFunction.ofNormedAddCommGroup f hfc 1 (fun z => (hfn z).le)
  have hr := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm) r
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm) i
  have he (p : ProbabilityMeasure (NNReal × Real)) :
      (∫ z, f z ∂(p : Measure (NNReal × Real))) =
        (↑(∫ z, r z ∂(p : Measure (NNReal × Real))) : Complex) +
          (↑(∫ z, i z ∂(p : Measure (NNReal × Real))) : Complex)*Complex.I := by
    have hf : Integrable f (p : Measure (NNReal × Real)) := g.integrable _
    have hrr : (∫ z, r z ∂(p : Measure (NNReal × Real))) = (∫ z, f z ∂(p : Measure (NNReal × Real))).re := integral_re hf
    have hii : (∫ z, i z ∂(p : Measure (NNReal × Real))) = (∫ z, f z ∂(p : Measure (NNReal × Real))).im := integral_im hf
    rw [hrr,hii,Complex.re_add_im]
  have hr' := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hi' := Complex.continuous_ofReal.continuousAt.tendsto.comp hi
  change Tendsto (fun n => ∫ z, f z ∂(m n : Measure (NNReal × Real))) l (𝓝 (∫ z, f z ∂(mu : Measure (NNReal × Real))))
  rw [he mu]
  exact (hr'.add (hi'.mul_const Complex.I)).congr' (Eventually.of_forall fun n => (he (m n)).symm)

/-- Signed joint characteristic convolution roots are preserved by weak limits. -/
theorem solution (positive : Bool) (m : Nat) (hm : 0 < m)
    (mu : Nat → ProbabilityMeasure (NNReal × Real)) (nu : ProbabilityMeasure (NNReal × Real))
    (hlim : Tendsto mu atTop (𝓝 nu))
    (hs : ∀ n, ∀ᵐ z ∂(mu n : Measure (NNReal × Real)), if positive then 0 ≤ z.2 else z.2 ≤ 0)
    (hr : ∀ n, ∃ p : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(mu n : Measure (NNReal × Real))) =
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(p : Measure (NNReal × Real)))^m) :
    ∃ p : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real))) =
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(p : Measure (NNReal × Real)))^m := by
  classical
  choose rho hroot using hr
  let A := Set.range mu
  let B := Set.range rho
  have hcomp : IsCompact (closure A) := by
    apply (hlim.isCompact_insert_range).of_isClosed_subset isClosed_closure
    exact closure_minimal (Set.subset_insert _ _) hlim.isCompact_insert_range.isClosed
  have ht := isTightMeasureSet_of_isCompact_closure hcomp
  have htR : IsTightMeasureSet {x | ∃ p ∈ B, (p : Measure (NNReal × Real)) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro eps heps
    obtain ⟨K,hK,hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht eps heps
    let f (z : NNReal × Real) := max z.1 (Real.toNNReal |z.2|)
    have hf : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨R,hR⟩ := hK.bddAbove_image hf.continuousOn
    let C : Set (NNReal × Real) := Set.Icc 0 R ×ˢ Set.Icc (-(R : Real)) (R : Real)
    have hKC : K ⊆ C := by
      intro z hz
      have hb := hR (Set.mem_image_of_mem f hz)
      change max z.1 (Real.toNNReal |z.2|) ≤ R at hb
      have habs := Real.toNNReal_le_iff_le_coe.mp ((le_max_right z.1 (Real.toNNReal |z.2|)).trans hb)
      exact ⟨⟨z.1.2, (le_max_left _ _).trans hb⟩,abs_le.mp habs⟩
    refine ⟨C,isCompact_Icc.prod isCompact_Icc,?_⟩
    rintro x ⟨p,⟨n,rfl⟩,rfl⟩
    have hb := Kyprianou.Ch06.Bridges.signedConvolutionRootRectangularTailBoundV2 positive m hm
      (mu n : Measure (NNReal × Real)) (rho n : Measure (NNReal × Real)) (hs n) (hroot n) R
    exact hb.trans ((measure_mono (Set.compl_subset_compl.mpr hKC)).trans
      (hbound (mu n : Measure (NNReal × Real)) ⟨mu n,⟨n,rfl⟩,rfl⟩))
  have hc := isCompact_closure_of_isTightMeasureSet htR
  obtain ⟨p,_,hcl⟩ := hc.exists_mapClusterPt_of_frequently
    (show ∃ᶠ n in atTop, rho n ∈ closure B from
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)).frequently)
  let l := atTop ⊓ Filter.comap rho (𝓝 p)
  haveI : l.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨v,hv,hvt⟩ := Filter.mem_comap.mp ht
    have hf := (mapClusterPt_iff_frequently.mp hcl v hv).and_eventually hs
    obtain ⟨n,hn,hsn⟩ := hf.exists
    exact ⟨n,hsn,hvt hn⟩
  have hl : l ≤ atTop := inf_le_left
  have hp : Tendsto rho l (𝓝 p) := Filter.map_le_iff_le_comap.mpr inf_le_right
  refine ⟨p,?_⟩
  intro v t
  have h1 := charLimit l mu nu (hlim.mono_left hl) v t
  have h2 := (charLimit l rho p hp v t).pow m
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun n => (hroot n v t).symm))
