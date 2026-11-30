-- Prove2me | solution 1 for TendstoLocallyUniformlyOn.fderiv_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:47.195491+00:00
-- url     : https://prove2.me/submissions/639a2ea0-1866-4d83-9fe3-51f4d6bb496f

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_93.hex_88.Thm_TendstoLocallyUniformlyOn_fderiv_pi
public import Theorems.hex_3a.hex_76.Thm_TendstoLocallyUniformlyOn_analyticOnNhd_finiteDimensional
public import Theorems.hex_24.hex_90.Thm_DifferentiableOn_analyticOnNhd_finiteDimensional
public import Theorems.hex_8a.hex_c3.Thm_Differentiable_analyticOnNhd_finiteDimensional
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
namespace TendstoLocallyUniformlyOn
theorem _root_.solution
    {U : Set E} {l : Filter κ} [l.NeBot] {f : κ → E → F} {g : E → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) l U := by
  let e := (Module.finBasis ℂ E).equivFunL
  have hc := hlim.comp e.symm (fun _ hx => hx) e.symm.continuous.continuousOn
  have hd := hc.fderiv_pi (hf.mono fun n hn =>
    hn.comp (e.symm.toContinuousLinearMap.analyticOnNhd _) (fun _ hx => hx))
    (hU.preimage e.symm.continuous)
  let L := (ContinuousLinearMap.compL ℂ E (Fin (Module.finrank ℂ E) → ℂ) F).flip
    e.toContinuousLinearMap
  have H := (L.uniformContinuous.comp_tendstoLocallyUniformlyOn hd).comp e
    (fun x hx => show e x ∈ e.symm ⁻¹' U by simpa using hx) e.continuous.continuousOn
  have heq {a : E → F} {x : E} (ha : DifferentiableAt ℂ a x) :
      L (fderiv ℂ (a ∘ e.symm) (e x)) = fderiv ℂ a x := by
    have ha' : DifferentiableAt ℂ a (e.symm (e x)) := by simpa using ha
    rw [fderiv_comp _ ha' e.symm.differentiableAt, e.symm.fderiv]
    ext v
    simp [L]
  have H' := H.congr_inseparable (hf.mono fun n hn x hx =>
    Inseparable.of_eq (heq (hn x hx).differentiableAt))
  exact H'.congr_right fun x hx => heq
    ((hlim.analyticOnNhd_finiteDimensional hf hU) x hx).differentiableAt
end TendstoLocallyUniformlyOn
