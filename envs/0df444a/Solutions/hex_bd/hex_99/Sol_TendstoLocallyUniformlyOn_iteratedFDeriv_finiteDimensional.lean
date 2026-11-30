-- Prove2me | solution 1 for TendstoLocallyUniformlyOn.iteratedFDeriv_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:37:32.672957+00:00
-- url     : https://prove2.me/submissions/a7101f77-6513-4d57-a02e-3ff0ba7f8e12

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_b6.hex_c7.Thm_TendstoLocallyUniformlyOn_fderiv_finiteDimensional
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
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℂ k (f n))
      (iteratedFDeriv ℂ k g) l U := by
  induction k with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp] using
      (continuousMultilinearCurryFin0 ℂ E F).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
  | succ k ih =>
    have hd := ih.fderiv_finiteDimensional
      (hf.mono fun n hn => hn.iteratedFDeriv_of_isOpen hU k) hU
    simpa only [iteratedFDeriv_succ_eq_comp_left] using
      (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) => E) F).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hd
end TendstoLocallyUniformlyOn
