-- Prove2me | solution 1 for TendstoLocallyUniformlyOn.fderiv_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:16.642567+00:00
-- url     : https://prove2.me/submissions/8b6013d6-6b74-4f2c-aed0-26e04d0e5b30

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f2.hex_07.Thm_SeveralComplexVariables_fderiv_eq_sum_partialDeriv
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
namespace TendstoLocallyUniformlyOn
theorem _root_.solution
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) l U := by
  let L (i : ι) : F →L[ℂ] ((ι → ℂ) →L[ℂ] F) :=
    ContinuousLinearMap.smulRightL ℂ (ι → ℂ) F (ContinuousLinearMap.proj i)
  have hi (i : ι) := (L i).uniformContinuous.comp_tendstoLocallyUniformlyOn
    (hlim.partialDeriv hf hU i)
  have hs (s : Finset ι) : TendstoLocallyUniformlyOn
      (fun n z => ∑ i ∈ s, L i (SeveralComplexVariables.partialDeriv i (f n) z))
      (fun z => ∑ i ∈ s, L i (SeveralComplexVariables.partialDeriv i g z)) l U := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (tendsto_const_nhds.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn
    | @insert i s his ih =>
      simpa only [Finset.sum_insert his, Function.comp_def] using (hi i).fun_add ih
  have heq {a : (ι → ℂ) → F} {z : ι → ℂ} (ha : DifferentiableAt ℂ a z) :
      (∑ i, L i (SeveralComplexVariables.partialDeriv i a z)) = fderiv ℂ a z := by
    ext v
    simpa [L] using (SeveralComplexVariables.fderiv_eq_sum_partialDeriv ha v).symm
  have h := (hs Finset.univ).congr_inseparable (hf.mono fun n hn z hz =>
    Inseparable.of_eq (heq (hn z hz).differentiableAt))
  exact h.congr_right fun z hz => heq ((hlim.analyticOnNhd_pi hf hU) z hz).differentiableAt
end TendstoLocallyUniformlyOn
