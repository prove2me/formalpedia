-- Prove2me | solution 1 for DirichletTransform.tendstoLocallyUniformlyOn_regCarlsonSPartialSum_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:38:15.857556+00:00
-- url     : https://prove2.me/submissions/9f71872c-569a-4851-937c-c1c5dfd34dcd

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
public import Theorems.hex_0c.hex_d5.Thm_DirichletTransform_hasSumLocallyUniformlyOn_regCarlsonSSeries_joint

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution :
    TendstoLocallyUniformlyOn (fun N (q : Sum ι ι → ℂ) =>
      regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i)))
      (fun q => regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i)))
      Filter.atTop Set.univ :=
  hasSumLocallyUniformlyOn_regCarlsonSSeries_joint.tendstoLocallyUniformlyOn_finsetRange
end DirichletTransform
