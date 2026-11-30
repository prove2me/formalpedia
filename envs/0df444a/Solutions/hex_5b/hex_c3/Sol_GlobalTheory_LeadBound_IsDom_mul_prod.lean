-- Prove2me | solution 1 for GlobalTheory.LeadBound.IsDom.mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:08:10.69818+00:00
-- url     : https://prove2.me/submissions/a0246e42-af71-4d2a-9ef9-d1d6eb8a9820

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_84.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulProd
import Theorems.hex_06.hex_5e.Thm_GlobalTheory_LeadBound_IsDom_mul_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.LeadBound
open ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r) (g : Frame X.Ψ r → ℝ)
variable {X g}
namespace GlobalTheory.LeadBound
namespace IsDom
theorem _root_.solution {ι : Type*} (S : Finset ι) {la L : Wt X.Ψ r} {n : ℕ} {Q : Frame X.Ψ r → ℂ}
    {P : ι → Frame X.Ψ r → ℂ} (hQ : IsDom X g la n Q) (hP : ∀ i, IsDom X g L 1 (P i)) (α : ι → ℕ) :
    IsDom X g (la + (∑ i ∈ S, α i) • L) (n + ∑ i ∈ S, α i) (Q * ∏ i ∈ S, P i ^ α i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hQ
  | insert a S ha ih =>
    have h := ih.mul_pow (hP a) (α a)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, add_comm (α a), mul_comm (P a ^ α a), add_nsmul,
      ← add_assoc, ← add_assoc, ← mul_assoc]
    exact h
end IsDom
end GlobalTheory.LeadBound
