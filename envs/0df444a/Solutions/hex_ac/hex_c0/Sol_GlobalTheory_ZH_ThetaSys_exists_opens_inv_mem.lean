-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.exists_opens_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:16.321702+00:00
-- url     : https://prove2.me/submissions/bd8cc852-41ea-48d5-80d0-5b39903860a0

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_94.hex_51.Thm_GlobalTheory_ZH_ThetaSys_finite_FF
import Theorems.hex_33.hex_36.Thm_GlobalTheory_ZH_RatModel_O_genericPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution (M : RatModel o Ω) : ∃ U : M.Z.Opens, (U : Set M.Z).Nonempty ∧
    (∀ x, (S.th x)⁻¹ ∈ M.ringOn U) ∧ ∀ T c k, (S.FF T c k)⁻¹ ∈ M.ringOn U := by
  have hfin := (Set.finite_range S.th).union S.finite_FF
  refine ⟨⟨_, hfin.isOpen_biInter fun x _ => M.isOpen_setOf_mem_O x⁻¹⟩, ⟨genericPoint M.Z, ?_⟩,
    fun x => RatModel.mem_ringOn.2 fun z hz => Set.mem_iInter₂.1 hz _ (Or.inl ⟨x, rfl⟩),
    fun T c k => RatModel.mem_ringOn.2 fun z hz => Set.mem_iInter₂.1 hz _ (Or.inr ⟨T, c, k, rfl⟩)⟩
  exact Set.mem_iInter₂.2 fun x _ => M.O_genericPoint.ge Algebra.mem_top
end GlobalTheory.ZH.ThetaSys
