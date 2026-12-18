-- Prove2me | solution 1 for GlobalTheory.GSep.ClassSumFun.sumI_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:24:38.003674+00:00
-- url     : https://prove2.me/submissions/caa8ed03-e75f-4912-a34d-3fe24261d38f

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_41.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTranslateEqTwistedSumsStatement
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_f2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassSumFunctionsThetaMembers
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_59.hex_83.Thm_GlobalTheory_ConeSq_add_mem
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.ClassSumFun
variable {R : Type} [CommRing R] {I : Ideal R} {E Ix : Type} [AddCommGroup E] [Module R E]
namespace GlobalTheory.GSep.ClassSumFun
theorem _root_.solution {x y : Ix → E} {s t : E} (hx : SumI I x s) (hy : SumI I y t) :
    SumI I (fun i => x i + y i) (s + t) := by
  obtain ⟨N₁, f₁, hs₁, hx₁, h₁⟩ := hx
  obtain ⟨N₂, f₂, hs₂, hx₂, h₂⟩ := hy
  refine ⟨N₁ ⊔ N₂, f₁.sup f₂, Submodule.add_mem_sup hs₁ hs₂, fun i => Submodule.add_mem_sup (hx₁ i) (hx₂ i),
    fun n => ?_⟩
  obtain ⟨S₁, hS₁⟩ := h₁ n
  obtain ⟨S₂, hS₂⟩ := h₂ n
  classical
  refine ⟨S₁ ∪ S₂, fun T hT => ?_⟩
  have e : s + t - ∑ i ∈ T, (x i + y i) = (s - ∑ i ∈ T, x i) + (t - ∑ i ∈ T, y i) := by
    rw [Finset.sum_add_distrib]; abel
  rw [e]
  exact Submodule.add_mem _
    (Submodule.smul_mono le_rfl le_sup_left (hS₁ T (Finset.union_subset_left hT)))
    (Submodule.smul_mono le_rfl le_sup_right (hS₂ T (Finset.union_subset_right hT)))
end GlobalTheory.GSep.ClassSumFun
