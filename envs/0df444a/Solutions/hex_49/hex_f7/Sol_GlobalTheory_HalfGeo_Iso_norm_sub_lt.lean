-- Prove2me | solution 1 for GlobalTheory.HalfGeo.Iso.norm_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:26:08.345087+00:00
-- url     : https://prove2.me/submissions/5184429b-b94d-461e-a721-682fbd7a97be

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToOverSurjective
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_87.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateFreeOfCard
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_dd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory.HTLat GlobalTheory.ChTor
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.Iso
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HalfGeo.Iso
theorem _root_.solution {p : ℕ} [Fact p.Prime] {g : ℕ} (h k : Fin g → ↥(intO ℂ_[p])) (a : Fin g → ℂ_[p])
    (hp : ‖(p : ℂ_[p])‖ < 1) (ha : ∀ i, ‖(p : ℂ_[p]) * a i‖ ≤ 1)
    (hk : ∀ i, h i - k i ∈ Ideal.span {(p : ↥(intO ℂ_[p])) ^ 2}) :
    ‖∑ i, (h i : ℂ_[p]) * a i - ∑ i, a i * (k i : ℂ_[p])‖ < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_) hp
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hk i)
  have hc' : (h i : ℂ_[p]) - k i = (p : ℂ_[p]) ^ 2 * c := by exact_mod_cast congrArg Subtype.val hc
  have e : (h i : ℂ_[p]) * a i - a i * k i = p * (c * (p * a i)) := by linear_combination a i * hc'
  rw [e, norm_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ c.2 (norm_nonneg _) (ha i))
end GlobalTheory.HalfGeo.Iso
