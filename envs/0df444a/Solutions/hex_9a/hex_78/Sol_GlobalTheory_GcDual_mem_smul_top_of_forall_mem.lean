-- Prove2me | solution 1 for GlobalTheory.GcDual.mem_smul_top_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:10:31.251554+00:00
-- url     : https://prove2.me/submissions/eab9b090-6269-4e34-a9bc-310648a83541

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieBasisCoeffsOfDerivationAffineOpen
import Definitions.hex_6f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFieldCoefficientsOfLinearVectorFi
import Definitions.hex_dd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieBasisDualPointsOfTangentModuleBasis
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualOneFormsInvariantFieldsAffineOpen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_3a.Thm_GlobalTheory_ConeSq_sum_mem
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.GcDual
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.GcDual
theorem _root_.solution (I : Ideal A) (x : Fin n → A) (hx : ∀ b, x b ∈ I) :
    x ∈ I • (⊤ : Submodule A (Fin n → A)) := by
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun b _ => ?_
  have : Pi.single b (x b) = x b • (Pi.single b 1 : Fin n → A) := by
    rw [← Pi.single_smul, smul_eq_mul, _root_.mul_one]
  rw [this]
  exact Submodule.smul_mem_smul (hx b) trivial
end GlobalTheory.GcDual
