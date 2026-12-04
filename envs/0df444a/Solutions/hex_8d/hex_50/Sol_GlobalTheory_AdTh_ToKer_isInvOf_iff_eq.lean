-- Prove2me | solution 1 for GlobalTheory.AdTh.ToKer.isInvOf_iff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:45.852416+00:00
-- url     : https://prove2.me/submissions/2a074ede-4751-4f3c-83ba-b7e8a7b9f4fa

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemImageConjugate
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_45.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumTheta
import Theorems.hex_39.hex_6d.Thm_GlobalTheory_AdTh_ToKer_blockPerm_lt
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_AdTh_ToKer_isInvOf_iff
import Theorems.hex_2d.hex_d3.Thm_GlobalTheory_AdTh_ToKer_isB
import Theorems.hex_4c.hex_d1.Thm_GlobalTheory_IsSiegel_isUnit_det
import Theorems.hex_c3.hex_0a.Thm_GlobalTheory_Ker_ONBasis_isUnit_det
import Theorems.hex_4a.hex_6f.Thm_GlobalTheory_Ker_ONBasis_sgnM_sq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.ToKer
open GlobalTheory.Ker.ConjDatum
variable {D : D7} {V W : HSp D} {X : Data D.host.E W.rank}
variable (t : D.what₂.Tau ≃ X.Ψ) (ht : ∀ ρ, (t ρ).1 = tauE D ρ)
include ht
variable (C : GlobalTheory.Ker.Ctx V W) (hM : IsMod W rfl X) (hq : X.p0 + C.X.p0 = W.rank)
  {x : Frame X.Ψ W.rank} (hx : IsONFr X x) {B : C.Bas}
  (hB : ∀ ρ, B ρ = (mat x (t ρ)).submatrix id (blockPerm hq))
include hM hx hB
namespace GlobalTheory.AdTh.ToKer
theorem _root_.solution (s : C.Bas) : IsInvOf W rfl X x s ↔ s = C.sB B := by
  rw [isInvOf_iff t ht, funext_iff]
  refine forall_congr' fun ρ => ?_
  have hu := GlobalTheory.Ker.ONBasis.isUnit_det (GlobalTheory.Ker.ONBasis.sgnM_sq C.X) (isB t ht C hM hq hx hB ρ)
  have h2 : (sgnM X).submatrix (blockPerm hq) (blockPerm hq) = -sgnM C.X := sg_submatrix _ (blockPerm_lt hq)
  have h3 : B ρ * sgnM C.X = (-(mat x (t ρ) * sgnM X)).submatrix id (blockPerm hq) := by
    rw [← neg_neg (sgnM C.X), ← h2, hB, Matrix.mul_neg, submatrix_mul_equiv]
    rfl
  have h4 : s ρ * B ρ = (s ρ * mat x (t ρ)).submatrix id (blockPerm hq) := by
    rw [hB]
    rfl
  have h5 : s ρ = C.sB B ρ ↔ s ρ * B ρ = B ρ * sgnM C.X := by
    unfold GlobalTheory.Ker.Ctx.sB
    constructor
    · intro h
      rw [h, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
    · intro h
      rw [← h, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  rw [h5, h3, h4]
  constructor
  · intro h
    rw [h]
  · intro h
    ext a i
    obtain ⟨j, rfl⟩ := (blockPerm hq).surjective i
    exact congrFun (congrFun h a) j
end GlobalTheory.AdTh.ToKer
