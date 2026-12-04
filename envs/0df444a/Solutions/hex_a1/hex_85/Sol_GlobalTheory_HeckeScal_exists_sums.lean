-- Prove2me | solution 1 for GlobalTheory.HeckeScal.exists_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:50:33.439179+00:00
-- url     : https://prove2.me/submissions/7023c32d-e5f2-4ade-9ad3-3ad49b0a3877

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_48.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKernelOfGeometricFibresReducedBaseStatement
import Definitions.hex_d7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBaseStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRigidifiedThetaIsoBaseChangeStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChangeStatement
import Definitions.hex_22.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMapStatement
import Definitions.hex_eb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMapStatement
import Definitions.hex_bf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
import Definitions.hex_49.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValuesStatement
import Definitions.hex_c3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValueStatement
import Definitions.hex_35.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PullConstantToPointEqRingImageStatement
import Definitions.hex_a9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamily
import Theorems.hex_a8.hex_c2.Thm_GlobalTheory_BoxTheta_act_val
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_ThetaTrace_act_val
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ThetaTrace_exists_isActOf
import Theorems.hex_7e.hex_fd.Thm_GlobalTheory_ThetaTrace_exists_isCarried
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_ThetaTrace_exists_isDescLift
import Theorems.hex_bc.hex_06.Thm_GlobalTheory_ThetaTrace_sv_sum
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeScal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.HeckeScal
theorem _root_.solution {T : Type} [CommRing T] {x x' : Sp T ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {p n : ℕ}
    {σ : Fin n → (Over.mk x ⟶ Xo.univ.t.G)} {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ ((p : ℤ) ^ 2))}
    (hβ : β.IsGen) (hσ : ∀ j, σ j ∈ transKer Xo.univ.t.G Ψ)
    (s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk x))) (s₀ : LB.Sec (PPx x')) :
    ∃ t t₀ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk x)),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
        sv Xo.univ.t.G Xo.univ.t.PP t r z J = (val β r z J).val *
          ∑ j, ((val β (r ≫ (translT Xo.univ.t.G (σ j)).left) z J)⁻¹).val *
            sv Xo.univ.t.G Xo.univ.t.PP s₁ (r ≫ (translT Xo.univ.t.G (σ j)).left) z J ∧
        sv Xo.univ.t.G Xo.univ.t.PP t₀ r z J =
          sv Xo.univ.t.G Xo.univ.t.PP s₀ (r ≫ Ψ) z J * (val β r z J).val := by
  obtain ⟨t₀, ht₀⟩ := exists_isCarried (A := Xo.univ.t.G) (L := Xo.univ.t.PP) hβ s₀
  choose U hc hU using fun j => exists_isDescLift (L := Xo.univ.t.PP) hβ (hσ j)
  choose F hF using fun j => exists_isActOf (U j) s₁
  let t : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk x)) :=
    SecM.toSec Xo.univ.t.G (∑ j, SecM.ofSec Xo.univ.t.G (F j))
  have ht : ∀ i, t.f i = ∑ j, (F j).f i := fun i => by
    show (∑ j, SecM.ofSec Xo.univ.t.G (F j) : SecM _ _ _ _).1 i = _
    rw [Submodule.coe_sum, Finset.sum_apply]; rfl
  refine ⟨t, t₀, fun Z r z J hJ => ⟨?_, ht₀.val r z hJ⟩⟩
  rw [sv_sum ht r z hJ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [act_val (hF j) r z hJ, (hU j).val r z hJ, hc j, Units.val_mul]
  ring
end GlobalTheory.HeckeScal
