-- Prove2me | solution 1 for GlobalTheory.LeviModulus.CharVec.absE_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:25:01.139408+00:00
-- url     : https://prove2.me/submissions/86e5afc0-bed0-40f4-b225-28dc129d726f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingLinearEquivUnit
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.CharVec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LeviModulus.CharVec
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : J.det ≠ 0) (g : UA σ J) :
    absE F E (Matrix.GeneralLinearGroup.det g.1) = 1 := by
  have hm : (g.1 : Matrix (Fin n) (Fin n) (AE F E))ᵀ * incM F J * (g.1 : Matrix (Fin n) (Fin n) (AE F E)).map (cA σ) =
      incM F J := g.2
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hmap : ((g.1 : Matrix (Fin n) (Fin n) (AE F E)).map (cA σ)).det = cA σ (g.1 : Matrix (Fin n) (Fin n) (AE F E)).det :=
    (RingHom.map_det (cA σ).toRingHom _).symm
  have hJu : IsUnit (incM F J).det := by
    rw [show incM F J = (inclR (F := F) (AF F) : E →+* AE F E).mapMatrix J from rfl, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.2 hJ).map _
  rw [hmap] at hd
  set dg := (g.1 : Matrix (Fin n) (Fin n) (AE F E)).det
  have key : cA σ dg * dg = 1 := by
    have e2 : cA σ dg * dg * (incM F J).det = 1 * (incM F J).det := by
      rw [one_mul]; nth_rewrite 2 [← hd]; ring
    exact hJu.mul_right_cancel e2
  have hu : GlobalTheory.Doubling.conjUnit σ (Matrix.GeneralLinearGroup.det g.1) * Matrix.GeneralLinearGroup.det g.1 = 1 := by
    ext
    exact key
  have h2 := congrArg (absE F E) hu
  rw [map_mul, GlobalTheory.Doubling.absE_conjUnit, map_one, ← sq] at h2
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h2
end GlobalTheory.LeviModulus.CharVec
