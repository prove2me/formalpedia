-- Prove2me | solution 1 for UpperTheory.Gal.Int.Div.locIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:56:01.389804+00:00
-- url     : https://prove2.me/submissions/5b95f6dd-9042-406e-afbe-fd0eda384e07

import Mathlib
import Definitions.hex_03.hex_59.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_StConj
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_64.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalCompGeneralLinearGroupMapOfFieldE
import Definitions.hex_4a.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PLocIso
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_40.hex_b2.Thm_GlobalTheory_InvTransposeCusp_isCuspidal_comp_invTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3a.hex_40.Thm_GlobalTheory_LocGL_isCuspidal_comp_generalLinearGroupMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_18.hex_2e.Thm_GlobalTheory_SplitPts_comp_eq
import Theorems.hex_a4.hex_6d.Thm_GlobalTheory_SplitPts_continuous_invT
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep Formalism.UG GlobalTheory.DefU
open UpperTheory.Gal.Int.Div
open GlobalTheory.SplitPts in
private theorem conjInvT_eq {E : Type} [Field E] [NumberField E] [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) {a : ℕ}
    (g : GL (Fin a) ((cpl w).adicCompletion E)) :
    GlobalTheory.LFun.ConjPlace.invT (cEq w) a g = invT a _ (Matrix.GeneralLinearGroup.map (conjLoc (conjE E) w) g) :=
  Units.ext (Matrix.ext fun i j => GlobalTheory.LFun.ConjPlace.invT_val _ g i j)
private theorem invT_invT {R : Type} [CommRing R] {a : ℕ} (h : GL (Fin a) R) : invT a R (invT a R h) = h := by
  apply Units.ext
  change ((invT a R h)⁻¹ : GL (Fin a) R).val.transpose = h.val
  rw [← map_inv]
  change (((h⁻¹)⁻¹ : GL (Fin a) R).val.transpose).transpose = h.val
  rw [inv_inv, Matrix.transpose_transpose]
open GlobalTheory.SplitPts in
private theorem conjInvT_symm_eq {E : Type} [Field E] [NumberField E] [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) {a : ℕ}
    (h : GL (Fin a) (w.adicCompletion E)) :
    (GlobalTheory.LFun.ConjPlace.invT (cEq w) a).symm h = invT a _ (Matrix.GeneralLinearGroup.map (psi w) h) := by
  rw [MulEquiv.symm_apply_eq, conjInvT_eq, invT_map,
    show Matrix.GeneralLinearGroup.map (conjLoc (conjE E) w) (Matrix.GeneralLinearGroup.map (psi w) h) = h from
      Units.ext (Matrix.ext fun i j => conjLoc_psi w _), invT_invT]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep Formalism.UG GlobalTheory.DefU
open UpperTheory.Gal.Int.Div
open GlobalTheory.SplitPts
namespace UpperTheory.Gal.Int.Div
theorem _root_.solution :
    LocIso := by
  intro E _ _ _ a w hw
  refine ⟨?_, ?_⟩
  · unfold locU
    rw [(over_split hw).2.1]
  let e := GlobalTheory.LFun.ConjPlace.invT (cEq w) a
  have hc1 : Continuous e := by
    have e1 : (e : GL (Fin a) ((cpl w).adicCompletion E) → GL (Fin a) (w.adicCompletion E)) =
        fun g => invT a _ (Matrix.GeneralLinearGroup.map (conjLoc (conjE E) w) g) := funext (conjInvT_eq w)
    rw [e1]
    exact (continuous_invT _).comp
      (Continuous.units_map _ (continuous_id.matrix_map (conjLoc_spec (conjE E) w).1))
  have hc2 : Continuous e.symm := by
    have e1 : (e.symm : GL (Fin a) (w.adicCompletion E) → GL (Fin a) ((cpl w).adicCompletion E)) =
        fun h => invT a _ (Matrix.GeneralLinearGroup.map (psi w) h) := funext (conjInvT_symm_eq w)
    rw [e1]
    exact (continuous_invT _).comp
      (Continuous.units_map _ (continuous_id.matrix_map (psi_spec w).1))
  refine ⟨{ e with continuous_toFun := hc1, continuous_invFun := hc2 }, fun x => ?_, fun g hg => ?_, ?_⟩
  · change e (cLoc (cpl w) x) = cLoc w x
    have h := comp_eq x w
    rw [conjInvT_eq w]
    set m := Matrix.GeneralLinearGroup.map (conjLoc (conjE E) w) (cLoc (cpl w) x) with hm
    have h' : m.val.transpose * (cLoc w x).val = 1 := h
    apply Units.ext
    change ((m⁻¹ : GL (Fin a) _).val).transpose = (cLoc w x).val
    calc ((m⁻¹ : GL (Fin a) _).val).transpose
        = ((m⁻¹ : GL (Fin a) _).val).transpose * (m.val.transpose * (cLoc w x).val) := by rw [h', Matrix.mul_one]
      _ = (m.val * (m⁻¹ : GL (Fin a) _).val).transpose * (cLoc w x).val := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (cLoc w x).val := by
          rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]
  · exact (GlobalTheory.LFun.ConjPlace.mem_iff_invT (n := a) (cEq w)
      (GlobalTheory.LFun.ConjPlace.map_mem_Ov_iff (cEq w) (conjLoc_spec (conjE E) w).2.2) g).1 hg
  · intro V _ _ σ hσ
    have h1 := GlobalTheory.LocGL.isCuspidal_comp_generalLinearGroupMap (cEq w).symm
      (conjLoc_spec (conjE E) w).1 (σ.comp (GlobalTheory.TypeTame.invTranspose a))
      (GlobalTheory.InvTransposeCusp.isCuspidal_comp_invTranspose _ a V σ hσ)
    convert h1 using 1
    refine MonoidHom.ext fun g => ?_
    change σ (e g) = σ (GlobalTheory.TypeTame.invTranspose a (Matrix.GeneralLinearGroup.map (conjLoc (conjE E) w) g))
    rw [conjInvT_eq w]
    rfl
end UpperTheory.Gal.Int.Div
