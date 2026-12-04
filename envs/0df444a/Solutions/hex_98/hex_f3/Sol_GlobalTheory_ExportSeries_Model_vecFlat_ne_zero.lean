-- Prove2me | solution 1 for GlobalTheory.ExportSeries.Model.vecFlat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:11.753649+00:00
-- url     : https://prove2.me/submissions/830f0449-d04f-4698-8682-dddd06ae5a4e

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhat
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Theorems.hex_c4.hex_96.Thm_GlobalTheory_ExportSeries_Model_int_adj_of_int
import Theorems.hex_c7.hex_b5.Thm_GlobalTheory_ExportSeries_Model_vac_ne_zero
import Theorems.hex_7b.hex_11.Thm_GlobalTheory_ExportSeries_Model_omegaG_empty
import Theorems.hex_4a.hex_d2.Thm_GlobalTheory_ExportSeries_Model_flat_rectOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_a1.hex_44.Thm_GlobalTheory_AdjDatumNe_idemSum_res
import Theorems.hex_7d.hex_2a.Thm_GlobalTheory_AdjDatumNe_isIntM_smul_rectOne
import Theorems.hex_5a.hex_a1.Thm_GlobalTheory_AdjDatumNe_redM_smul_rectOne
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_AdjDatumNe_toEAf_surjective
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_0a.hex_55.Thm_GlobalTheory_ExportSeries_Frame_isPlaceModel_placeMap
import Theorems.hex_1a.hex_9b.Thm_GlobalTheory_ExportSeries_Frame_isSBHalf_datumFn
import Theorems.hex_53.hex_78.Thm_GlobalTheory_ExportSeries_PlacesOK_isOrthSum
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_d4.hex_20.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemSum
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_aa.hex_77.Thm_GlobalTheory_PlaceModelInj_placeModel_ne_zero
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_7d.hex_05.Thm_GlobalTheory_UnRep_Compare_RepStatement_mono
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_VolHeckeCompare_infPart_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct ComplexOrder
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
open GlobalTheory.AdelicLatMove GlobalTheory.PlaceVec GlobalTheory.AdjDatumNe
namespace GlobalTheory.ExportSeries.Model
theorem _root_.solution {B : Base S T} (hB : B.Good) (hG : B.G = TypeDat.empty D T.rank) (ψ : Twist D Circle)
    (hQ : B.admitted ψ.Q) : B.vecFlat ψ ≠ 0 := by
  classical
  have hF := hB.frame
  have hP := hQ.1
  have hω : ∀ y y', (∀ PP ∈ B.de.Q ∪ ψ.Q, y PP = y' PP) →
      B.locFn ψ.Q (fun PP => flat (ψ.resC PP.1)) y = B.locFn ψ.Q (fun PP => flat (ψ.resC PP.1)) y' := fun y y' hy => by
    unfold Base.locFn
    rw [Finset.prod_congr rfl fun PP hPP => by rw [hy PP (Finset.mem_union_left _ hPP)],
      Finset.prod_congr (s₁ := Finset.univ) rfl fun PP _ => by rw [hy PP.1 (Finset.mem_union_right _ PP.2)]]
  refine GlobalTheory.PlaceModelInj.placeModel_ne_zero D _ S T _ _ _ _ _ _ hF.vac.1 hF.sdS hF.sdT hP.isOrthSum.1.idem hP.isOrthSum.2
    hP.isOrthSum.1.infPart_eq (Frame.isPlaceModel_placeMap hF hP) (vac_ne_zero hF) (Frame.isSBHalf_datumFn hF hP hω) ?_
  obtain ⟨P, -, h2, hS⟩ := hP.split
  have he := (hS.mono h2).isIdemSum
  obtain ⟨hi, hres⟩ := idemSum_res he
  have h0 : halfIdem B.G.Pg (B.de.Q ∪ ψ.Q) = idem (B.de.Q ∪ ψ.Q) := by
    rw [hG]
    change cA D (idem ∅) + _ = _
    rw [idem_empty, RingHom.map_zero, zero_add]
  have hee := hP.isOrthSum.1.idem
  rw [h0] at hee
  choose N hN using fun (i : Fin T.rank) (j : Fin S.rank) =>
    toEAf_surjective ((B.F.βT.val * rectOne (EAf D) T.rank S.rank * (B.F.βS⁻¹).val) i j)
  let x : WO S T := Matrix.of fun i j => idem (B.de.Q ∪ ψ.Q) * N i j
  have hx : IsHalf (halfIdem B.G.Pg (B.de.Q ∪ ψ.Q)) x := fun i j => by
    rw [h0]
    exact (mul_assoc _ _ (N i j)).symm.trans (congrArg (· * N i j) hee)
  have e : frMapO S T B.F.βS B.F.βT x = toEAf D (idem (B.de.Q ∪ ψ.Q)) • rectOne (EAf D) T.rank S.rank := by
    have : x.map (toEAf D) = toEAf D (idem (B.de.Q ∪ ψ.Q)) •
        (B.F.βT.val * rectOne (EAf D) T.rank S.rank * (B.F.βS⁻¹).val) := Matrix.ext fun i j => by
      change toEAf D (_ * _) = _ * _
      rw [RingHom.map_mul, hN]
    unfold frMapO
    rw [this, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have i1 : IsIntM (frMapO S T B.F.βS B.F.βT x) := e ▸ isIntM_smul_rectOne hi _ _
  intro hz
  have := congrFun hz x
  rw [Frame.datumFn, if_pos ⟨hx, int_adj_of_int hF i1⟩, if_pos ⟨hx, i1⟩, hG, omegaG_empty, one_mul, e, Base.locFn,
    Finset.prod_eq_one fun PP hPP => by
      rw [redM_smul_rectOne hi PP (hres PP (Finset.mem_union_left _ hPP)), flat_rectOne B.hr],
    Finset.prod_eq_one fun PP _ => by
      rw [redM_smul_rectOne hi PP.1 (hres PP.1 (Finset.mem_union_right _ PP.2)), flat_rectOne B.hr], mul_one] at this
  exact one_ne_zero this
end GlobalTheory.ExportSeries.Model
