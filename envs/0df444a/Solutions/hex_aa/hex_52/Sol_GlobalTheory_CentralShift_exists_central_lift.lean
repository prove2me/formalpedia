-- Prove2me | solution 1 for GlobalTheory.CentralShift.exists_central_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:51.525831+00:00
-- url     : https://prove2.me/submissions/a5553a2d-aad0-45e2-8f20-234c77d2429e

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_7c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveOfIndep
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
import Theorems.hex_d6.hex_31.Thm_GlobalTheory_CentralShift_scal_mem
import Theorems.hex_7b.hex_0b.Thm_GlobalTheory_CentralShift_map_smul_one
import Theorems.hex_f6.hex_c2.Thm_GlobalTheory_CentralShift_smul_one_comm
import Theorems.hex_03.hex_0b.Thm_GlobalTheory_CentralShift_smul_one_supp
import Theorems.hex_f1.hex_14.Thm_GlobalTheory_CentralShift_blockTri_of_scalar
import Theorems.hex_2c.hex_5c.Thm_GlobalTheory_CentralShift_blockRestriction_of_scalar_eq_scalar
import Theorems.hex_4e.hex_76.Thm_GlobalTheory_CentralShift_scalar_of_center
import Theorems.hex_1f.hex_4a.Thm_GlobalTheory_CentralShift_scalar_mem_St
import Theorems.hex_5f.hex_8c.Thm_GlobalTheory_CentralShift_finSw_cA_int
import Theorems.hex_e7.hex_69.Thm_GlobalTheory_CentralShift_exists_norm_one
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_IdemSupport_mem_GfC_of_suppF
import Theorems.hex_47.hex_74.Thm_GlobalTheory_IdemSupport_mt_inj
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_36.hex_c4.Thm_GlobalTheory_LevSplit_finE_val
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_PlaceDatum_infPart_idemSum
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CentralShift
open GlobalTheory.LevSplit
variable {D : D7}
namespace GlobalTheory.CentralShift
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
    {e : Formalism.L2.Theta.AE D} (he : IsIdemSum e L.Pg) {g : G0 L.Pg L.r} (hg : ∀ x, x * g = g * x) :
    ∃ ζ ∈ Subgroup.center (GA D V), SuppAt e V ζ ∧ Lev.IsLevelLift V β L g ζ := by
  choose c hc using scalar_of_center hg
  obtain ⟨u, u1, u2, hu, u3⟩ := exists_norm_one he c
  obtain ⟨ζ, hζ⟩ : ∃ ζ : GA D V, mt V ζ = u • (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Theta.AE D)) :=
    ⟨⟨scal V.rank u1, scal_mem _ _ u1⟩, rfl⟩
  have hs : SuppAt e V ζ := fun i j => by
    rw [hζ]
    exact smul_one_supp u2 i j
  have h0 := GlobalTheory.PlaceDatum.infPart_idemSum he
  have hf : ζ ∈ GfC V := GlobalTheory.IdemSupport.mem_GfC_of_suppF V (f := e + cA D e)
    (by rw [RingHom.map_add, h0, GlobalTheory.PlaceDatum.infPart_cA h0, add_zero]) hs
  have huv : (⟨finSw D u, hu⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) * ⟨finSw D (cA D u), finSw_cA_int u hu⟩ = 1 :=
    Subtype.ext (((finSw D).map_mul _ _).symm.trans ((congrArg (finSw D) u1).trans (finSw D).map_one))
  have hx : (Lev.finE V ζ).1 = finSw D u • (1 : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) := by
    rw [finE_val, hζ]
    exact map_smul_one _ _
  obtain ⟨hS, hr⟩ := scalar_mem_St β huv hx
  refine ⟨ζ, Subgroup.mem_center_iff.2 fun y => GlobalTheory.IdemSupport.mt_inj V ?_, hs, hf,
    mem_parLev.2 ⟨finE_mem_UA V _, hS, fun P _ => blockTri_of_scalar _ (hr P), fun P _ => blockTri_of_scalar _ (hr P)⟩,
    funext fun P => blockRestriction_of_scalar_eq_scalar L.hr (hr P.1) ?_⟩
  · rw [GlobalTheory.IdemSupport.mt_mul, GlobalTheory.IdemSupport.mt_mul, hζ]
    exact smul_one_comm _ _
  · rw [u3 P]
    exact hc P
end GlobalTheory.CentralShift
