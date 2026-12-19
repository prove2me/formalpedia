-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.commute_center_rt_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T03:05:48.339481+00:00
-- url     : https://prove2.me/submissions/b33066a0-a3f1-4556-89ed-a00df5ca08e6

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ZSpec
import Definitions.hex_e3.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_HkApply
import Definitions.hex_98.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandOps
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_DatBasics
import Definitions.hex_47.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompBound
import Definitions.hex_43.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompShift
import Definitions.hex_8c.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompCap
import Definitions.hex_71.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompHecke
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CommuteCenterRtInfGL
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_CapAdInv_cap_commute_rt_infGL
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_b8.hex_ac.Thm_UpperTheory_V_Cm_center_UC
import Theorems.hex_19.hex_29.Thm_UpperTheory_V_Cm_uC_capC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep PositivityTheory.Rg.Fx UpperTheory.V.Cm GroundTheory.Automorphic
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} {S : Set (Pl E)}
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution {u : UC E n} (hu : u ∈ Subalgebra.center ℂ (UC E n)) (y : GL (Fin n) (Cinf E)) :
    Commute (uC E n u) (rt E n (infGL E n y)) := by
  rw [center_UC] at hu
  refine Algebra.adjoin_induction (p := fun x _ => Commute (uC E n x) (rt E n (infGL E n y))) ?_
    (fun r => by rw [AlgHom.commutes]; exact Algebra.commutes r _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact hx.add_left hy)
    (fun _ _ _ _ hx hy => by rw [map_mul]; exact hx.mul_left hy) hu
  rintro _ ⟨τ, u, rfl⟩
  rw [uC_capC]
  exact GlobalTheory.CapAdInv.cap_commute_rt_infGL E n τ u _
end UpperTheory.ConvolutionTheory.BW
