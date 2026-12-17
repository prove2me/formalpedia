-- Prove2me | solution 1 for GlobalTheory.AmpleModelPos.valR_ratio_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:31:53.143071+00:00
-- url     : https://prove2.me/submissions/bd955e60-34d6-46e9-9303-40d83b6dcb51

import Mathlib
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullWIsConj
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArithmeticNefModelOfAmple
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_00.hex_eb.Thm_GlobalTheory_ProjSpace_baseChange_app_ratioOn
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_17.hex_68.Thm_GlobalTheory_ZH_EvCrd_valR_comp
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.AmpleKaehler
open GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points
open GlobalTheory GlobalTheory.AmpleModelPos
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
omit [NumberField F]
namespace GlobalTheory.AmpleModelPos
theorem _root_.solution {n : ℕ} (x : Sp ℂ ⟶ PSpace F n) (j a : Fin (n + 1)) :
    valR (x ≫ baseChange n (algebraMap (𝓞 F) F)) (chart (𝓞 F) n j) (ratio (𝓞 F) n j a) =
      valR x (chart F n j) (ratio F n j a) := by
  rw [valR_comp, ratio, baseChange_app_ratioOn]
  have key : ∀ (U : (PSpace F n).Opens) (hU : U = chart F n j) (hi : U ≤ chart F n j),
      valR x U (ratioOn U j hi a) = valR x (chart F n j) (ratio F n j a) := by
    rintro _ rfl _
    rfl
  exact key _ (baseChange_preimage_chart n _ j) _
end GlobalTheory.AmpleModelPos
