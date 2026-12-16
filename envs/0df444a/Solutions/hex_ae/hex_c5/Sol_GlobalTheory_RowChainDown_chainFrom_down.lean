-- Prove2me | solution 1 for GlobalTheory.RowChainDown.chainFrom_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:36:33.359474+00:00
-- url     : https://prove2.me/submissions/a25b7201-72dc-4de2-a348-ab6ddab82fc8

import Mathlib
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainDownEqLiftAlongPath
import Theorems.hex_71.hex_3c.Thm_GlobalTheory_RowChainDown_lowLift_two
import Theorems.hex_7b.hex_fc.Thm_GlobalTheory_RowChainDown_castLift
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowChainDown
open GlobalTheory.FunObj GlobalTheory.RowChain
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (Wl : G.Weil) (M : GlobalTheory.FunObj.Vol G)
variable {G} (t : T) (i : ℕ)
variable {t M}
namespace GlobalTheory.RowChainDown
theorem _root_.solution (hM : M.Is t) (d : PureT G (downPath t D.R.m D.R.m)) (F : Fn G (.grid D.R.m D.R.m)) :
    ∀ σ j (hj : j + 2 * σ + 2 = D.R.m) (vN : GlobalTheory.Unf.VolN (besDecAt G j σ hj)),
      lowLift Wl M t D.R.m (getD t D.R.m D.R.m d) D.R.m le_rfl F = lowLift Wl M t D.R.m (getD t D.R.m D.R.m d) j (by omega)
        ((chainFrom G Wl t hM σ j hj vN).down (dataFrom G Wl t hM d σ j hj vN) F)
  | 0, j, hj, vN => by
    rw [lowLift_two Wl M t _ _ j D.R.m le_rfl (by omega) F,
      ← castLift Wl M t j D.R.m (by omega) (getD t D.R.m D.R.m d (j + 1) (by omega)) F]
    rfl
  | σ + 1, j, hj, vN =>
    (solution hM d F σ (j + 1 + 1) (by omega) _).trans
      ((lowLift_two Wl M t D.R.m (getD t D.R.m D.R.m d) j (j + 1 + 1) (by omega) rfl _).trans rfl)
end GlobalTheory.RowChainDown
