-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmGA.chartOK_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:19:04.859628+00:00
-- url     : https://prove2.me/submissions/882fed70-dc7a-4020-b09f-fd5d5a6748db

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
import Theorems.hex_f4.hex_3c.Thm_Formalism_L2_KerInert_AdmGA_OK_re
import Theorems.hex_96.hex_16.Thm_Formalism_L2_KerInert_AdmGA_chAt_succ_J
import Theorems.hex_2e.hex_74.Thm_Formalism_L2_KerInert_AdmGA_chAt_succ_Lb
import Theorems.hex_a8.hex_3e.Thm_Formalism_L2_KerInert_AdmGA_chAt_succ_y
import Theorems.hex_5d.hex_93.Thm_Formalism_BasicNotions_factNEven
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ Formalism.L2.Forms
open Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {w : D.what₂.places.Pl} {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  [Fact (D.what₂.places.resChar w).Prime] {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
  (std : ∀ v, Std (D.what₂.places.resChar w) ((D.gat u w h).P.n' v) (D.gat u w h).P.m Fl.t Fl.mm Fl.c (D.gat u w h).P.r
    (Fl.TT v) (Fl.a v) (Fl.b v) ((D.gat u w h).P.lam0 v) (Fl.w v))
  (vp : (D.gat u w h).O) (unif : Irreducible vp) (eO : ℕ)
  (eO_spec : Associated ((D.what₂.places.resChar w : ℕ) : (D.gat u w h).O) (vp ^ eO)) (dG : ℕ → ℕ)
  (dG_spec : ∀ j ≤ Fl.mm, ∀ (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    padicValNat (D.what₂.places.resChar w) (Nat.card {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}) ≤ dG j)
  (om : ∀ v, OmBasis (D.what₂.places.resChar w) ((D.gat u w h).P.n' v))
  {μ : D.what₂.Tup} {Tw : TwForms D} (I : CmpJIn Tw u μ w h Lv)
variable {Ch std vp unif eO eO_spec dG dG_spec om I}
set_option maxHeartbeats 400000
namespace Formalism.L2.KerInert.AdmGA
theorem _root_.solution (L0 : Lev0Data D u w h) (a : 𝓞 D.host.E) (hO : OrthTieAt L0) (hD : DualTieAt L0) (hA : ATieAt I L0 a)
    (hU : UnitTieAt Ch std vp unif eO eO_spec dG dG_spec om I L0) (i : ℕ) (hi : i + 1 ≤ D.R.m)
    (La : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lt (i + 1)) (hLa : ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj (i + 1)).IsLatTup La.2) :
    ChartOK (cpAt Ch std vp unif eO eO_spec dG dG_spec om I L0.A L0.J L0.Lb L0.Uloc) a (i + 1) La := by
  have hok : OK D.sp (Formalism.L2.Forms.gramN D (i + 1) hi) a
      ((I.at' i hi).st.K ((I.at' i hi).st.eC.symm La.1).1).lev.Lb _ :=
    ⟨Formalism.BasicNotions.factNEven D.R (i + 1), hO.2 i hi, hD.2 i hi, (hA.2 i hi _).1, (hA.2 i hi _).2.1, (hA.2 i hi _).2.2,
      (Classical.epsilon_spec (hU.2 i hi La hLa)).2⟩
  have key := OK_re D.sp ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm hok
  show OK D.sp (chAt Ch std vp unif eO eO_spec dG dG_spec om I L0.A L0.J L0.Lb L0.Uloc (i + 1) La).J a
    (chAt Ch std vp unif eO eO_spec dG dG_spec om I L0.A L0.J L0.Lb L0.Uloc (i + 1) La).Lb
    (chAt Ch std vp unif eO eO_spec dG dG_spec om I L0.A L0.J L0.Lb L0.Uloc (i + 1) La).y
  rw [chAt_succ_J, chAt_succ_Lb, chAt_succ_y]
  exact key
end Formalism.L2.KerInert.AdmGA
