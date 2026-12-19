-- Prove2me | solution 1 for GlobalTheory.Mem.R3.TwistedScalarIndependence.inGeo_new
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:35:51.265979+00:00
-- url     : https://prove2.me/submissions/52fce4df-1e32-4c3e-b158-ada14ea9b156

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_69.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwArgs
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Definitions.hex_ff.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReFaceZeroPartConventionsChosenAgainStatement
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionCompatibleAtReadIdentificationsStatement
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_8a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnParamsInstanceData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_c7.hex_0e.Thm_Formalism_IndefR_FWT_FWTie_dimMatch
import Theorems.hex_c4.hex_26.Thm_Formalism_IndefR_FWT_FWTie_jEvExists
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b9.hex_55.Thm_GlobalTheory_EvalAtUnitVector_evInj
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.TwistedScalarIndependence
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.TwistedScalarIndependence
theorem _root_.solution {C : Formalism.L2.Pj.CoreJ D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat3 D A3 C.Q.c.F} (lam : type_of% R.lam3)
    (err : type_of% R.err0) {g : GlobalTheory.RealGeo.GeoHalf C R.toRealDat fun _ => 1} (h : GlobalTheory.RealGeo.InGeo g) :
    GlobalTheory.RealGeo.InGeo (newGeo lam err g) :=
  ⟨h.jEvExists, h.jEvBar, h.evInj, h.jUnif, h.geoAct, h.latFull, h.dimMatch⟩
end GlobalTheory.Mem.R3.TwistedScalarIndependence
