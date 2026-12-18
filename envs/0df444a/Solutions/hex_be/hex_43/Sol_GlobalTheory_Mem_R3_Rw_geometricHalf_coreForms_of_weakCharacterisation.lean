-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.geometricHalf_coreForms_of_weakCharacterisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:15:32.906929+00:00
-- url     : https://prove2.me/submissions/648d22a3-4ff8-4257-98cc-ee1e93627bd9

import Mathlib
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Forms
import Definitions.hex_c3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricHalfCoreFormsUniformisationIntegral
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_b2.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PbEqOfPins
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_3b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricHalfCoreFormsOfWeakCharacterisation
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_93.hex_43.Thm_Formalism_IndefR_Links_RealDat_chain_of_weak
import Theorems.hex_5f.hex_f3.Thm_Formalism_IndefR_Links_RealDat_thP_of_weak
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_be.hex_83.Thm_GlobalTheory_CanonGaugeAssembly_Cob_chain
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_GLq_LabelModel_chain
import Theorems.hex_8c.hex_4a.Thm_GlobalTheory_HolDict_Chart_chain
import Theorems.hex_e9.hex_b4.Thm_GlobalTheory_PinsFixHalf_pb_eq_of_pins
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_4a.hex_91.Thm_GlobalTheory_RealGeoIn_inGeo_and_lUnif_and_lIntegral
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_SS_Dil_chain
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_TiedUnif_EquivConstExist_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj Formalism.IndefR.FWT
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.RealGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
namespace GlobalTheory.Mem.R3.Rw
theorem _root_.solution (hP : GlobalTheory.Published.CuspRapidDecay) {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type}
    {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} {C : CoreJ D} [Algebra C.Q.c.F D.what₂.LL] (R : RealDat3 D A3 C.Q.c.F)
    (F : Face3 D A3) (hch : R.WeakCharacterisation F) (hEx : R.toRealDat.ExAt) (hn : 8 * D.R.f * D.R.r + 4 ≤ D.R.nV) {ph : Fin D.R.m → ℂ}
    (geo : GeoHalf C R.toRealDat ph) : InGeo geo := by
  have hC : PreChar R.toRealDat :=
    ⟨hch.base.lev, hch.base.grp.red_R, hch.base.grp.red_L, hch.base.grp.record, hch.base.fam, hch.base.models,
      RealDat.chain_of_weak hch.base.chain hEx, RealDat.thP_of_weak hch.base.thP hEx⟩
  have hp : C.pb = R.toRealDat.C.P.pb :=
    GlobalTheory.PinsFixHalf.pb_eq_of_pins C R.toRealDat geo.κ geo.v₀ geo.O hC.lev geo.fw.laws geo.pins
  exact (GlobalTheory.RealGeoIn.inGeo_and_lUnif_and_lIntegral hP _ _ _ _ _ C R.toRealDat _ geo hC hch.base.grp.chiW hp hn).1
end GlobalTheory.Mem.R3.Rw
