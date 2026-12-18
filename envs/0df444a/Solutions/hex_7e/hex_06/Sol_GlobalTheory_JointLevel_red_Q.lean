-- Prove2me | solution 1 for GlobalTheory.JointLevel.red_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:20:02.592569+00:00
-- url     : https://prove2.me/submissions/04b739c6-cc4c-45f3-a99c-029034beb22d

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_fb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicFormsLevelGroupEqTwistLevel
import Definitions.hex_c0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePlaceLevelPlacesDistinctUnderlying
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitTwistPlaceOverProductCharacterRamifie
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_72.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwist
import Theorems.hex_c5.hex_60.Thm_GlobalTheory_JointLevel_natCast_mem_of_over
import Theorems.hex_64.hex_6d.Thm_P2M_GlobalTheory_JointLevel_red_one__d54575413b73
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_7d.hex_41.Thm_GlobalTheory_OffBad_splitPlace_of_isSplitPl
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b0.hex_d9.Thm_ReciprocityTheory_Aut_SplitPlace_w_under
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
open GlobalTheory GlobalTheory.JointLevel
open scoped TensorProduct
open Formalism.IndefR Formalism.BasicNotions.TH GlobalTheory.MtRead GlobalTheory.MtLev
open Formalism.L2.DIV (redFn rTup levFn kP blockTri blk2 blkOf dBlk upperLeftBlock ext1 G0 Pl)
variable {D : D7}
variable {iso : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk), ZMod (D.host.g kv.1) ≃+* kP (NX.pG D kv)}
  {Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host} {f : Formalism.IndefR.NX.U D.nd → ℂ}
  {V : HSp D} {hF : D.host.F = maximalRealSubfield D.host.E} {P : principalLevelFrame.RowPsi V D.R.nV}
namespace GlobalTheory.JointLevel
theorem _root_.solution (hP : IdFrame hF P) {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} (hL : UniDat iso Pq f L) {s : SplitPlace D.host.E}
    {kv : Σ kk : Fin 2, D.nd.PlG kk} (hs : s.w = NX.pG D kv) {κ : GAf D.host.E D.R.nV} (hU : κ ∈ Umax D.host.E D.R.nV)
    (h : TrivOutside {s.v} κ) : ∀ PP ∈ L.Q, redFn 1 PP (Lev.finE V (P.ψ κ)) = 1 := by
  intro PP hPP
  obtain ⟨-, -, -, hQ, -⟩ := hL
  obtain ⟨-, h2, h3⟩ := hQ PP hPP
  refine red_one' hP hU h (GlobalTheory.OffBad.splitPlace_of_isSplitPl D _ h2) fun ho => h3 kv.1 ?_
  exact natCast_mem_of_over (PP := s.w) s.w_under ho (hs ▸ D.naut.plGw_over kv.1 kv.2)
end GlobalTheory.JointLevel
