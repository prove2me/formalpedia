-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerMove.Io.coefFam_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:28:22.633762+00:00
-- url     : https://prove2.me/submissions/cd2cb9d0-23a4-4410-af44-3d7425ca1ffa

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimesOfLifts
import Definitions.hex_c1.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesAdelicDataResizedEq
import Definitions.hex_81.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientMapExtensionOverEnlargedBase
import Definitions.hex_59.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteFamilyCoefficientMapsMulRootOfUnity
import Definitions.hex_a7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientMapEnlargedBaseEqComplexMultiple
import Definitions.hex_ba.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientMapsAgreeRootOfUnityEnlarged
import Definitions.hex_20.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFockPolynomialsAgree
import Theorems.hex_87.hex_44.Thm_Formalism_DivisionValues_ValuationRepresentative_gramR_eq
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_DatumLaw_ranks
import Theorems.hex_78.hex_02.Thm_GlobalTheory_GoodCharsCompare_exists_unit_of_pow
import Theorems.hex_27.hex_46.Thm_GlobalTheory_KeyHouse_exists_unit_of_pow
import Theorems.hex_8b.hex_86.Thm_GlobalTheory_Mem_R3_Rw_OmExt_RootUpd_coefMapTie_smul
import Theorems.hex_d4.hex_82.Thm_GlobalTheory_Mem_R3_Rw_OmExt_RootUpd_coefTie_smul
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_Mem_R3_Rw_OmExt_RootUpd_exists_unit_of_pow
import Theorems.hex_c4.hex_dc.Thm_GlobalTheory_TorsionGenerators_exists_unit_of_pow
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_TorsionIntegral_exists_unit_of_pow
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.Io
set_option maxHeartbeats 1000000
namespace GlobalTheory.HeightCounting.SerMove.Io
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type}
    [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
    (c0L : ∀ i : Fin D.R.m, Formalism.IndefR.FWT.VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).W)
    (hc : OmExt.CoefFam R c0L) (a : Fin D.R.m → D.what₂.LL) (n : Fin D.R.m → ℕ) (hn : ∀ i, n i ≠ 0) (ha : ∀ i, a i ^ n i = 1) :
    OmExt.CoefFam R fun i => D.what₂.embLL (a i) • c0L i := by
  choose u hu h1 h2 using fun i => OmExt.RootUpd.exists_unit_of_pow (a i) (n i) (hn i) (ha i)
  obtain ⟨gramR, c0R, ht⟩ := hc
  exact ⟨gramR, c0R, ⟨ht.ranks, ht.v0, ht.tauL_ok, ht.pl_inj, ht.q, ht.S_fin, ht.ok, ht.gramR_eq, ht.mapR,
    fun j => OmExt.RootUpd.coefMapTie_smul (ht.mapL j) ((map_ne_zero _).2 (right_ne_zero_of_mul_eq_one (h2 j))),
    ht.coefR, fun j t => OmExt.RootUpd.coefTie_smul (ht.coefL j t) (a j) (u j) (hu j) (h1 j) (h2 j)⟩⟩
end GlobalTheory.HeightCounting.SerMove.Io
