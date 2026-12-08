-- Prove2me | solution 1 for GlobalTheory.Mem.Df.Model.pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:40:22.777967+00:00
-- url     : https://prove2.me/submissions/2161ba8c-3d7e-4434-9ae1-0af93b1ae941

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Theorems.hex_98.hex_08.Thm_GlobalTheory_Mem_Df_Model_exists_coord
import Theorems.hex_ae.hex_3a.Thm_GlobalTheory_Mem_Df_Model_exists_olat
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_56.hex_9c.Thm_Formalism_L2_Col_MtildeH_good
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_d1.hex_98.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_exists_coord
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_19.hex_27.Thm_GlobalTheory_DatumCoord_exists_coord
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8a.hex_68.Thm_GlobalTheory_Mem_Col2_basisCForm_apply
import Theorems.hex_e1.hex_d8.Thm_GlobalTheory_OrthoProdTheta_exists_coord
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_coord
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (σ : X.K →+* ℂ)
namespace GlobalTheory.Mem.Df.Model
theorem _root_.solution {O : Type} [CommRing O] (ι : O →+* X.K) (hι : ∀ y, IsIntegral ℤ (ι y)) :
    ∃ (n : ℕ) (e : MtP W Ch sel mu P σ ≃ₗ[ℂ] Eu n) (L : Rows.OLat O (σ.comp ι) (Eu n)),
      (∀ x, Formalism.HermitianLatticesTheory.normAt (MtildeH W Ch hX sel mu P).b (MtildeH W Ch hX sel mu P).X (InfinitePlace.mk σ) x =
        ‖e (toMtP W Ch sel mu P σ x)‖) ∧
      (∀ y, y ∈ L.carrier ↔ ∃ x ∈ (MtildeH W Ch hX sel mu P).L, e (toMtP W Ch sel mu P σ x) = y) ∧ ∀ y ∈ L.gen, y ∈ L.carrier := by
  have hG := MtildeH_good W Ch hX sel mu P
  let c : Module.Basis (MtildeH W Ch hX sel mu P).ι ℂ (MtP W Ch sel mu P σ) :=
    basisCForm σ W.sgTrue _ _ hX (MtildeH W Ch hX sel mu P).b
  have hc : ∀ i, c i = toMtP W Ch sel mu P σ ((MtildeH W Ch hX sel mu P).b i) := fun i => basisCForm_apply _ _ _ _ _ _ _
  obtain ⟨e, he⟩ := exists_coord (MtildeH W Ch hX sel mu P) σ (toMtP W Ch sel mu P σ) c hc hG.1
  obtain ⟨L, h1, h2⟩ := exists_olat (MtildeH W Ch hX sel mu P) σ (toMtP W Ch sel mu P σ) c hc hG ι hι e
  exact ⟨_, e, L, he, h1, h2⟩
end GlobalTheory.Mem.Df.Model
