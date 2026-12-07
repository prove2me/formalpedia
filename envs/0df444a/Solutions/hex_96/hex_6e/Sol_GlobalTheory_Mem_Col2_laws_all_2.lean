-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.laws_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:11.268222+00:00
-- url     : https://prove2.me/submissions/7c1ab05a-220d-4264-b90e-0d12d0e26039

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_88.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyLawBasisStatement
import Definitions.hex_9c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLatticeSpanAtPlaceStatement
import Definitions.hex_92.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentationStatement
import Definitions.hex_fe.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesIntegralFormsStatement
import Definitions.hex_63.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexFormsStatement
import Definitions.hex_95.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyFamOkStatement
import Definitions.hex_30.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbeddingStatement
import Definitions.hex_a3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensionalStatement
import Definitions.hex_37.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFockStatement
import Definitions.hex_83.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkStatement
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsAll
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_Mem_Col2_DiaLat_dia_lat
import Theorems.hex_53.hex_c1.Thm_GlobalTheory_T_complexForms_finiteDimensional
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_T_hermitianLatticeChartFamily_fam_ok
import Theorems.hex_a5.hex_1f.Thm_GlobalTheory_T_hermitianLatticeChartFamily_lawBasis
import Theorems.hex_1b.hex_b3.Thm_GlobalTheory_T_lawNorm_classSum_fock
import Theorems.hex_09.hex_5a.Thm_GlobalTheory_T_levelPrimeDiamond_preserves_complexForms
import Theorems.hex_20.hex_d9.Thm_GlobalTheory_T_levelPrimeDiamond_preserves_integralForms
import Theorems.hex_46.hex_ac.Thm_GlobalTheory_T_levelPrimeDiamond_representation
import Theorems.hex_f1.hex_1b.Thm_GlobalTheory_T_local_lattice_span_at_place
import Theorems.hex_fa.hex_f5.Thm_GlobalTheory_T_tDat_laws_of_ok
import Theorems.hex_82.hex_79.Thm_GlobalTheory_T_weight_law_good_of_field_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
set_option maxHeartbeats 1600000
namespace GlobalTheory.Mem.Col2
theorem _root_.solution : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks} (I : ChainIn E K ι R) (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ) (hc : ι → HCParam R), FOk emb σ → ∀ (hI : I.Ok), J.Ok → ∀ (Q : PerIn I) (hQ : Q.Ok) (Pl : Rows.Places K), J.Laws emb σ hc ∧ FmLaws J Q emb σ hc Pl hI hQ := by
  intro E K ι _ _ _ _ _ _ _ R I J emb σ hc hF hI hJ Q hQ Pl
  have hd := GlobalTheory.T.levelPrimeDiamond_representation I J emb σ hc hF hI hJ
  have hfam : ∀ i, ((I.S i).fam emb (lamT hc i)).Ok := fun i => GlobalTheory.T.hermitianLatticeChartFamily_fam_ok (I.S i) emb σ (lamT hc i) hF (hI.step i)
  have hfamP : (Q.S'.fam emb Q.sgT).Ok := GlobalTheory.T.hermitianLatticeChartFamily_fam_ok Q.S' emb σ Q.sgT hF hQ.step
  refine ⟨⟨hd.1, hd.2, GlobalTheory.T.complexForms_finiteDimensional (I.S 0) emb σ (lamT hc 0) hF (hI.step 0), GlobalTheory.T.levelPrimeDiamond_preserves_complexForms I J emb σ hc hF hI hJ⟩, ?_⟩
  exact
    { fam := hfam
      famP := hfamP
      lev := fun i => GlobalTheory.T.tDat_laws_of_ok (J.A i) J.T (hI.step i) (hJ.lev i)
      good := fun i => GlobalTheory.T.weight_law_good_of_field_embedding (I.S i) emb σ (lamT hc i) hF (hI.step i) _
      basis := fun i => GlobalTheory.T.hermitianLatticeChartFamily_lawBasis (I.S i) emb σ (lamT hc i) hF (hI.step i) _
      norm := fun i => letI := I.clFin hI i; GlobalTheory.T.lawNorm_classSum_fock (I.S i) emb σ (lamT hc i) hF (hI.step i) _
      goodP := GlobalTheory.T.weight_law_good_of_field_embedding Q.S' emb σ Q.sgT hF hQ.step _
      basisP := GlobalTheory.T.hermitianLatticeChartFamily_lawBasis Q.S' emb σ Q.sgT hF hQ.step _
      normP := letI := Q.clFin hQ; GlobalTheory.T.lawNorm_classSum_fock Q.S' emb σ Q.sgT hF hQ.step _
      dia_lat := GlobalTheory.T.levelPrimeDiamond_preserves_integralForms I J emb σ hc hF hI hJ _
      B_span := fun i w P => GlobalTheory.T.local_lattice_span_at_place I J emb σ hc hF hI hJ Pl i _ w P }
end GlobalTheory.Mem.Col2
