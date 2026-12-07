-- Prove2me | solution 1 for GlobalTheory.MtInHecke.localized_nabla_eq_of_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:51:25.533834+00:00
-- url     : https://prove2.me/submissions/ec4d80af-eb32-4a85-937b-a3c8072da102

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Definitions.hex_da.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TranslatedStdLatticeLatticeComparisonRational
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_f3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeExpNegOneOfLtOne
import Definitions.hex_61.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpaceStatement
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormFunctionValuesMemCoefficientLatticeStatement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorKeepsRationalIntegralLevelForms
import Theorems.hex_da.hex_29.Thm_GlobalTheory_MtInHecke_localized_eq_of_commensurable
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_MtInHecke_localized_comap
import Theorems.hex_6f.hex_75.Thm_GlobalTheory_MtInHecke_lat_dualFr_comm
import Theorems.hex_69.hex_97.Thm_GlobalTheory_MtInHecke_lat_tauLat_comm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e4.hex_0b.Thm_Formalism_L2_DIV_dualFr_tauLat_isLattice
import Theorems.hex_8a.hex_e7.Thm_Formalism_L2_DIV_latticeBasisExists_holds
import Theorems.hex_02.hex_af.Thm_Formalism_L2_DIV_nb_comm_nab
import Theorems.hex_ea.hex_5c.Thm_Formalism_L2_DIV_nb_loc
import Theorems.hex_26.hex_ec.Thm_Formalism_L2_DIV_nb_stab_nab
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInHecke
open Formalism.L2.Col Formalism.HermitianLatticesTheory Module
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K)
namespace GlobalTheory.MtInHecke
theorem _root_.solution (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K)) {L L' : Submodule (𝓞 E) (Fin n → E)}
    (hL : Submodule.IsLattice E L) (hL' : Submodule.IsLattice E L') {q : ℕ} (h1 : ∀ x ∈ L, (q : 𝓞 E) • x ∈ L')
    (h2 : ∀ x ∈ L', (q : 𝓞 E) • x ∈ L) (hq : (q : 𝓞 K) ∉ w.asIdeal) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabAtr emb lam L) = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabAtr emb lam L') := by
  have hM : ∀ τ, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (dualFr (tauLat emb τ L)) = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (dualFr (tauLat emb τ L')) :=
    fun τ => localized_eq_of_commensurable w hq (lat_dualFr_comm (lat_tauLat_comm emb τ h2))
      (lat_dualFr_comm (lat_tauLat_comm emb τ h1))
  have hlat := fun τ => dualFr_tauLat_isLattice emb τ L hL
  have hlat' := fun τ => dualFr_tauLat_isLattice emb τ L' hL'
  choose B hB using fun τ => latticeBasisExists_holds K n (dualFr (tauLat emb τ L)) (hlat τ) w
  have hB' : ∀ τ, IsBasisAt w (dualFr (tauLat emb τ L')) (B τ) := fun τ => by
    unfold IsBasisAt
    rw [← hM τ]
    exact hB τ
  unfold nabAtr nabK
  rw [localized_comap, localized_comap]
  congr 1
  unfold nabP
  rw [nb_loc (nb_stab_nab lam) (nb_comm_nab lam) _ hlat w B hB, nb_loc (nb_stab_nab lam) (nb_comm_nab lam) _ hlat' w B hB']
end GlobalTheory.MtInHecke
