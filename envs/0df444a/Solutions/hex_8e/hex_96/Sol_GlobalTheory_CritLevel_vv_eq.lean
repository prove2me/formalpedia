-- Prove2me | solution 1 for GlobalTheory.CritLevel.vv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:56.309854+00:00
-- url     : https://prove2.me/submissions/c5283d98-a44b-4364-93a3-50d4954c60ec

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_03.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdSubEqProdFactorial
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowHCParameterIsHCParamAndFormalDegreePos
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiscreteSeriesFormalDegreeProduct
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_4f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsWordLetters
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a4.hex_ae.Thm_GlobalTheory_Mem_Vol_exists_isFdeg_smul_of_isDS
import Theorems.hex_5f.hex_20.Thm_GlobalTheory_Mem_Vol_fdegOf_eq_of_isFdeg
import Theorems.hex_0c.hex_f5.Thm_GlobalTheory_Mem_Vol_lamSH_isHCParam
import Theorems.hex_7b.hex_8a.Thm_GlobalTheory_Published_discreteSeriesUpqExists_iff
import Theorems.hex_48.hex_ff.Thm_GlobalTheory_Published_formalDegreeCompactDual_iff
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_WeylDimU_prod_sub_eq_prod_factorial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.CritLevel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CritLevel
theorem _root_.solution (hE : GlobalTheory.Published.DiscreteSeriesUpqExists) (hF : GlobalTheory.Published.FormalDegreeCompactDual) (D : D7)
    (hT : Ties D) (τ : D.what₂.Tau) : VV D τ = vand (lamSH D.R (D.hc τ)) := by
  have hpar := GlobalTheory.Mem.Vol.lamSH_isHCParam D.R (D.hc τ)
  obtain ⟨H, i1, i2, σ, hσ⟩ := GlobalTheory.Published.discreteSeriesUpqExists_iff.1 hE _ (epsSH D.R) _ hpar
  obtain ⟨d, hd⟩ := GlobalTheory.Mem.Vol.exists_isFdeg_smul_of_isDS _ (epsSH D.R) _ H σ hσ _ (D.s.cdScale_pos _ (epsSH D.R))
  have : Nontrivial H := hσ.2.1
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have h1 := GlobalTheory.Published.formalDegreeCompactDual_iff.1 hF D.cd D.s.cdScale hT.cdScale_tie _ (epsSH D.R) _ hpar H σ w hσ hw
  rw [GlobalTheory.Mem.Vol.fdegOf_eq_of_isFdeg _ σ d hd w hw, hT.dsig_tie τ H σ d hσ hd] at h1
  unfold VV
  rw [h1, ← dimS_eq D.R, Formalism.QuantumDeterminants.fdegHC, GlobalTheory.WeylDimU.prod_sub_eq_prod_factorial,
    div_mul_cancel₀ _ (prod_pos fun i _ => by positivity).ne']
  exact prod_congr rfl fun a _ => prod_congr rfl fun b hb =>
    abs_of_pos (sub_pos.2 (hpar.1 (mem_filter.1 hb).2))
end GlobalTheory.CritLevel
