-- Prove2me | solution 2 for GlobalTheory.SumRepAdd.model_enlarge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:17.993599+00:00
-- url     : https://prove2.me/submissions/eddc5cc1-c2ef-499a-b67f-ce20f83036c3

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_7b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHostStatement
import Definitions.hex_11.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepDeRhamIffAndMultiplicityAddStatement
import Definitions.hex_61.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinitePlaceOverLOfHostEmbeddingQbarStatement
import Definitions.hex_1f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletionEmbeddingInducingHostEmbeddingStatement
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepSumRepAwayFromLHostStatement
import Definitions.hex_4a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLDirectSumPotSemistableStatement
import Definitions.hex_d4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbeddingStatement
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightDirectSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SumRepAdd
open Formalism.BasicNotions.Loc
variable (D : D7) (T : WDTie D.nd D.naut) (W : WDSide D T) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
namespace GlobalTheory.SumRepAdd
theorem _root_.solution {a : ℕ} {L₁ L₂ : FinExt l} (h : L₁.1 ≤ L₂.1) (ρ₁ : G D.host.E D.nd.Om →* GL (Fin a) ↥L₁.1)
    (hc : Continuous (fun g => ((ρ₁ g : GL (Fin a) ↥L₁.1) : Matrix (Fin a) (Fin a) ↥L₁.1))) :
    Continuous (fun g => ((mapRep (IntermediateField.inclusion h).toRingHom ρ₁ g : GL (Fin a) ↥L₂.1) :
      Matrix (Fin a) (Fin a) ↥L₂.1)) ∧
    mapRep (algebraMap ↥L₂.1 (Qbar l)) (mapRep (IntermediateField.inclusion h).toRingHom ρ₁) =
      mapRep (algebraMap ↥L₁.1 (Qbar l)) ρ₁ := by
  refine ⟨continuous_matrix fun i j => continuous_induced_rng.2 ?_, ?_⟩
  · exact (continuous_subtype_val.comp (hc.matrix_elem i j)).congr fun g => rfl
  · ext g i j; rfl
end GlobalTheory.SumRepAdd
