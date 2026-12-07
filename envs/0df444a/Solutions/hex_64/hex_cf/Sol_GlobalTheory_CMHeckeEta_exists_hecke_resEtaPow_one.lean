-- Prove2me | solution 1 for GlobalTheory.CMHeckeEta.exists_hecke_resEtaPow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:51.785743+00:00
-- url     : https://prove2.me/submissions/98e37060-a8fc-4aa2-ac70-5cbf65c38f3c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenSigmaStableUnitNeighborhoodStatement
import Definitions.hex_11.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterTrivialOnCongruenceStatement
import Definitions.hex_f6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticCharacterExtendsToIdeleClassStatement
import Definitions.hex_dc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterRestriction
import Theorems.hex_d1.hex_3b.Thm_GlobalTheory_CMHeckeEta_exists_hecke_of_eta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6e.hex_a2.Thm_GlobalTheory_IdeleNormChar_globalNormIndexTwo
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_8f.Thm_GlobalTheory_LFun_resEtaPow_of_resEta
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.CMHeckeEta
namespace GlobalTheory.CMHeckeEta
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∃ χ : Chr F E, IsHecke F E χ ∧ ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ 1 := by
  intro F E _ _ _ _ _ σ B hB
  have hcm : IsCMExt F E σ := hB.cm
  have h2 : Module.finrank F E = 2 := hcm.2.2.1
  obtain ⟨η, hη, huniq⟩ := GlobalTheory.IdeleNormChar.globalNormIndexTwo F E h2
  obtain ⟨χ, hχ, hres⟩ := exists_hecke_of_eta F E σ hcm η hη
  refine ⟨χ, hχ, GlobalTheory.LFun.resEtaPow_of_resEta F E h2 χ 1 ⟨⟨η, hη⟩, fun η' hη' a => ?_⟩⟩
  rw [huniq η' hη', pow_one]
  exact hres a
end GlobalTheory.CMHeckeEta
