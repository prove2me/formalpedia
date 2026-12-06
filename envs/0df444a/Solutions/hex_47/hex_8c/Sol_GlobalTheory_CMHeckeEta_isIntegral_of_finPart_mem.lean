-- Prove2me | solution 1 for GlobalTheory.CMHeckeEta.isIntegral_of_finPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:50.745861+00:00
-- url     : https://prove2.me/submissions/b115460e-a33a-41f9-95f8-27130b682193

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
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_HeckeInhabitant_exists_fin
import Theorems.hex_22.hex_cd.Thm_GlobalTheory_HeckeInhabitant_val_alg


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (x : E), HeckeCharacterZeroLocus.ThmBIn.finPart F E (HeckeCharacterZeroLocus.ThmBIn.incA F E x) ∈ HeckeCharacterZeroLocus.ThmBIn.intAE F E → IsIntegral ℤ x := by
  intro F E _ _ _ _ _ x hx
  obtain ⟨Φ, -, hι, hint⟩ := GlobalTheory.HeckeInhabitant.exists_fin (F := F) (E := E)
  obtain ⟨p, hp⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E x (R := 𝓞 E) fun P => by
    rw [← GlobalTheory.HeckeInhabitant.val_alg, ← hι]
    exact (hint _).1 hx P
  rw [← hp]
  exact RingOfIntegers.isIntegral_coe p
end GlobalTheory.CMHeckeEta
