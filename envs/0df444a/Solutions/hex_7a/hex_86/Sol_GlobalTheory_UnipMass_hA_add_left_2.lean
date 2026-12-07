-- Prove2me | solution 2 for GlobalTheory.UnipMass.hA_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:16:00.546499+00:00
-- url     : https://prove2.me/submissions/4dc39222-7d48-4557-aeae-4dbada5269cc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolumeStatement
import Definitions.hex_ec.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteRationalPointsSubgroupStatement
import Definitions.hex_c7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzeroStatement
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSetStatement
import Definitions.hex_bb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesFormStatement
import Definitions.hex_ef.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixMulStatement
import Definitions.hex_e4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecompositionStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnipMass
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v v' w : Fin n → AE F E) :
    hA σ J (v + v') w = hA σ J v w + hA σ J v' w := add_dotProduct _ _ _
end GlobalTheory.UnipMass
