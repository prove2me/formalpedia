-- Prove2me | solution 1 for GlobalTheory.ConeLevel.finOne_smul_jf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:16:03.977667+00:00
-- url     : https://prove2.me/submissions/267c9729-a05c-4f5f-a3f3-a6ef2bd41bd7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_af.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixStandardChar
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_4e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerTriples
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeLevel
namespace GlobalTheory.ConeLevel
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} (v : κ → FiniteAdeleRing (𝓞 F) F) :
    finOne F • jf κ v = jf κ v :=
  funext fun i => Prod.ext (show (0 : InfiniteAdeleRing F) * 0 = 0 from zero_mul _)
    (show (1 : FiniteAdeleRing (𝓞 F) F) * v i = v i from one_mul _)
end GlobalTheory.ConeLevel
