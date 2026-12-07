-- Prove2me | solution 1 for GlobalTheory.T.finite_schrodinger_locally_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:07.808021+00:00
-- url     : https://prove2.me/submissions/dcadf0d6-62d2-4863-afde-b7f6e5e15d5b

import Mathlib
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchrodingerLocallyTrivial
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchrodingerLocallyTrivialStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_7f.hex_c4.Thm_GlobalTheory_SchrFixSmall_schr_fixed_small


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), Continuous ψ →
    ∀ (κ : Type) [Fintype κ], ∀ Ψ ∈ schA F κ, ∃ N ∈ 𝓝 (0 : (κ → FiniteAdeleRing (𝓞 F) F) × (κ → FiniteAdeleRing (𝓞 F) F)),
      ∀ p ∈ N, schr ψ (fun i => pairA F 0 (p.1 i), fun i => pairA F 0 (p.2 i)) Ψ = Ψ := by
  first | exact @GlobalTheory.SchrFixSmall.schr_fixed_small | exact GlobalTheory.SchrFixSmall.schr_fixed_small | (intros; apply GlobalTheory.SchrFixSmall.schr_fixed_small <;> assumption)
end _root_.GlobalTheory.T
