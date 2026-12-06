-- Prove2me | solution 1 for GlobalTheory.ArchFactorFin.pureA_pt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:52:51.06301+00:00
-- url     : https://prove2.me/submissions/137acc86-50da-40f3-96e6-d35814562aaa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
import Definitions.hex_26.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlaceStatement
import Definitions.hex_3a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducibleStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory.FinHeis
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ArchFactorFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem solution (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (g : (κ → Af F) → ℂ) (y : κ → mixedEmbedding.mixedSpace F)
    (z : κ → Af F) : pureA F f g (pt F y z) = f y * g z := by
  simp [pureA, pt]
