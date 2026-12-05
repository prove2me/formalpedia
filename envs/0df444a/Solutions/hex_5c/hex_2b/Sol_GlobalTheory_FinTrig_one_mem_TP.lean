-- Prove2me | solution 1 for GlobalTheory.FinTrig.one_mem_TP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:00:39.985933+00:00
-- url     : https://prove2.me/submissions/4ebbf98e-1e83-48d0-8682-de1a3fbe8454

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Theorems.hex_d8.hex_5b.Thm_GlobalTheory_FinTrig_chi_mem
import Theorems.hex_22.hex_b6.Thm_GlobalTheory_FinTrig_chi_zero
import Theorems.hex_71.hex_1e.Thm_GlobalTheory_FinTrig_zero_mem_adelicVectorsZeroArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem solution (ψ : AddChar (AF F) ℂ) : (1 : (κ → AF F) → ℂ) ∈ TP ψ := by
  rw [← chi_zero ψ]; exact chi_mem ψ zero_mem_adelicVectorsZeroArchimedean
