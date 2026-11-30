-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.finite_order_trace_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T17:13:51.519237+00:00
-- url     : https://prove2.me/submissions/3c90804c-741b-442f-98e1-16796d854de5

import Definitions.hex_7e.hex_ab.Def_Formalism_PadicSubsetSums_CentralIdempotents_EigenbasisOfDistinctRoots
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_b0.hex_34.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRDivisorDegreeSubSum
import Definitions.hex_8d.hex_8c.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCycleProbSum
import Definitions.hex_3e.hex_b1.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeRecipSum
import Definitions.hex_f2.hex_7f.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRLemmaLWeight
import Definitions.hex_2b.hex_c0.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeToPartEqIff
import Definitions.hex_d8.hex_48.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeToPartSpec
import Definitions.hex_7f.hex_27.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRLemmaP
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_ab.hex_a0.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCentralIdemSelfAdjoint
import Definitions.hex_06.hex_c4.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRIrredCountUpper
import Definitions.hex_1a.hex_ac.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRSquarefreeCount
import Definitions.hex_c3.hex_3b.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRTypeCountExact
import Definitions.hex_b7.hex_36.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCycleTypeProb
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Theorems.hex_d4.hex_9d.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_end_eq_one_of_trace
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8



set_option autoImplicit false
open Finset Polynomial
open scoped ComplexOrder
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
namespace Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
theorem _root_.solution : FiniteOrderTraceFull := by
  intro K _ φ n m γ hm hγ htr
  classical
  set γ' : Matrix (Fin n) (Fin n) ℂ := γ.map φ with hγ'
  have h1 : γ' ^ m = 1 := by
    rw [hγ', ← Matrix.map_pow, hγ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have h2 : γ'.trace = (n : ℂ) := by
    have : γ'.trace = φ γ.trace := by simp [Matrix.trace, hγ', map_sum]
    rw [this, htr, map_natCast]
  have hs : (Matrix.toLinAlgEquiv' γ') ^ m = 1 := by rw [← map_pow, h1, map_one]
  have hts : LinearMap.trace ℂ (Fin n → ℂ) (Matrix.toLinAlgEquiv' γ') =
      (Module.finrank ℂ (Fin n → ℂ) : ℂ) := by
    rw [Module.finrank_fin_fun]
    exact (Matrix.trace_toLin'_eq γ').trans h2
  have h3 := end_eq_one_of_trace _ m hm hs hts
  have h4 : γ' = 1 := by
    have := congrArg (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).symm h3
    simpa using this
  apply Matrix.map_injective φ.injective
  show γ.map φ = (1 : Matrix (Fin n) (Fin n) K).map φ
  rw [← hγ', h4, Matrix.map_one φ (map_zero φ) (map_one φ)]
end Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
