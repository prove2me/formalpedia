-- Prove2me | solution 1 for GlobalTheory.AdelicFactorial.exists_nat_mem_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:30:21.87224+00:00
-- url     : https://prove2.me/submissions/e9723ef0-5e85-4323-84ee-8d553e6d7114

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Theorems.hex_d3.hex_6b.Thm_GlobalTheory_AdelicFactorial_tendsto_factorial_finiteAdele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.AdelicFactorial
namespace GlobalTheory.AdelicFactorial
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (U : AddSubgroup (AF F)),
    IsOpen (U : Set (AF F)) → ∃ N : ℕ, 0 < N ∧ pairA F 0 (N : Af F) ∈ U := by
  intro F _ _ U hU
  have h : Tendsto (fun n : ℕ => pairA F 0 ((n.factorial : ℕ) : Af F)) atTop (𝓝 (0 : AF F)) :=
    (tendsto_const_nhds (x := (0 : Ainf F))).prodMk_nhds (tendsto_factorial_finiteAdele F)
  obtain ⟨n, hn⟩ := (h.eventually (hU.mem_nhds U.zero_mem)).exists
  exact ⟨n.factorial, n.factorial_pos, hn⟩
end GlobalTheory.AdelicFactorial
