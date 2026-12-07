-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:34.572099+00:00
-- url     : https://prove2.me/submissions/455b0a74-69dc-4209-8280-54e491ddf5a8

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_c7.hex_55.Thm_GlobalTheory_QuantumMinorCharts_commute_cap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}
    {z z' : Module.End ℂ ↥(GlobalTheory.CuspRep.Sm E a)} (hz : z ∈ GlobalTheory.CuspRep.Zalg E a) (hz' : z' ∈ GlobalTheory.CuspRep.Zalg E a) :
    Commute z z' := by
  unfold GlobalTheory.CuspRep.Zalg at hz hz'
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz' ?_
  rintro _ ⟨τ', v, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz ?_).symm
  rintro _ ⟨τ, u, rfl⟩
  exact commute_cap τ' τ v u
end GlobalTheory.QuantumMinorCharts
