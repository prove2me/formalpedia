-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.inv_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:19.493702+00:00
-- url     : https://prove2.me/submissions/86f4d823-8b33-4cc7-b425-b5b1e103f433

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg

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
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution {x : Lie E a} (hx : IsUnit (Matrix.of x)) : invSet E a ∈ nhds x := by
  have hc : Continuous fun y : Lie E a => (Matrix.of y).det :=
    Continuous.matrix_det (A := fun y : Lie E a => Matrix.of y) continuous_id
  have : invSet E a = (fun y : Lie E a => (Matrix.of y).det) ⁻¹' {z | IsUnit z} := by
    ext y
    exact Matrix.isUnit_iff_isUnit_det _
  have ho : IsOpen (invSet E a) := by
    rw [this]; exact Units.isOpen.preimage hc
  exact ho.mem_nhds hx
end GlobalTheory.QuantumMinorCharts
