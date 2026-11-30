-- Prove2me | solution 1 for QEC.Coding.QuantumTanner.mem_dualTensorCode_of_column
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T15:08:14.567546+00:00
-- url     : https://prove2.me/submissions/fe2ae7e8-b71c-4e58-895b-0d702c98e3a6

import Definitions.hex_ce.hex_31.Def_QEC_Coding_QLDPC_Core
import Definitions.hex_e0.hex_c2.Def_QEC_Coding_CSS_ParityChecks
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_fa.hex_bd.Def_QEC_Coding_QuantumTanner_Core

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner
open Classical
universe u v
namespace QEC.Coding.QuantumTanner
theorem _root_.solution {F : Type u} {A B : Type v} [Field F] [Fintype F]
    [Fintype A] [Fintype B] (CA : LinearCode F A) (CB : LinearCode F B)
    {x : Word F (A × B)} (hx : ∀ b, columnRestriction b x ∈ CA.carrier) :
    x ∈ (dualTensorCode CA CB).carrier := by
  exact Submodule.mem_sup_left hx
end QEC.Coding.QuantumTanner
