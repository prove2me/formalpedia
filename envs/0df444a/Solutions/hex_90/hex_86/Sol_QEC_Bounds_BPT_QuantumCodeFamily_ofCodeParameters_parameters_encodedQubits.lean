-- Prove2me | solution 1 for QEC.Bounds.BPT.QuantumCodeFamily.ofCodeParameters_parameters_encodedQubits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T21:22:18.090691+00:00
-- url     : https://prove2.me/submissions/2e955ebf-4b6e-4bd7-9bf8-059954318386

import Definitions.hex_7c.hex_46.Def_QEC_Locality_Core_Definitions
import Definitions.hex_6c.hex_6f.Def_QEC_Locality_OptimalTradeoff_Interaction
import Definitions.hex_a6.hex_e0.Def_QEC_Bounds_GeometricLocalityTradeoff_Bound

set_option autoImplicit false
open QEC
universe u v w
open QEC.Bounds
open QEC.Bounds.BPT
open QEC.Bounds.BPT.QuantumCodeFamily
namespace QEC.Bounds.BPT.QuantumCodeFamily
theorem _root_.solution {F : Type u} {ι : Nat → Type v}
    [Field F] [Fintype F] [DecidableEq F] [∀ n, Fintype (ι n)]
    (codeParameters : ∀ n, Coding.CodeParameters F (ι n)) (validIndex : Nat → Prop)
    (n : Nat) :
    ((ofCodeParameters codeParameters validIndex).parameters n).encodedQubits =
      ((codeParameters n).dimension : ℝ) :=
  rfl
end QEC.Bounds.BPT.QuantumCodeFamily
