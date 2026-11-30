-- Prove2me | solution 1 for P2M_GlobalTheory_SnMass_VolN_form_sub_left__b4031183586e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:29:19.526225+00:00
-- url     : https://prove2.me/submissions/c7a3d20b-831c-41a0-b1ee-754561abe8ca

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.SnMass.VolN
namespace _root_.GlobalTheory.SnMass.VolN
theorem _root_.solution (x x' y : Fin n → E) :
    _root_.GlobalTheory.SgAlg.form σ J (x - x') y =
      _root_.GlobalTheory.SgAlg.form σ J x y - _root_.GlobalTheory.SgAlg.form σ J x' y := by
  unfold _root_.GlobalTheory.SgAlg.form
  rw [Matrix.mulVec_sub, dotProduct_sub]
end _root_.GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN
