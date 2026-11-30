-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_matmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:11:27.696992+00:00
-- url     : https://prove2.me/submissions/aaea159d-f984-424b-becd-c78c819657dc

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Theorems.hex_f4.hex_e3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_mul
import Theorems.hex_d4.hex_14.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {l m n : Type*} [Fintype m] {A : Matrix l m E} {B : Matrix m n E} {a b : ℕ}
    (hA : ∀ i j, IntE ((a : E) * A i j)) (hB : ∀ i j, IntE ((b : E) * B i j)) :
    ∀ i j, IntE (((a * b : ℕ) : E) * (A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine intE_sum _ _ fun k _ => ?_
  have : ((a * b : ℕ) : E) * (A i k * B k j) = ((a : E) * A i k) * ((b : E) * B k j) := by push_cast; ring
  rw [this]; exact intE_mul (hA i k) (hB k j)
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
