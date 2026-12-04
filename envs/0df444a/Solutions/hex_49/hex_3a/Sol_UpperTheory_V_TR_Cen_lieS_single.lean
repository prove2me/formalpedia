-- Prove2me | solution 1 for UpperTheory.V.TR.Cen.lieS_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:24:30.12079+00:00
-- url     : https://prove2.me/submissions/58870e0c-22ab-4e20-a21f-18285077f1b2

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_e9.hex_e1.Thm_UpperTheory_V_TR_Eop_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
open Classical
namespace UpperTheory.V.TR.Cen
theorem _root_.solution (v : InfinitePlace E) (i j : Fin a) (t : ℝ) :
    lieS E a i j (Pi.single v t) = (t : ℂ) • Eop v i j := by
  have e : (Pi.single v t : Rinf E) = t • Pi.single v 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, Eop_eq]
  rfl
end UpperTheory.V.TR.Cen
