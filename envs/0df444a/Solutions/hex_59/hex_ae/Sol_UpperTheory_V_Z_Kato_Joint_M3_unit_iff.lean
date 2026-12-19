-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Joint.M3.unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:31:14.949488+00:00
-- url     : https://prove2.me/submissions/675c89ad-8d49-4bc9-9c28-d3384df7d939

import Definitions.hex_ef.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
import Definitions.hex_f1.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ExistsFiniteExtEisensteinUnitFunctionalMem
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.EisM
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint UpperTheory.V.Z.Kato.Joint.M3
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.Z.Kato.Joint.M3
theorem _root_.solution {M : ℕ} (hM : 1 ≤ M) (y : ℕ) : IsUnit (y : ZMod (l ^ M)) ↔ ¬ l ∣ y := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hM, Nat.coprime_comm, (Fact.out : l.Prime).coprime_iff_not_dvd]
end UpperTheory.V.Z.Kato.Joint.M3
