-- Prove2me | solution 1 for GlobalTheory.BiextInhab.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:51:48.248447+00:00
-- url     : https://prove2.me/submissions/15eaa5f5-f5fa-4410-800b-ff2af2fc87b8

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open Formalism.G
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ} {τ : Type}
namespace GlobalTheory.BiextInhab
theorem _root_.solution {F : MvPowerSeries τ ℚ_[l]} (hF : IntegralMv F) :
    ∃ G : MvPowerSeries τ ℤ_[l], map PadicInt.Coe.ringHom G = F :=
  ⟨fun n => ⟨coeff n F, hF n⟩, by ext n; rfl⟩
end GlobalTheory.BiextInhab
