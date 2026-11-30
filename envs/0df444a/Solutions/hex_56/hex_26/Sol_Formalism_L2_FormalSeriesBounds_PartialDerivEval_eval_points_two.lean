-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.eval_points_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:02:43.321568+00:00
-- url     : https://prove2.me/submissions/dbb1b9e5-9e11-4c73-82c4-eee75f16c0fa

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}
variable {m n : ℕ} {a : Fin m → Pt R n d}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution (f : PS R 2 d) : ev (n := 2) ![pt R d 0, pt R d 1] f = f := by
  unfold ev
  have : (fun p : Fin 2 × Fin d => (![pt R d 0, pt R d 1] : Fin 2 → Pt R 2 d) p.1 p.2) = X := by
    funext p
    obtain ⟨k, j⟩ := p
    fin_cases k <;> rfl
  rw [this, subst_self]
  rfl
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
