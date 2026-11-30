-- Prove2me | solution 1 for GlobalTheory.T.formalGroupDetPowDepth_le_of_integralLogHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:49:49.932865+00:00
-- url     : https://prove2.me/submissions/65111190-517b-4b24-bb7b-40b60faae8c2

import Mathlib
import Definitions.hex_f2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHom
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHomStatement
import Theorems.hex_77.hex_de.Thm_GlobalTheory_DepthMono_detDepth_le_of_isIntHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)), ∀ (i d d' k : ℕ) (G : LogFGL v d) (G' : LogFGL v d') (φ : Fin d' → MvPowerSeries (Fin d) C) (M : Matrix (Fin d') (Fin d) C), IsIntHom G G' φ M → ∀ u : Fin i → Fin d → C, detDepth G u k ≤ detDepth G' (fun a => M.mulVec (u a)) k := by
  first | exact @GlobalTheory.DepthMono.detDepth_le_of_isIntHom | exact GlobalTheory.DepthMono.detDepth_le_of_isIntHom | (intros; apply GlobalTheory.DepthMono.detDepth_le_of_isIntHom <;> assumption)
end _root_.GlobalTheory.T
