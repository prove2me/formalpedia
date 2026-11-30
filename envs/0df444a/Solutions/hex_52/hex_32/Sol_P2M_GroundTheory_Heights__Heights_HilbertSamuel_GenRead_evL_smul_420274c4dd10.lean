-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_smul_420274c4dd10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:19:23.214529+00:00
-- url     : https://prove2.me/submissions/90f4b7af-9f3f-4543-a8c6-cb613a05c104

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
theorem _root_.solution {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) (r : ℚ)
    (x : LocalizedModule T (MRingOver ℚ ι ⧸ KH.genIdeal y)) : evL y T (r • x) = r • evL y T x := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
  rw [LocalizedModule.smul'_mk, evL_mk hT, evL_mk hT, map_smul, smul_div_assoc]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
