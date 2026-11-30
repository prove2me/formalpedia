-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.memB_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:27:41.681871+00:00
-- url     : https://prove2.me/submissions/e9134e5f-9292-4e17-bad2-c1e55b705b62

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.Auxff
theorem _root_.solution {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (P : CxPairing K L M)
    {p q n : ℕ} (h : p + q = n) (x : K.X p) (hx : x ∈ K.B p) (b : L.X q) (hb : L.d q b = 0) : P.μ h x b ∈ M.B n := by
  rcases p with _ | p
  · have : x = 0 := hx
    rw [this, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    obtain ⟨u, rfl⟩ := hx
    refine ⟨P.μ (p := p) (q := q) (by omega) u b, ?_⟩
    rw [P.leib, hb, map_zero, smul_zero, add_zero]
end CrystallineSemistableComparison.Auxff
