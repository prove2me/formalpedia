-- Prove2me | solution 1 for GlobalTheory.HeckeVal.norm_natCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:03.43242+00:00
-- url     : https://prove2.me/submissions/1254ee55-dd65-4599-a157-1d7dcfaa7b01

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
namespace GlobalTheory.HeckeVal
theorem _root_.solution {p : ℕ} [Fact p.Prime] {M : ℕ} (hM : M.Coprime p) :
    ‖(M : ℂ_[p])‖ = 1 := by
  have h := (Padic.norm_natCast_eq_one_iff (p := p)).2 hM.symm
  rw [← h, ← norm_algebraMap' ℂ_[p] (M : ℚ_[p]), map_natCast]
end GlobalTheory.HeckeVal
