-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.EtaFn.span_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:31:59.537399+00:00
-- url     : https://prove2.me/submissions/5b46695a-4bf0-46d4-b627-6d60accfc516

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_9d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv GlobalTheory.CompanionTheory.ContUniv.EtaFn
variable {S : Type} [CommRing S] {l : ℕ} [Fact l.Prime] {ϖ x : S}
namespace GlobalTheory.CompanionTheory.ContUniv.EtaFn
theorem _root_.solution {k n : ℕ} (h : k ≤ n) : Ideal.span {ϖ ^ n} ≤ Ideal.span {ϖ ^ k} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ h)
end GlobalTheory.CompanionTheory.ContUniv.EtaFn
