-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrpOnto.sum_range_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:39.239976+00:00
-- url     : https://prove2.me/submissions/9951e876-cd2f-4206-aca0-ddf73996725c

import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_a9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothUniformExponent
import Definitions.hex_6f.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCochainCoordinateExtension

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrpOnto
namespace GlobalTheory.CompanionTheory.GrpOnto
theorem _root_.solution {A : Type*} [AddCommMonoid A] (u : ℕ → A) (p : ℕ)
    (hu : ∀ t, u (t + p) = u t) (q : ℕ) :
    ∑ t ∈ Finset.range (p * q), u t = q • ∑ t ∈ Finset.range p, u t := by
  have hper : ∀ q t, u (p * q + t) = u t := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih => rw [show p * (q + 1) + t = (p * q + t) + p by ring, hu, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => hper q t
end GlobalTheory.CompanionTheory.GrpOnto
