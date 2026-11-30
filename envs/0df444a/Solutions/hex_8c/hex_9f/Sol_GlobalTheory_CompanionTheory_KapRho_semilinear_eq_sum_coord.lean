-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KapRho.semilinear_eq_sum_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:27:47.70538+00:00
-- url     : https://prove2.me/submissions/f22fc354-bc64-4b99-bba5-2518eabfaa18

import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_df.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationCupProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CrystallineSemistableComparison.Pb.Kap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapRho
namespace GlobalTheory.CompanionTheory.KapRho
theorem _root_.solution {K B : Type*} {V : Type*} [Field K] [CommRing B] [AddCommGroup V]
    [Module K V] (o : K →+* B) (f : Module.Dual K V →+ B)
    (hf : ∀ (k : K) φ, f (k • φ) = o k * f φ) {m : ℕ} (bs : Module.Basis (Fin m) K V)
    (φ : Module.Dual K V) : f φ = ∑ s, f (bs.coord s) * o (φ (bs s)) := by
  have hφ : φ = ∑ s, φ (bs s) • bs.coord s := by
    refine bs.ext fun t => ?_
    simp [LinearMap.sum_apply, Finsupp.single_apply]
  conv_lhs => rw [hφ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hf, mul_comm]
end GlobalTheory.CompanionTheory.KapRho
