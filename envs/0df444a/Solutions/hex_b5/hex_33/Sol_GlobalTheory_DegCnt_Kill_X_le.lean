-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.X_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:50.592479+00:00
-- url     : https://prove2.me/submissions/ce35c195-6247-4219-b261-5a9a9f8a8867

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (F F' : FlagD H r) (j : ℕ) (h : ∀ a : Fin r, j ≤ a.val → ∃ c : K, F.e a.castSucc = c • F'.e a.castSucc) :
    ∀ x ∈ F.X, ∃ y ∈ F.Xa j, ∃ i, i ∈ F.X ∧ i ∈ F'.X ∧ y + i = x := by
  have : F.X ≤ F.Xa j ⊔ (F.X ⊓ F'.X) := by
    rw [FlagD.X, FlagD.Xa, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    by_cases hj : a.val < j
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, hj, rfl⟩)
    · obtain ⟨c, hc⟩ := h a (not_lt.1 hj)
      refine Submodule.mem_sup_right ⟨Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
      show F.e a.castSucc ∈ F'.X
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  intro x hx
  obtain ⟨y, hy, i, hi, e⟩ := Submodule.mem_sup.1 (this hx)
  exact ⟨y, hy, i, hi.1, hi.2, e⟩
end GlobalTheory.DegCnt.Kill
