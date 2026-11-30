-- Prove2me | solution 1 for GlobalTheory.UnipStab.mem_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:40:28.614029+00:00
-- url     : https://prove2.me/submissions/8b4477bd-872b-465d-849e-03565d98dabd

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Theorems.hex_5a.hex_bc.Thm_GlobalTheory_UnipStab_inN_one
import Theorems.hex_46.hex_f3.Thm_GlobalTheory_UnipStab_inN_mul
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_UnipStab_inN_inv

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
open GlobalTheory GlobalTheory.UnipStab
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r)
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.UnipStab
namespace _root_.GlobalTheory.UnipStab
theorem _root_.solution (s : V ≃ₗ[K] V) :
    s ∈ N.R ↔
      N.F.InN (s : V →ₗ[K] V) ∧
        N.F'.InN (s : V →ₗ[K] V) := by
  constructor
  · intro h
    unfold _root_.GlobalTheory.DegCnt.NF.R at h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨_root_.GlobalTheory.UnipStab.inN_one, _root_.GlobalTheory.UnipStab.inN_one⟩
    | mul x y _ _ hx hy =>
      exact ⟨_root_.GlobalTheory.UnipStab.inN_mul hx.1 hy.1, _root_.GlobalTheory.UnipStab.inN_mul hx.2 hy.2⟩
    | inv x _ hx => exact ⟨_root_.GlobalTheory.UnipStab.inN_inv hx.1, _root_.GlobalTheory.UnipStab.inN_inv hx.2⟩
  · intro h
    unfold _root_.GlobalTheory.DegCnt.NF.R
    exact Subgroup.subset_closure h
end _root_.GlobalTheory.UnipStab
end GlobalTheory.UnipStab
