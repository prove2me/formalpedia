-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.inf_sup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:38:17.267051+00:00
-- url     : https://prove2.me/submissions/da265f06-6c30-4bb7-9cf2-ec908d9064b7

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open GlobalTheory.UnimodQuot GlobalTheory.DegCnt.Kill
variable (H : HermSpace K V) {X X' : Submodule K V} {Λ : Submodule (𝓞 K) V}
  (hX : ∀ x ∈ X, ∀ y ∈ X, H.B x y = 0) (hX' : ∀ x ∈ X', ∀ y ∈ X', H.B x y = 0)
  (hr : ∀ x ∈ X, (∀ y ∈ X', H.B x y = 0) → x ∈ X') (hr' : ∀ x ∈ X', (∀ y ∈ X, H.B x y = 0) → x ∈ X)
omit [NumberField K] [FiniteDimensional K V]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution {U I : Submodule K V} (hIX : I ≤ X) (hIU : I ≤ U) (hI : ∀ x ∈ X, ∀ y ∈ I, H.B x y = 0) :
    rs (𝓞 K) (perp H U) ⊓ (Λ ⊔ rs (𝓞 K) X) =
      rs (𝓞 K) (perp H U) ⊓ (((Λ ⊓ rs (𝓞 K) (perp H I)) ⊔ rs (𝓞 K) I) ⊔ rs (𝓞 K) X) := by
  refine le_antisymm ?_ (inf_le_inf_left _ (sup_le (sup_le (inf_le_left.trans le_sup_left)
    (le_trans (show rs (𝓞 K) I ≤ rs (𝓞 K) X from hIX) le_sup_right)) le_sup_right))
  rintro y ⟨hy, hy'⟩
  refine ⟨hy, ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
  refine Submodule.add_mem_sup (Submodule.mem_sup_left ⟨ha, (mem_perp_iff H I a).2 fun i hi => ?_⟩) hb
  simpa [hI b hb i hi] using (mem_perp_iff H U _).1 hy i (hIU hi)
end GlobalTheory.DegCnt.InnerIndex
