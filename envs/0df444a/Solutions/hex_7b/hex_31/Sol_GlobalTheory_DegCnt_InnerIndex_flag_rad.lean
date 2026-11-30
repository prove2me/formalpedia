-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.flag_rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:36.857197+00:00
-- url     : https://prove2.me/submissions/fedf2dd5-0848-488f-bc82-f6868605e495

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
import Theorems.hex_a7.hex_25.Thm_GlobalTheory_DegCnt_FrameCramer_e_mem
import Theorems.hex_dc.hex_08.Thm_GlobalTheory_DegCnt_FrameCramer_exists_coord
import Theorems.hex_b5.hex_33.Thm_GlobalTheory_DegCnt_Kill_X_le
import Theorems.hex_f0.hex_fa.Thm_GlobalTheory_DegCnt_Kill_Xa_le
import Theorems.hex_3c.hex_c1.Thm_GlobalTheory_DegCnt_Kill_iso_Xa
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
open GlobalTheory.DegCnt.Kill GlobalTheory.DegCnt.FrameCramer
variable {H : HermSpace K V} {r : ℕ}
omit [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution (F F' : FlagD H r) {j : ℕ} (hj : j ≤ r) (hD : Dl F F' j (hj.trans (Nat.le_succ r)) ≠ 0)
    (h : ∀ a : Fin r, j ≤ a.val → ∃ c : K, F.e a.castSucc = c • F'.e a.castSucc) :
    ∀ x ∈ F.X, (∀ y ∈ F'.X, H.B x y = 0) → x ∈ F'.X := by
  intro x hx h0
  obtain ⟨y, hy, i, -, hi, rfl⟩ := X_le F F' j h x hx
  obtain ⟨c, -, rfl⟩ := exists_coord F hj le_rfl hy
  have : c = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hD (funext fun b => ?_)
    have hb := Xa_le F' j (e_mem F' hj b)
    have := h0 _ hb
    rw [map_add, LinearMap.add_apply, iso_Xa F' hi hb, add_zero] at this
    simpa [Matrix.vecMul, dotProduct, Zhat] using this
  simpa [this] using hi
end GlobalTheory.DegCnt.InnerIndex
