-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.inner_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:42:22.285047+00:00
-- url     : https://prove2.me/submissions/091b1794-bef6-4110-8d6d-30fb25f627c8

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
import Theorems.hex_08.hex_10.Thm_GlobalTheory_DegCnt_InnerIndex_exists_fg_proj
import Theorems.hex_ea.hex_ef.Thm_GlobalTheory_DegCnt_InnerIndex_perp_anti
import Theorems.hex_c0.hex_b8.Thm_GlobalTheory_DegCnt_InnerIndex_rad_sup
import Theorems.hex_41.hex_21.Thm_GlobalTheory_DegCnt_InnerIndex_perp_le_sup
import Theorems.hex_5f.hex_8b.Thm_GlobalTheory_DegCnt_InnerIndex_inf_sup_eq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_2c.Thm_GlobalTheory_DegCnt_Compl_span_inf
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_DegCnt_DelScale_le_of_latMod
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_ed.hex_b6.Thm_GlobalTheory_UnimodQuot_isUnimodMod_quot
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
include hX hX' hr hr'
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution (hU : IsUnimod H Λ) :
    IsUnimodMod H (rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (Λ ⊔ rs (𝓞 K) X)) (perp H (X ⊔ X')) (X ⊓ X') := by
  have hM := isUnimodMod_quot H hU hX
  rw [inf_sup_eq H (I := X) le_rfl le_sup_left hX, sup_assoc, sup_idem]
  generalize (Λ ⊓ rs (𝓞 K) (perp H X)) ⊔ rs (𝓞 K) X = M at hM
  have hle := DelScale.le_of_latMod hM.1
  have hdec : M ≤ rs (𝓞 K) (perp H (X ⊔ X')) ⊔ rs (𝓞 K) X := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (perp_le_sup H hX hr' (hle.2 hx))
    exact Submodule.add_mem_sup ha hb
  have hsp : Submodule.span K ((rs (𝓞 K) (perp H (X ⊔ X')) ⊓ M : Submodule (𝓞 K) V) : Set V) =
      perp H (X ⊔ X') := by
    rw [inf_comm]
    exact Compl.span_inf (hM.1.2 ▸ perp_anti H le_sup_left)
  refine ⟨⟨?_, hsp⟩, ?_⟩
  · obtain ⟨N, hN, rfl⟩ := hM.1.1
    obtain ⟨G, hG, hGU, e⟩ := exists_fg_proj hN (le_sup_left.trans hdec)
    refine ⟨G, hG, ?_⟩
    rw [← e, inf_comm, sup_inf_assoc_of_le _ hGU]
    congr 1
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact (rad_sup H hX hX' hr hr' x (Submodule.mem_sup_left h1)).1 ((mem_perp_iff H _ x).1 h2)
    · intro h
      exact ⟨h.1, (mem_perp_iff H _ x).2
        ((rad_sup H hX hX' hr hr' x (Submodule.mem_sup_left h.1)).2 h)⟩
  · ext y
    rw [mem_dual_iff, hsp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← hM.2, SetLike.mem_coe, mem_dual_iff, hM.1.2]
      refine ⟨perp_anti H le_sup_left h1, fun m hm => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hdec hm)
      rw [map_add, (mem_perp_iff H _ y).1 h1 b (Submodule.mem_sup_left hb), add_zero]
      exact h2 a ⟨ha, by simpa using sub_mem hm (hle.1 hb)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx => ?_⟩
      rw [← hM.2, SetLike.mem_coe, mem_dual_iff] at h2
      exact h2.2 x hx.2
end GlobalTheory.DegCnt.InnerIndex
