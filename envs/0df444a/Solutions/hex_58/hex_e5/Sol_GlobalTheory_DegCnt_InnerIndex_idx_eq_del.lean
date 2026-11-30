-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.idx_eq_del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:07.167017+00:00
-- url     : https://prove2.me/submissions/49c0da8b-5cd7-4ddb-af51-34ce73f476bc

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
import Theorems.hex_09.hex_ca.Thm_P2M_GlobalTheory_DegCnt_InnerIndex_gidx_of_le__68728b2cdd38
import Theorems.hex_04.hex_4e.Thm_GlobalTheory_DegCnt_InnerIndex_latMod_inf
import Theorems.hex_ea.hex_ef.Thm_GlobalTheory_DegCnt_InnerIndex_perp_anti
import Theorems.hex_c0.hex_b8.Thm_GlobalTheory_DegCnt_InnerIndex_rad_sup
import Theorems.hex_6d.hex_e3.Thm_GlobalTheory_DegCnt_InnerIndex_rad_perp
import Theorems.hex_5f.hex_8b.Thm_GlobalTheory_DegCnt_InnerIndex_inf_sup_eq
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_DegCnt_InnerIndex_inner_unimod
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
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
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hU : IsUnimod H Λ) {U I : Submodule K V}
    (eU : U = X ⊔ X') (eI : I = X ⊓ X') {M : Submodule (𝓞 K) V}
    (eM : M = (Λ ⊓ rs (𝓞 K) (perp H I)) ⊔ rs (𝓞 K) I) :
    rs (𝓞 K) (perp H U) ⊓ (Λ ⊔ rs (𝓞 K) X) = rs (𝓞 K) (perp H U) ⊓ (M ⊔ rs (𝓞 K) X) ∧
    idx (rs (𝓞 K) (perp H U) ⊓ (M ⊔ rs (𝓞 K) X)) (M ⊓ rs (𝓞 K) (perp H U)) ≠ 0 ∧
    (idx (rs (𝓞 K) (perp H U) ⊓ (M ⊔ rs (𝓞 K) X)) (M ⊓ rs (𝓞 K) (perp H U)) : ℝ) =
      del H (M ⊓ rs (𝓞 K) (perp H U)) := by
  subst eU eI
  have e := inf_sup_eq H (Λ := Λ) (X := X) (U := X ⊔ X') (I := X ⊓ X') inf_le_left
    (inf_le_left.trans le_sup_left) (fun x hx y hy => hX x hx y hy.1)
  rw [← eM] at e
  have hL := inner_unimod H hX hX' hr hr' hU
  rw [e] at hL
  have hM := isUnimodMod_quot H hU (I := X ⊓ X') fun x hx y hy => hX x hx.1 y hy.1
  rw [← eM] at hM
  have hIU : X ⊓ X' ≤ X ⊔ X' := inf_le_left.trans le_sup_left
  have hrad := rad_sup H hX hX' hr hr'
  have hIP : X ⊓ X' ≤ perp H (X ⊔ X') := fun x hx => (mem_perp_iff H _ x).2 ((hrad x (hIU hx)).2 hx)
  obtain ⟨-, h2, h3, -⟩ := DelScale.main K V H hK _ _ _ _ hIP (rad_perp H hIU hrad) hL.1
    (latMod_inf hM.1 hIP (perp_anti H hIU))
  have hle : M ⊓ rs (𝓞 K) (perp H (X ⊔ X')) ≤ rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (M ⊔ rs (𝓞 K) X) :=
    le_inf inf_le_right (inf_le_left.trans le_sup_left)
  rw [gidx_of_le' hle] at h2 h3
  have h4 : del H (rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (M ⊔ rs (𝓞 K) X)) = 1 := by
    simp [del, gidx, idx, hL.2]
  refine ⟨e, by exact_mod_cast h2.ne', by rw [h3, h4, mul_one]⟩
end GlobalTheory.DegCnt.InnerIndex
