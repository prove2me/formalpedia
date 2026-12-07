-- Prove2me | solution 1 for GlobalTheory.LieIndex.detSpan_le_idx_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:21.148886+00:00
-- url     : https://prove2.me/submissions/8fc7cdcb-665c-49cd-a8b0-17d67d7173f6

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_d1.hex_34.Thm_GlobalTheory_LieIndex_le_colon_smul
import Theorems.hex_aa.hex_d2.Thm_GlobalTheory_LieIndex_detSpan_mono
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_LieIndex_fg_detSpan
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.LieIndex
theorem _root_.solution (m : ℕ) {L N : Submodule (𝓞 K) V} (h : N ≤ L) (hL : L.FG)
    (hr : Module.finrank K (Submodule.span K (L : Set V)) ≤ m) : detSpan K m N ≤ idx K m L N • detSpan K m L := by
  haveI : Module.Finite K (Submodule.span K (L : Set V)) := by
    obtain ⟨S, rfl⟩ := hL
    rw [Submodule.span_span_of_tower]
    exact Module.Finite.span_of_finite K S.finite_toSet
  obtain ⟨ω, hω⟩ := (finrank_le_one_iff (K := K) (V := ⋀[K]^m (Submodule.span K (L : Set V)))).1 (by
    rw [exteriorPower.finrank_eq]
    rcases hr.eq_or_lt with e | e
    · rw [e, Nat.choose_self]
    · rw [Nat.choose_eq_zero_of_lt e]
      exact zero_le_one)
  refine le_colon_smul (detSpan_mono m h) (fg_detSpan m hL)
    (exteriorPower.map m (Submodule.span K (L : Set V)).subtype ω) fun b hb => ?_
  have : detSpan K m L ≤ (LinearMap.range (exteriorPower.map m (Submodule.span K (L : Set V)).subtype)).restrictScalars
      (𝓞 K) := Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨exteriorPower.ιMulti K m fun k => ⟨y k, Submodule.subset_span (hy k)⟩, by
      rw [exteriorPower.map_apply_ιMulti]; rfl⟩)
  obtain ⟨z, rfl⟩ := this hb
  obtain ⟨c, rfl⟩ := hω z
  exact ⟨c, (map_smul _ _ _).symm⟩
end GlobalTheory.LieIndex
