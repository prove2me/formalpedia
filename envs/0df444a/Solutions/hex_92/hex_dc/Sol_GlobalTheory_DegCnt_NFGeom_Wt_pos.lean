-- Prove2me | solution 1 for GlobalTheory.DegCnt.NFGeom.Wt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:53:51.038649+00:00
-- url     : https://prove2.me/submissions/9d68c970-bf9a-4732-ba20-b929345b9ddf

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Theorems.hex_67.hex_8e.Thm_GlobalTheory_DegCnt_NFGeom_proj_zero
import Theorems.hex_90.hex_25.Thm_GlobalTheory_DegCnt_NFGeom_proj_II
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_DegCnt_NFGeom_full
import Theorems.hex_67.hex_01.Thm_P2M_GlobalTheory_DegCnt_NFGeom_mem_perp__b010c7cdb5ee
import Theorems.hex_50.hex_11.Thm_GlobalTheory_DegCnt_NFGeom_mem_perp_sup
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff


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
open Formalism.HermitianLatticeCounting.P
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.NFGeom
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r)
namespace GlobalTheory.DegCnt.NFGeom
namespace _root_.GlobalTheory.DegCnt.NFGeom
theorem _root_.solution [FiniteDimensional K V] (σ : K →+* ℂ) {x : V}
    (hx : x ∈ N.Wt) (h0 : x ≠ 0) : 0 < (σ (H.B x x)).re := by
  have hfull := _root_.GlobalTheory.DegCnt.NFGeom.full N
  unfold _root_.Formalism.HermitianLatticeCounting.S6.NFFull at hfull
  unfold _root_.GlobalTheory.DegCnt.NF.Wt at hx
  rw [_root_.GlobalTheory.DegCnt.NFGeom.mem_perp_sup] at hx
  obtain ⟨hV0, hIst⟩ := hx
  have hV0' := (_root_.GlobalTheory.DegCnt.NFGeom.mem_perp' _ _).1 hV0
  rw [_root_.GlobalTheory.HermLat.mem_perp_iff] at hIst
  refine N.posdef σ x (fun a => ?_) (fun hxX => h0 ?_)
  · rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
    · exact hV0' _ (_root_.Formalism.HermitianLatticeCounting.P.isotropicSpan_le_jointSpan_left _ _ (_root_.Formalism.HermitianLatticeCounting.P.e_mem_X _ b))
    · exact hV0' _ (_root_.Formalism.HermitianLatticeCounting.P.lastVector_mem_jointSpan_left _ _)
  · have hII := (hfull.2.2.2.2.2.1 x hxX).1 hV0'
    rw [← _root_.GlobalTheory.DegCnt.NFGeom.proj_II N hII]
    exact _root_.GlobalTheory.DegCnt.NFGeom.proj_zero N hIst
end _root_.GlobalTheory.DegCnt.NFGeom
end GlobalTheory.DegCnt.NFGeom
