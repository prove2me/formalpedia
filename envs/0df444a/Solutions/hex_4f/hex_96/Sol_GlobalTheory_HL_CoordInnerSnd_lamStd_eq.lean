-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.lamStd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:13.536875+00:00
-- url     : https://prove2.me/submissions/aa7bb644-3972-4887-8ce3-f2d126111f14

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_HL_CoordInnerSnd_h_prF_es
import Theorems.hex_eb.hex_b0.Thm_GlobalTheory_HL_CoordInnerSnd_prF_of
import Theorems.hex_7e.hex_71.Thm_GlobalTheory_HL_CoordInnerSnd_prF_es
import Theorems.hex_69.hex_9a.Thm_GlobalTheory_HL_CoordInnerSnd_sec_mkW
import Theorems.hex_86.hex_15.Thm_GlobalTheory_HL_CoordInnerSnd_mem_pre
import Theorems.hex_3f.hex_42.Thm_GlobalTheory_HL_CoordInnerSnd_mem_map_sec
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
namespace GlobalTheory.HL.CoordInnerSnd
theorem _root_.solution (L : Submodule M.L.O (H.Wb Fr.f)) :
    Fr.LamStd L = Submodule.span M.L.O (Set.range Fr.e) ⊔ L.map ((sec Fr).restrictScalars M.L.O) ⊔
      Submodule.span M.L.O (Set.range Fr.es) := by
  have hite : ∀ a b : Fin r, (if a = b then (1 : E) else 0) ∈ M.L.O := fun a b => by
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro v ⟨h1, h2, w, hw, hL⟩
    have hv : v = ∑ a, H.h v (Fr.es a) • Fr.e a + Fr.prF v + ∑ a, H.h v (Fr.e a) • Fr.es a := by
      simp only [LocNG.FrameD.prF]; abel
    rw [SetLike.mem_coe, hv]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ (⟨_, h1 a⟩ : M.L.O) (Submodule.subset_span ⟨a, rfl⟩)
    · refine ⟨_, hL, (sec_mkW Fr w).trans ?_⟩
      rw [hw]
      exact prF_of Fr _ (h_prF_e Fr v) (h_prF_es Fr v)
    · exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ (⟨_, h2 a⟩ : M.L.O) (Submodule.subset_span ⟨a, rfl⟩)
  · refine sup_le (sup_le (Submodule.span_mono ?_) ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨a, rfl⟩
      refine ⟨fun b => ?_, fun b => ?_, 0, (prF_e Fr a).symm, by simp⟩
      · rw [h_e_es]; exact hite a b
      · rw [h_ee]; exact zero_mem _
    · intro v hv
      obtain ⟨hv, h2⟩ := (mem_map_sec Fr L v).1 hv
      obtain ⟨hv, hL⟩ := (mem_pre Fr L v).1 hv
      have h1 := (mem_perpX Fr v).1 hv
      refine Submodule.subset_span ⟨fun b => ?_, fun b => ?_, ⟨v, hv⟩, (prF_of Fr v h1 h2).symm, hL⟩
      · rw [h2]; exact zero_mem _
      · rw [h1]; exact zero_mem _
    · rintro _ ⟨a, rfl⟩
      refine ⟨fun b => ?_, fun b => ?_, 0, (prF_es Fr a).symm, by simp⟩
      · rw [Fr.h_ss]; exact zero_mem _
      · rw [h_es_e]; exact hite a b
end GlobalTheory.HL.CoordInnerSnd
