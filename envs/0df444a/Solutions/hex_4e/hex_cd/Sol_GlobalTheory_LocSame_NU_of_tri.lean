-- Prove2me | solution 1 for GlobalTheory.LocSame.NU_of_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:55:50.088045+00:00
-- url     : https://prove2.me/submissions/52ec389d-4c2c-4b2f-a429-97b662142eab

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatumStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_b6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatPassesToLocalCongruenceStatement
import Definitions.hex_22.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermsSameDoubleCosetSameLocalData
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_LocSame_span_eq_of_tri
import Theorems.hex_51.hex_f7.Thm_GlobalTheory_LocSame_img_cs
import Theorems.hex_0c.hex_80.Thm_GlobalTheory_LocSame_X_eq_of_tri
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSame
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {r : ℕ}
namespace GlobalTheory.LocSame
theorem _root_.solution (H : HermSp M V) {f g : Fin (r + 1) → V} (h : Tri E f g) {u : V ≃ₗ[E] V}
    (hu : u ∈ NU H f) : u ∈ NU H g := by
  obtain ⟨hU, h1, h2⟩ := hu
  have hX := X_eq_of_tri H h
  refine ⟨hU, fun a => ?_, fun v hv => ?_⟩
  · have hsp : Submodule.span E ((fun b : Fin r => g b.castSucc) '' {b | b < a}) =
        Submodule.span E (f '' {c | c.val < a.val}) := by
      rw [show {b : Fin r | b < a} = {b | b.val < a.val} from rfl, img_cs g a.val a.isLt.le,
        span_eq_of_tri h]
    rw [hsp]
    obtain ⟨A, hA, hc⟩ := h
    rw [hc a.castSucc, map_sum]
    have e : ∑ c, u (A c a.castSucc • f c) - ∑ c, A c a.castSucc • f c =
        ∑ c, A c a.castSucc • (u (f c) - f c) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, smul_sub]
    rw [e]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hca : a.castSucc < c
    · rw [hA.1 c a.castSucc hca, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have hcv : c.val ≤ a.val := by
        have h' := Fin.le_iff_val_le_val.1 (not_lt.1 hca)
        rwa [Fin.coe_castSucc] at h'
      have hcr : c.val < r := lt_of_le_of_lt hcv a.isLt
      have hfc := h1 ⟨c.val, hcr⟩
      have ecs : (⟨c.val, hcr⟩ : Fin r).castSucc = c := Fin.ext rfl
      rw [ecs, show {b : Fin r | b < ⟨c.val, hcr⟩} = {b | b.val < c.val} from rfl,
        img_cs f c.val hcr.le] at hfc
      refine Submodule.span_mono (Set.image_mono fun x hx => ?_) hfc
      have hx' : x.val < c.val := hx
      show x.val < a.val
      omega
  · rw [← hX] at hv ⊢
    exact h2 v hv
end GlobalTheory.LocSame
