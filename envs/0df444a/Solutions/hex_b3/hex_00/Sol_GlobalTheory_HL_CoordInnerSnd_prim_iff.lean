-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.prim_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:18.134243+00:00
-- url     : https://prove2.me/submissions/a5c3229e-ee2d-4e6c-b44a-0a40c0ff6c23

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_59.hex_a7.Thm_GlobalTheory_HL_CoordInnerSnd_h_smul_right
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_HL_CoordInnerSnd_h_add_right
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_eq
import Theorems.hex_86.hex_15.Thm_GlobalTheory_HL_CoordInnerSnd_mem_pre
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_HL_CoordInnerSnd_coe_mem_pre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
namespace GlobalTheory.HL.CoordInnerSnd
theorem _root_.solution (hcj : ∀ x ∈ M.L.O, M.L.cj x ∈ M.L.O) (hpir : IsPrincipalIdealRing M.L.O)
    (hT : Fr.T ≠ 0) (L : Submodule M.L.O (H.Wb Fr.f))
    (hsd : ∀ x : ↥(H.perp (H.X Fr.f)),
      H.mkW Fr.f x ∈ L ↔ ∀ y : ↥(H.perp (H.X Fr.f)), H.mkW Fr.f y ∈ L → H.h x y ∈ M.L.O)
    (hz : H.mkW Fr.f ⟨Fr.z, z_perp Fr⟩ ∈ L) :
    (∀ (c : M.L.O) (y : ↥(H.perp (H.X Fr.f))), H.mkW Fr.f y ∈ L →
      H.mkW Fr.f ⟨Fr.z, z_perp Fr⟩ = (c : E) • H.mkW Fr.f y → IsUnit c) ↔
    ∃ y ∈ pre Fr L, H.h Fr.z y = 1 := by
  constructor
  · intro hp
    let I : Ideal M.L.O :=
      { carrier := {c | ∃ y ∈ pre Fr L, H.h Fr.z y = (c : E)}
        zero_mem' := ⟨0, zero_mem _, h_swap_zero (H.h_zero_left _)⟩
        add_mem' := by
          rintro a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩
          exact ⟨y + y', add_mem hy hy', by rw [h_add_right, ha, hb]; rfl⟩
        smul_mem' := by
          rintro a b ⟨y, hy, hb⟩
          refine ⟨(⟨M.L.cj a, hcj _ a.2⟩ : M.L.O) • y, Submodule.smul_mem _ _ hy, ?_⟩
          change H.h Fr.z (M.L.cj a • y) = (a : E) * b
          rw [h_smul_right, M.L.cj_cj, hb] }
    obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal I).principal
    have hmul : ∀ y : ↥(H.perp (H.X Fr.f)), H.mkW Fr.f y ∈ L → ∃ b : M.L.O, (b : E) * c = H.h Fr.z y := by
      intro y hy
      have hI : (⟨_, (hsd _).1 hz y hy⟩ : M.L.O) ∈ I := ⟨y, (coe_mem_pre Fr L y).2 hy, rfl⟩
      rw [hc] at hI
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hI
      exact ⟨b, congrArg Subtype.val hb⟩
    obtain ⟨a, ha⟩ := hmul _ hz
    have hzz : H.h Fr.z Fr.z = -(algebraMap F E Fr.T) := Fr.h_zz
    have hu : (-(algebraMap F E Fr.T⁻¹) * a) * (c : E) = 1 := by
      rw [mul_assoc, ha]
      change _ * H.h Fr.z Fr.z = 1
      rw [hzz, neg_mul_neg, ← map_mul, inv_mul_cancel₀ hT, map_one]
    set u : E := -(algebraMap F E Fr.T⁻¹) * a
    have huz : H.mkW Fr.f (u • ⟨Fr.z, z_perp Fr⟩) ∈ L := by
      refine (hsd _).2 fun y hy => ?_
      obtain ⟨b, hb⟩ := hmul y hy
      change H.h (u • Fr.z) y ∈ _
      rw [H.h_smul_left, ← hb, mul_left_comm, hu, mul_one]
      exact b.2
    have hunit := hp c _ huz (by rw [map_smul, smul_smul, mul_comm, hu, one_smul])
    have h1 : (1 : M.L.O) ∈ I := by
      rw [hc]
      exact (Ideal.eq_top_iff_one _).1 (Ideal.span_singleton_eq_top.2 hunit)
    exact h1
  · rintro ⟨y0, hy0, h1⟩ c y hy hzy
    obtain ⟨hy0, hL⟩ := (mem_pre Fr L y0).1 hy0
    rw [← map_smul, mkW_eq] at hzy
    have h2 : hl H y0 (Fr.z - (c : E) • (y : V)) = 0 := h_swap_zero (hy0 _ hzy)
    rw [map_sub, map_smul, hl_apply, hl_apply, h1, sub_eq_zero] at h2
    exact IsUnit.of_mul_eq_one (⟨_, (hsd y).1 hy ⟨y0, hy0⟩ hL⟩ : M.L.O) (Subtype.ext h2.symm)
end GlobalTheory.HL.CoordInnerSnd
