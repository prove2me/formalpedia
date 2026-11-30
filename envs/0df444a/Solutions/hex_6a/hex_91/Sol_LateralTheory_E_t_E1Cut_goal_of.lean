-- Prove2me | solution 1 for LateralTheory.E.t_E1Cut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:42.188896+00:00
-- url     : https://prove2.me/submissions/3a600338-89b8-4dcd-95a6-ed0fd3f7d0d7

import Definitions.hex_c4.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEOne
import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Theorems.hex_d0.hex_d5.Thm_LateralTheory_E_t_E1Cut_eqv_iso
import Theorems.hex_2d.hex_e0.Thm_LateralTheory_E_t_E1Cut_sq
import Theorems.hex_44.hex_42.Thm_LateralTheory_E_t_E1Cut_conn_sq
import Theorems.hex_bb.hex_1a.Thm_LateralTheory_E_t_E1Cut_arr_w
import Theorems.hex_68.hex_4b.Thm_LateralTheory_E_t_E1Cut_unit_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E1Cut
namespace LateralTheory.E.t_E1Cut
theorem _root_.solution (hC : Cover) (hH : HensIdem) (hE : EqvQA) (hD : DescStep) (hL : CechLevels) : LateralTheory.E.EtaleChapterEOne := by
  intro a1 _ _ _ _ _ _ a9 _ _ b1 b2 _ b4 _ _ _ _ _ _ _ _ _ _ q A _ I _ hq i
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · have : Subsingleton A := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hq))
    have hb : Function.Bijective (Ideal.Quotient.mk I) := ⟨fun _ _ _ => Subsingleton.elim _ _, Ideal.Quotient.mk_surjective⟩
    have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk I)) := (RingEquiv.ofBijective _ hb).toCommRingCatIso.isIso_hom
    exact eqv_iso _ _ _
  have : NeZero q := ⟨hpos.ne'⟩
  have key : ∀ (m : ℕ) (B : Type) [CommRing B] (J : Ideal B),
      (∀ (C : Type) [CommRing C] (φ : B →+* C), φ.IsIntegral → Good C (J.map φ)) → IsUnit (q : B) →
      Conn _ (spMap (Ideal.Quotient.mk J)) (tw q i) ((m : ℤ) - 1) := by
    intro m
    induction m with
    | zero =>
      intro B _ J _ _
      have hs := (a9 _ (tw q i)).1
      refine ⟨fun j hj => ?_, ?_⟩
      · have := hs (sp B) j (by omega)
        have := hs (sp (B ⧸ J)) j (by omega)
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
      · have := hs (sp B) (((0 : ℕ) : ℤ) - 1) (by omega)
        exact Function.injective_of_subsingleton _
    | succ m ih =>
      intro B _ J hG hu
      obtain ⟨B', _, φ, hi, hs, hqa⟩ := hC B
      obtain ⟨⟨i1, i2, i3, i4⟩, ψ, w, hp, ⟨e0⟩⟩ := hL B B' φ J hi hs
      have d1 := b4 q (Spec.map (CommRingCat.ofHom φ)) (unit_spec hu) i
      have d2 := b4 q (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (J.map φ) φ Ideal.le_comap_map)))
        (unit_spec (by simpa using hu.map (Ideal.Quotient.mk J))) i
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 1 + 1 by push_cast; ring]
      refine (conn_sq _ w d2 d1 _).1 (hD a1 _ _ ψ _ (fun p => ?_) ?_)
      · obtain ⟨C, _, χ, hχ, ⟨e⟩⟩ := hp p
        obtain ⟨a, b, _, _, w'⟩ := arr_w e
        refine (conn_sq _ w' (eqv_iso _ _ _) (eqv_iso _ _ _) _).2 (ih C (J.map χ) (fun D _ θ hθ => ?_) (by simpa using hu.map χ))
        rw [Ideal.map_map]
        exact hG D _ (hχ.trans _ _ hθ)
      · obtain ⟨a, b, _, _, w'⟩ := arr_w e0
        intro n
        exact (sq _ w' (eqv_iso _ _ _) (eqv_iso _ _ _) n).1.2
          (hE a1 a9 b1 b2 q B' (J.map φ) hqa (hG B' φ hi) (by simpa using hu.map φ) i n)
  intro n
  exact (key (n.toNat + 2) A I (fun C _ φ h => hH A I C φ h) hq).1 n (by omega)
end LateralTheory.E.t_E1Cut
