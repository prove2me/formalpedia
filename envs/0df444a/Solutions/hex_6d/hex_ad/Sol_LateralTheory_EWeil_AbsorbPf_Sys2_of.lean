-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf.Sys2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:39:26.487156+00:00
-- url     : https://prove2.me/submissions/3fa6d09c-e0da-4371-89e4-23983a021e1f

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Theorems.hex_5d.hex_4c.Thm_LateralTheory_EWeil_AbsorbPf_et_comp
import Theorems.hex_a6.hex_24.Thm_LateralTheory_EWeil_AbsorbPf_et_id
import Theorems.hex_8d.hex_42.Thm_LateralTheory_EWeil_AbsorbPf_comp_val
import Theorems.hex_b9.hex_6f.Thm_LateralTheory_EWeil_AbsorbPf_id_val
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_45.hex_8d.Thm_LateralTheory_E_ColimPf_et_comp
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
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


attribute [local simp] LateralTheory.EWeil.AbsorbPf.comp_val
attribute [local simp] LateralTheory.EWeil.AbsorbPf.id_val

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf
namespace LateralTheory.EWeil.AbsorbPf
theorem _root_.solution (hM : Model) (hP : Pair) (hC : Coeq) : LateralTheory.E.AbsorbPf.Sys2 := by
  intro A Ω _ ι
  obtain ⟨N, M, tM, hEt, hmod⟩ := hM A

  have into : ∀ (B : CommRingCat.{0}) (g : A ⟶ B), Et g → ∀ φB : B →+* Ω, φB.comp g.hom = ι →
      ∃ (X : Obj ι M tM) (e : B ≅ M X.n), g ≫ e.hom = tM X.n ∧ X.φ.comp e.hom.hom = φB := by
    intro B g hg φB hφB
    obtain ⟨n, e, he⟩ := hmod B g hg
    refine ⟨⟨n, φB.comp e.inv.hom, ?_⟩, e, he, ?_⟩
    · have h1 : (φB.comp e.inv.hom).comp (g ≫ e.hom).hom = φB.comp (g ≫ e.hom ≫ e.inv).hom := by
        simp only [CommRingCat.hom_comp, RingHom.comp_assoc]
      rw [← he, h1, Iso.hom_inv_id, Category.comp_id, hφB]
    · show (φB.comp e.inv.hom).comp e.hom.hom = φB
      rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, RingHom.comp_id]
  haveI : IsFilteredOrEmpty (Obj ι M tM) := by
    refine ⟨?_, ?_⟩
    · intro X Y
      obtain ⟨E, gE, φE, p, q, hE, hφE, hp, hq, hpφ, hqφ⟩ :=
        hP A (M X.n) (M Y.n) Ω ι (tM X.n) (tM Y.n) (hEt _) (hEt _) X.φ Y.φ X.hφ Y.hφ
      obtain ⟨Z, e, he, heφ⟩ := into E gE hE φE hφE
      refine ⟨Z, (⟨p ≫ e.hom, ?_, ?_⟩ : Hm X Z), (⟨q ≫ e.hom, ?_, ?_⟩ : Hm Y Z), trivial⟩
      · rw [← Category.assoc, hp, he]
      · rw [CommRingCat.hom_comp, ← RingHom.comp_assoc, heφ, hpφ]
      · rw [← Category.assoc, hq, he]
      · rw [CommRingCat.hom_comp, ← RingHom.comp_assoc, heφ, hqφ]
    · intro X Y f g
      obtain ⟨E, gE, φE, w, hE, hφE, hw, hwφ, huv⟩ :=
        hC A (M X.n) (M Y.n) Ω ι (tM X.n) (tM Y.n) (hEt _) (hEt _) X.φ Y.φ X.hφ Y.hφ
          (show Hm X Y from f).1 (show Hm X Y from g).1 (show Hm X Y from f).2.1 (show Hm X Y from g).2.1
          (show Hm X Y from f).2.2 (show Hm X Y from g).2.2
      obtain ⟨Z, e, he, heφ⟩ := into E gE hE φE hφE
      refine ⟨Z, (⟨w ≫ e.hom, ?_, ?_⟩ : Hm Y Z), ?_⟩
      · rw [← Category.assoc, hw, he]
      · rw [CommRingCat.hom_comp, ← RingHom.comp_assoc, heφ, hwφ]
      · apply Subtype.ext
        show (show Hm X Y from f).1 ≫ (w ≫ e.hom) = (show Hm X Y from g).1 ≫ (w ≫ e.hom)
        rw [← Category.assoc, huv, Category.assoc]
  haveI : Nonempty (Obj ι M tM) := by
    obtain ⟨X, _, _, _⟩ := into A (𝟙 A) (et_id A) ι (by simp)
    exact ⟨X⟩
  haveI : IsFiltered (Obj ι M tM) := {}
  let D : Obj ι M tM ⥤ CommRingCat.{0} := Dfun
  let t : (Functor.const (Obj ι M tM)).obj A ⟶ D :=
    { app := fun X => tM X.n
      naturality := by
        intro X Y f
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        exact ((show Hm X Y from f).2.1).symm }
  refine ⟨Obj ι M tM, inferInstance, inferInstance, D, t, fun X => X.φ, fun X => hEt X.n, fun X => X.hφ,
    fun X Y f => (show Hm X Y from f).2.2, ?_, ?_⟩
  · intro B g hg φB hφB
    obtain ⟨X, e, he, heφ⟩ := into B g hg φB hφB
    exact ⟨X, e.hom, he, heφ⟩
  · intro X B g hg φB hφB
    let g' : M X.n ⟶ B := g
    have hg' : Et g' := hg
    have hφB' : φB.comp g'.hom = X.φ := hφB
    have hφ' : φB.comp (tM X.n ≫ g').hom = ι := by
      rw [CommRingCat.hom_comp, ← RingHom.comp_assoc, hφB', X.hφ]
    obtain ⟨Y, e, he, heφ⟩ := into B (tM X.n ≫ g') (et_comp (hEt _) hg') φB hφ'
    refine ⟨Y, (⟨g' ≫ e.hom, by rw [← Category.assoc, he], ?_⟩ : Hm X Y), e.hom, rfl⟩
    rw [CommRingCat.hom_comp, ← RingHom.comp_assoc, heφ, hφB']
end LateralTheory.EWeil.AbsorbPf
