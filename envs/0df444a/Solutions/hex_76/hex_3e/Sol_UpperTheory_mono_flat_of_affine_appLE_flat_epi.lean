-- Prove2me | solution 1 for UpperTheory.mono_flat_of_affine_appLE_flat_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:37:24.354086+00:00
-- url     : https://prove2.me/submissions/50b17614-bc69-4bbd-b17b-ea23860c3434

import Mathlib
import Definitions.hex_1b.hex_d9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoFlatOfAffineAppLEFlatEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
private theorem restrict_comm {N Y : Scheme.{0}} (m : N ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (m ⁻¹ᵁ V)) (hle : m ⁻¹ᵁ V ≤ m ⁻¹ᵁ V) :
    (m ∣_ V) ≫ hV.isoSpec.hom = hW.isoSpec.hom ≫ Spec.map (m.appLE V (m ⁻¹ᵁ V) hle) := by
  rw [← cancel_epi hW.isoSpec.inv, ← cancel_mono hV.isoSpec.inv, ← cancel_mono V.ι]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    IsAffineOpen.isoSpec_inv_ι, morphismRestrict_ι]
  rw [IsAffineOpen.SpecMap_appLE_fromSpec m hV hW hle, ← IsAffineOpen.isoSpec_inv_ι, Category.assoc]
private theorem prop_restrict (Q : MorphismProperty Scheme.{0}) [Q.RespectsIso]
    {N Y : Scheme.{0}} (m : N ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (m ⁻¹ᵁ V)) (hle : m ⁻¹ᵁ V ≤ m ⁻¹ᵁ V)
    (h : Q (Spec.map (m.appLE V (m ⁻¹ᵁ V) hle))) : Q (m ∣_ V) := by
  rw [← MorphismProperty.cancel_right_of_respectsIso Q _ hV.isoSpec.hom,
    restrict_comm m V hV hW hle, MorphismProperty.cancel_left_of_respectsIso Q]
  exact h
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
namespace UpperTheory
theorem _root_.solution :
    ∀ {N Y P : Scheme.{0}} (f : Y ⟶ P) [IsAffineHom f] (f' : N ⟶ P) [IsAffineHom f']
        (m : N ⟶ Y), m ≫ f = f' →
        (∀ (U : P.Opens), IsAffineOpen U → ∀ hle : f' ⁻¹ᵁ U ≤ m ⁻¹ᵁ (f ⁻¹ᵁ U),
          (m.appLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ U) hle).hom.Flat ∧ Epi (m.appLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ U) hle)) →
        Mono m ∧ Flat m := by
  intro N Y P f _ f' _ m hm H
  subst hm
  have hcov : ⨆ U : P.affineOpens, f ⁻¹ᵁ (U : P.Opens) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  refine ⟨?_, ?_⟩
  · change MorphismProperty.monomorphisms Scheme m
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.monomorphisms Scheme) _ hcov]
    intro U
    obtain ⟨-, hep⟩ := H U.1 U.2 le_rfl
    refine prop_restrict (MorphismProperty.monomorphisms Scheme) m _ (U.2.preimage f)
      (U.2.preimage (m ≫ f)) le_rfl ?_
    haveI : Epi (m.appLE (f ⁻¹ᵁ U.1) (m ⁻¹ᵁ (f ⁻¹ᵁ U.1)) le_rfl) := hep
    haveI := op_mono_of_epi (m.appLE (f ⁻¹ᵁ U.1) (m ⁻¹ᵁ (f ⁻¹ᵁ U.1)) le_rfl)
    exact Functor.map_mono Scheme.Spec (m.appLE (f ⁻¹ᵁ U.1) (m ⁻¹ᵁ (f ⁻¹ᵁ U.1)) le_rfl).op
  · haveI : IsZariskiLocalAtTarget @Flat.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{0}) (Q := RingHom.Flat)
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) _ hcov]
    intro U
    obtain ⟨hfl, -⟩ := H U.1 U.2 le_rfl
    have hV : IsAffineOpen (f ⁻¹ᵁ U.1) := U.2.preimage f
    have hW : IsAffineOpen (m ⁻¹ᵁ (f ⁻¹ᵁ U.1)) := U.2.preimage (m ≫ f)
    have e := restrict_comm m _ hV hW le_rfl
    haveI : Flat (Spec.map (m.appLE (f ⁻¹ᵁ U.1) (m ⁻¹ᵁ (f ⁻¹ᵁ U.1)) le_rfl)) :=
      HasRingHomProperty.Spec_iff.mpr hfl
    have e' : m ∣_ (f ⁻¹ᵁ U.1) =
        hW.isoSpec.hom ≫ Spec.map (m.appLE _ _ le_rfl) ≫ hV.isoSpec.inv := by
      rw [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e']
    infer_instance
end UpperTheory
