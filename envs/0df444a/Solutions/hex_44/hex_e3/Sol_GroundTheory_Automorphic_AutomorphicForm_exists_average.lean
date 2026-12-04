-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:03:33.677949+00:00
-- url     : https://prove2.me/submissions/4c598bdf-f94b-494a-8680-ac1dc763f59d

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Theorems.hex_b2.hex_bf.Thm_GroundTheory_Automorphic_AutomorphicForm_finite_image_translates
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_7f.hex_f3.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_openSubgroup_rightInvariant
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : cuspForms K n →ₗ[ℂ] H)
    (hι : ∀ g, ∀ a ∈ centralCuspForms K n, ∀ b ∈ centralCuspForms K n,
      inner ℂ (ι (finRepCusp K n g a)) (ι (finRepCusp K n g b)) = inner ℂ (ι a) (ι b))
    (U : Submodule ℂ (cuspForms K n)) (hU : U ≤ centralCuspForms K n)
    (hUτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U) (U₀ : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n))
    (hU₀ : (U₀ : Set (AdelicGLn.FiniteAdelicGL K n)) ⊆ AdelicGLn.integralFiniteGL K n)
    {u : cuspForms K n} (hu : u ∈ U) :
    ∃ e ∈ U, (∀ h ∈ U₀, finRepCusp K n h e = e) ∧
      ∀ w ∈ centralCuspForms K n, (∀ h ∈ U₀, finRepCusp K n h w = w) →
        inner ℂ (ι u) (ι w) = inner ℂ (ι e) (ι w) := by
  classical
  set R := finRepCusp K n
  obtain ⟨U₁, -, hU₁⟩ := exists_openSubgroup_rightInvariant u.2.1.isSmooth u.2.1.isKFinite
  have hst : IsOpen (stabilizerOf R u : Set (AdelicGLn.FiniteAdelicGL K n)) :=
    Subgroup.isOpen_mono (H₁ := (U₁ : Subgroup (AdelicGLn.FiniteAdelicGL K n)))
      (fun y hy => Subtype.ext (funext fun g => hU₁ g y hy)) U₁.isOpen
  have hC : IsCompact (U₀ : Set (AdelicGLn.FiniteAdelicGL K n)) :=
    (AdelicGLn.isCompact_integralFiniteGL K n).of_isClosed_subset U₀.isClosed hU₀
  have hfin := finite_image_translates R hst hC
  set O : Finset (cuspForms K n) := hfin.toFinset with hO
  have hmemO : ∀ v, v ∈ O ↔ ∃ g ∈ (U₀ : Set (AdelicGLn.FiniteAdelicGL K n)), R g u = v := by
    intro v
    rw [hO, Set.Finite.mem_toFinset]
    rfl
  have hinj : ∀ h, Function.Injective (R h) := fun h a b hab => by
    have := congrArg (R h⁻¹) hab
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one] at this
  have hperm : ∀ h ∈ U₀, O.image (R h) = O := by
    intro h hh
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (Finset.card_image_of_injective _ (hinj h)).ge
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨g, hg, rfl⟩ := (hmemO w).1 hw
    refine (hmemO _).2 ⟨h * g, U₀.mul_mem hh hg, ?_⟩
    rw [map_mul, Module.End.mul_apply]
  have huO : u ∈ O := (hmemO u).2 ⟨1, U₀.one_mem, by rw [map_one, Module.End.one_apply]⟩
  have hN : (O.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem huO)
  have hOU : ∀ v ∈ O, v ∈ U := fun v hv => by
    obtain ⟨g, -, rfl⟩ := (hmemO v).1 hv
    exact hUτ g u hu
  refine ⟨(O.card : ℂ)⁻¹ • ∑ v ∈ O, v, U.smul_mem _ (U.sum_mem hOU), fun h hh => ?_, fun w hw hwf => ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    conv_rhs => rw [← hperm h hh]
    rw [Finset.sum_image fun a _ b _ hab => hinj h hab]
  · rw [map_smul, map_sum, inner_smul_left, sum_inner, map_inv₀, Complex.conj_natCast]
    have hterm : ∀ v ∈ O, inner ℂ (ι v) (ι w) = inner ℂ (ι u) (ι w) := by
      intro v hv
      obtain ⟨g, hg, rfl⟩ := (hmemO v).1 hv
      calc inner ℂ (ι (R g u)) (ι w) = inner ℂ (ι (R g u)) (ι (R g w)) := by rw [hwf g hg]
        _ = inner ℂ (ι u) (ι w) := hι g u (hU hu) w hw
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
end GroundTheory.Automorphic.AutomorphicForm
