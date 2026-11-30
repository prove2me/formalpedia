-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_gradedPiece_segreLift_ffac764de452
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:13.406617+00:00
-- url     : https://prove2.me/submissions/da3b949b-3c21-456d-92a7-c79a3770860b

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_b0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_segreLift_iff_cf91238de181
import Theorems.hex_08.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_segreFlat_homog_17e13d657d46
import Theorems.hex_9b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_finrank_eq_beef6e4ea699
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (F : Type*) [Field F]
variable {ι}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) (m₀ : ℕ) (m : K → ℕ) :
    Module.finrank F (gradedPiece (segreLift ι F W) (Sum.elim (fun _ => m₀) m)) =
      Module.finrank F (gradedPiece W (m + fun _ => m₀)) := by
  set H := weightedHomogeneousSubmodule F (blockWeight (segreIdx ι)) (Sum.elim (fun _ => m₀) m)
  let L₁ := (Ideal.Quotient.mkₐ F (segreLift ι F W)).toLinearMap ∘ₗ H.subtype
  let L₂ := (Ideal.Quotient.mkₐ F W).toLinearMap ∘ₗ (segreFlat ι F).toLinearMap ∘ₗ H.subtype
  have h₁ : LinearMap.range L₁ = gradedPiece (segreLift ι F W) (Sum.elim (fun _ => m₀) m) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have h₂ : LinearMap.range L₂ = gradedPiece W (m + fun _ => m₀) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, map_segreFlat_homog]
    rfl
  have hk : LinearMap.ker L₁ = LinearMap.ker L₂ := by
    ext ⟨g, hg⟩
    simp only [LinearMap.mem_ker, L₁, L₂, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact mem_segreLift_iff W hg
  rw [← h₁, ← h₂]
  exact ((L₁.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    L₂.quotKerEquivRange).finrank_eq
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
