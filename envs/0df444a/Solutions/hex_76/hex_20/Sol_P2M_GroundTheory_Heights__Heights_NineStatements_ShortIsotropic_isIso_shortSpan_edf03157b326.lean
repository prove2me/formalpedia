-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_isIso_shortSpan_edf03157b326
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:37:51.223014+00:00
-- url     : https://prove2.me/submissions/d4d5327d-31fb-42ff-a27e-2c90626d04ea

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_bf.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_left_640f991630f6
import Theorems.hex_05.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_right_d344486cb79c
import Theorems.hex_0c.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_add_left_9c177d722982
import Theorems.hex_11.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_add_right_d8b1d4414565
import Theorems.hex_fd.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_smul_left_6fc858181623
import Theorems.hex_f2.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_smul_right_df3d2ef027d9
import Theorems.hex_87.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_oSmul_eq_c275fb9d8a56
import Theorems.hex_d0.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_eq_zero_of_short_781cd913c8dc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution (A : HermDatum Em Ψ N j) {P : Ψ → Matrix (Fin N) (Fin N) ℂ} (hP : A.IsWittPoint P)
    {vr : ℝ} (hvr : IntegralBasisBound Em vr) : A.IsIso (A.shortSpan P (Real.sqrt vr)⁻¹) := by
  have right : ∀ v ∈ {v | v ∈ A.L ∧ A.hodgeNorm P v < (Real.sqrt vr)⁻¹},
      ∀ y ∈ A.shortSpan P (Real.sqrt vr)⁻¹, hermForm Em A.H v y = 0 := by
    intro v hv y hy
    induction hy using Submodule.span_induction with
    | mem w hw => exact hermForm_eq_zero_of_short A hP hvr hv.1 hw.1 hv.2 hw.2
    | zero => exact hermForm_zero_right _ _
    | add y y' _ _ h h' => rw [hermForm_add_right, h, h', add_zero]
    | smul c y _ h => rw [oSmul_eq, hermForm_smul_right, h, mul_zero]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem v hv => exact right v hv y hy
  | zero => exact hermForm_zero_left _ _
  | add x x' _ _ h h' => rw [hermForm_add_left, h, h', add_zero]
  | smul c x _ h => rw [oSmul_eq, hermForm_smul_left, h, mul_zero]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
