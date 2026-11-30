-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFib_finite_69ce76d0caf6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:06:36.221513+00:00
-- url     : https://prove2.me/submissions/ef6035b0-45fc-491b-bb73-00eef15d59c1

import Mathlib
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Definitions.hex_7f.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeProj
import Theorems.hex_be.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_notMemB_of_notMem_brBad_918aafaa4134
import Theorems.hex_df.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_projection_zero_ne_of_notMem_bridgeBadSet_8e5524967372
import Theorems.hex_45.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brW_mem_fibre_bbdc9c27a0f4
import Theorems.hex_a3.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brW_injOn_7b708cf18d03
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
variable (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
theorem _root_.solution (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (y : Fin e → ℂ) :
    (brQ R Ψ ⁻¹' {y} \ brBad R Ψ).Finite := by
  refine Set.Finite.of_finite_image (f := brW R Ψ) ((fibreFinite K ι P e Ψ hP hΨ y).subset ?_)
    ((brW_injOn R Ψ).mono fun x hx => show _ ∧ _ from
      ⟨notMemB_of_notMem_brBad R Ψ hx.2, projection_zero_ne_of_notMem_bridgeBadSet R Ψ hx.2⟩)
  rintro _ ⟨x, hx, rfl⟩
  have := brW_mem_fibre R Ψ hP.1 hP.2.1.2.1 (projection_zero_ne_of_notMem_bridgeBadSet R Ψ hx.2)
  rwa [show brQ R Ψ x = y from hx.1] at this
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
