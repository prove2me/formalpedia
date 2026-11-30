-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_whc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:33:34.073445+00:00
-- url     : https://prove2.me/submissions/8ea85a4d-e7f4-47ab-bec5-fcda76ec1ae8

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_50.hex_61.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_iff
import Theorems.hex_e8.hex_5f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_comp_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_28.hex_6f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_eq_sum_multidegree_components
import Theorems.hex_02.hex_38.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_homogeneous_component_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (φ ψ : MvPolynomial (ι × Fin n) R) (e d : ι → ℕ) (hφ : φ ∈ Pol R n e) :
    weightedHomogeneousComponent (letterWeight (ι := ι) (n := n)) (e + d) (φ * ψ) = φ * multidegreeComponent d ψ := by
  have hφ' := (dv_pol_iff φ e).1 hφ
  conv_lhs => rw [eq_sum_multidegree_components ψ, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single d]
  · exact (hφ'.mul ((dv_pol_iff _ _).1 (homogeneous_component_mem d ψ))).weightedHomogeneousComponent_same
  · intro b _ hb
    refine (hφ'.mul ((dv_pol_iff _ _).1 (homogeneous_component_mem b ψ))).weightedHomogeneousComponent_ne _ ?_
    intro h
    exact hb (add_left_cancel h).symm
  · intro h
    rw [dv_comp_zero ψ d (fun m hm he => h ((@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).2 ⟨m, hm, he⟩)), mul_zero, map_zero]
end Formalism.MainNotions.G.symbolGeneratorData
