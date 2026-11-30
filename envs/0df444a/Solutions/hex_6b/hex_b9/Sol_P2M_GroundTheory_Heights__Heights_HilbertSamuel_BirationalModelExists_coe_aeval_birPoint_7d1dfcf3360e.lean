-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_aeval_birPoint_7d1dfcf3360e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:44.831464+00:00
-- url     : https://prove2.me/submissions/54f614be-b926-413e-ad0a-33dca6ef2ad8

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Theorems.hex_f1.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25
import Theorems.hex_97.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_hom_aeval_c3b1f91fcd8c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (P : Ideal (MRing ι)) [P.IsPrime]
variable {P}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
theorem _root_.solution (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) {g : MRing ι} {a : K → ℕ}
    (hg : IsMultiHomog g a) :
    ((aeval (birPoint c hc) g : fnField P) : FractionRing (MRing ι ⧸ P)) =
      aeval (coordClass P) g * ∏ k, (coordClass P ⟨k, c k⟩)⁻¹ ^ a k := by
  have h := hom_aeval (fnField P).subtype (birPoint c hc) g
  have hf : (fun p => (fnField P).subtype (birPoint c hc p)) =
      fun p => coordClass P p * (fun k => (coordClass P ⟨k, c k⟩)⁻¹) p.1 := by
    funext p
    exact div_eq_mul_inv _ _
  rw [hf] at h
  exact h.trans (aeval_scale hg (coordClass P) fun k => (coordClass P ⟨k, c k⟩)⁻¹)
end GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
