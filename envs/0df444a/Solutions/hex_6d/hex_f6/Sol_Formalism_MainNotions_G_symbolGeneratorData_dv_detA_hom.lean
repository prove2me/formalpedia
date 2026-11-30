-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_detA_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:40:45.269421+00:00
-- url     : https://prove2.me/submissions/310e8685-00c9-4239-a427-a7e5afb12741

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_50.hex_61.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_iff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {r : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (A : Fin r → ι) : letterDeterminant R A ∈ Pol R r (dv_eA A) := by
  rw [dv_pol_iff]
  unfold letterDeterminant
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro σ _
  have h1 : IsWeightedHomogeneous (letterWeight (ι := ι) (n := r))
      (∏ i : Fin r, (Matrix.of fun i j : Fin r => (X (A i, j) : MvPolynomial (ι × Fin r) R)) (σ i) i)
      (∑ i : Fin r, (Pi.single (A (σ i)) 1 : ι → ℕ)) := by
    apply IsWeightedHomogeneous.prod
    intro i _
    exact isWeightedHomogeneous_X R (letterWeight (ι := ι) (n := r)) (A (σ i), i)
  have h2 : (∑ i : Fin r, (Pi.single (A (σ i)) 1 : ι → ℕ)) = dv_eA A := by
    unfold dv_eA
    exact Equiv.sum_comp σ (fun l => (Pi.single (A l) 1 : ι → ℕ))
  rw [h2] at h1
  intro m hm
  apply h1
  intro h0
  apply hm
  rw [coeff_smul, h0, smul_zero]
end Formalism.MainNotions.G.symbolGeneratorData
