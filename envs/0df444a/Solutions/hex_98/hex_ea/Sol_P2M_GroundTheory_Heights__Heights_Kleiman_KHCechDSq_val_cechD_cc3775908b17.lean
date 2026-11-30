-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_val_cechD_cc3775908b17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:33.868489+00:00
-- url     : https://prove2.me/submissions/3e614975-1342-47e0-947a-b32fd476c3be

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_85.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_apply_f7bba52af8b9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (n : ℕ) (φ : KH.CechC S ι M n) (X : ∀ k, Finset (ι k))
    (hX : (∀ l, (X l).Nonempty) ∧ ∑ l, ((X l).card - 1) = n + 1) :
    val S M (n + 1) (KH.cechD S ι M n φ) X = ∑ p ∈ Finset.univ.sigma X,
      if (∀ l, (rem X p l).Nonempty) ∧ ∑ l, ((rem X p l).card - 1) = n then
        sg X p • KH.cellRes S M (rem X p) X (val S M n φ (rem X p)) else 0 :=
  (dif_pos hX).trans (cechD_apply S M n φ ⟨X, hX⟩)
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
