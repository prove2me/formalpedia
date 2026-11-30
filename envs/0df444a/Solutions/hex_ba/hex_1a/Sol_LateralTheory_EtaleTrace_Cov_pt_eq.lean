-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:37.493491+00:00
-- url     : https://prove2.me/submissions/a9de9a70-8230-46b8-ac1c-b6ef7edc80ba

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
import Theorems.hex_d4.hex_b5.Thm_LateralTheory_EtaleTrace_Cov_pn_nbhd
import Theorems.hex_36.hex_35.Thm_LateralTheory_EtaleTrace_Cov_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (w : Fin (N + 1) → X.functionField)
    (U U' : X.Opens) (πU : U.toScheme ⟶ PN k N) (πU' : U'.toScheme ⟶ PN k N)
    (hG : GenOn p w U πU) (hG' : GenOn p w U' πU') (hη : genericPoint X ∈ U) (hη' : genericPoint X ∈ U') :
    πU ⟨genericPoint X, hη⟩ = πU' ⟨genericPoint X, hη'⟩ := by
  refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun s hs => ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨n, hn, F, hF, hyF, hFW⟩ := pn_nbhd _ ⟨s, hs⟩ h
    exact hFW (transfer p w U U' πU πU' hG hG' hη hη' hn F hF hyF)
  · obtain ⟨n, hn, F, hF, hyF, hFW⟩ := pn_nbhd _ ⟨s, hs⟩ h
    exact hFW (transfer p w U' U πU' πU hG' hG hη' hη hn F hF hyF)
end LateralTheory.EtaleTrace.Cov
