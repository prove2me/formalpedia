-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.PN_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:57:42.609222+00:00
-- url     : https://prove2.me/submissions/31e6a9d9-6404-4ae1-ac48-88e683cb2458

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll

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
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (k : Type) [Field k] (d : ℕ) (y : PN k d) :
    ∃ i : Fin (d + 1), y ∈ Proj.basicOpen (homogeneousSubmodule (Fin (d + 1)) k) (X i) := by
  have htop := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (d + 1)) k)
    (fun i : Fin (d + 1) => (X i : MvPolynomial (Fin (d + 1)) k)) ?_
  · have : y ∈ (⊤ : (PN k d).Opens) := trivial
    rw [← htop] at this
    exact TopologicalSpace.Opens.mem_iSup.mp this
  intro q hq
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra! hne
  have hm0 : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
  subst hm0
  have h0 : GradedRing.proj (homogeneousSubmodule (Fin (d + 1)) k) 0 q = 0 := hq
  rw [GradedRing.proj_apply] at h0
  change ((MvPolynomial.decomposition.decompose' q 0 : homogeneousSubmodule (Fin (d + 1)) k 0) :
    MvPolynomial (Fin (d + 1)) k) = 0 at h0
  rw [MvPolynomial.decomposition.decompose'_apply, homogeneousComponent_zero, C_eq_zero] at h0
  exact (mem_support_iff.mp hm) h0
end LateralTheory.EtaleTrace.Cov
