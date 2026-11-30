-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ringHom_int_ext_b8be600fb8f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:31.131139+00:00
-- url     : https://prove2.me/submissions/e817415c-f215-4622-85ea-fe67dd5e1d5c

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {A : Type*} [CommRing A] {T : Type} (f g : MRing (stackedBlocks T) →+* A)
    (h : ∀ i, f (X i) = g (X i)) : f = g := by
  apply MvPolynomial.ringHom_ext _ h
  intro r
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, eq_intCast, eq_intCast]
end GroundTheory.Heights₂.Heights.LinearPrimeSection
