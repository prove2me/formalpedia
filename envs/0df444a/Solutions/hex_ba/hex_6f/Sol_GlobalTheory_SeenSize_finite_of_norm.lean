-- Prove2me | solution 1 for GlobalTheory.SeenSize.finite_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:19:11.256612+00:00
-- url     : https://prove2.me/submissions/b86dff15-2d77-4190-b218-cbb8b9cd7d0d

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
variable {D : D7}
namespace GlobalTheory.SeenSize
theorem _root_.solution {x : D.host.F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 D.host.F) => ‖algebraMap D.host.F (Fv D.host.F v) x‖₊).Finite := by
  have h := (FinitePlace.hasFiniteMulSupport hx).preimage
    (f := FinitePlace.equivHeightOneSpectrum.symm) (Equiv.injective _).injOn
  refine h.subset fun v hv h1 => hv ?_
  have h2 : FinitePlace.mk v x = 1 := h1
  rw [FinitePlace.mk_apply] at h2
  exact NNReal.eq h2
end GlobalTheory.SeenSize
