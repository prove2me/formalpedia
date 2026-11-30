-- Prove2me | solution 1 for GlobalTheory.HalfIdem.tensor_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:37:08.015361+00:00
-- url     : https://prove2.me/submissions/a02eb437-5353-4f02-bc9b-fbf14b51ab4f

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem
namespace GlobalTheory.HalfIdem
theorem _root_.solution {F A E : Type} [Field F] [CommRing A] [Algebra F A] [Field E] [Algebra F E] (δ : E) (n : ℕ)
    (h : δ ^ 2 = -(n : E)) : ((1 : A) ⊗ₜ[F] δ) * ((1 : A) ⊗ₜ[F] δ) = -(n : A ⊗[F] E) := by
  have h := congrArg (Algebra.TensorProduct.includeRight : E →ₐ[F] A ⊗[F] E) h
  rw [pow_two, map_mul, map_neg, map_natCast] at h
  exact h
end GlobalTheory.HalfIdem
