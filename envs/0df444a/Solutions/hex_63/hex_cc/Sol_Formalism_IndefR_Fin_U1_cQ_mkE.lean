-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.cQ_mkE
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:30:19.200158+00:00
-- url     : https://prove2.me/submissions/023c5a7b-a990-48ab-a973-22d7c85b6c29

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]
variable (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (hδ0 : δ ≠ 0) (h2 : Module.finrank F E = 2)
variable (R : Type) [CommRing R] [Algebra F R]
theorem _root_.solution (a b : R) : cQ σ δ hδ hδ0 h2 R (mkE δ R a b) = b  := by
  have key : ∀ a b : R, mkE δ R a b = a • bR σ δ hδ hδ0 h2 R 0 + b • bR σ δ hδ hδ0 h2 R 1 := by
    intro a b
    simp [mkE, bR, Algebra.TensorProduct.basis_apply, bE, TensorProduct.smul_tmul']
  unfold cQ
  rw [key]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

