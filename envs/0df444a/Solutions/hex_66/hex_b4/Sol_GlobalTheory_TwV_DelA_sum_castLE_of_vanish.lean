-- Prove2me | solution 1 for GlobalTheory.TwV.DelA.sum_castLE_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:17:03.2041+00:00
-- url     : https://prove2.me/submissions/326a9a0d-e6c9-4b4d-98a4-90b57fef7ed3

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_60.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MvPolynomial
theorem _root_.solution {M : Type} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b) (F : Fin b → M)
    (hF : ∀ r : Fin b, a ≤ r.1 → F r = 0) : ∑ r, F r = ∑ r : Fin a, F (Fin.castLE h r) := by
  classical
  rw [show (∑ r : Fin a, F (Fin.castLE h r)) =
      ∑ r ∈ Finset.univ.map ⟨Fin.castLE h, Fin.castLE_injective h⟩, F r by
    rw [Finset.sum_map]; rfl]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  apply hF
  by_contra hlt
  push_neg at hlt
  exact hr (Finset.mem_map.2 ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
