-- Prove2me | solution 1 for GlobalTheory.StdIsom.isDec_rescale
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:44.262542+00:00
-- url     : https://prove2.me/submissions/f247d6c6-b3c5-4509-a2ce-cbd45198dc0a

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_45.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianStdIsometryOfRationalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdIsom
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
variable {D : D7}
theorem solution {Y X X' : HSp D} {ι : X'.V →ₗ[D.host.E] Y.V} {a ρ : ℕ} {z : Fin a → Y.V} {c : D.host.E}
    {e f : Fin ρ → Y.V} (h : IsDec Y X' ι z c e f) (φ : X.V →ₗ[D.host.E] X'.V) (hφ : HSpace.IsIsomEmb X X' φ)
    (hr : X.rank = X'.rank) (π : D.host.E) :
    IsDec Y X (ι ∘ₗ φ) (fun i => π • z i) (c * (π * star π)) e f := by
  exact {
    isom x y := (h.isom _ _).trans (hφ x y)
    a_le := h.a_le
    rank := by rw [hr, h.rank]
    z_norm i := by
      have := h.z_norm i
      simp only [HSpace.hD, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
        starRingEnd_apply] at this ⊢
      rw [this]; ring
    z_X i x := by
      have := h.z_X i (φ x)
      simp only [HSpace.hD, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply] at this ⊢
      rw [this, mul_zero]
    ee := h.ee
    ff := h.ff
    ef := h.ef
    hyp_X i x := h.hyp_X i (φ x)
    hyperbolicDecomp_hyp_orthogonal_line i j := by
      have := h.hyperbolicDecomp_hyp_orthogonal_line i j
      simp only [HSpace.hD, LinearMap.map_smulₛₗ, smul_eq_mul] at this ⊢
      rw [this.1, this.2, mul_zero]; exact ⟨rfl, rfl⟩ }
