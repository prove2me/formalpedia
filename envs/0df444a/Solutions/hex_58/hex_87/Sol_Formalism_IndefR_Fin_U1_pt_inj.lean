-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.pt_inj
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:51:56.487164+00:00
-- url     : https://prove2.me/submissions/120b4752-39c9-4be0-9c45-3be64185ecb8

import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

section
open scoped TensorProduct in
theorem aux_mkE_key {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]
    (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (hδ0 : δ ≠ 0) (h2 : Module.finrank F E = 2)
    (R : Type) [CommRing R] [Algebra F R] (a b : R) :
    Formalism.IndefR.Fin.U1.mkE (F := F) δ R a b = a • Formalism.IndefR.Fin.U1.bR σ δ hδ hδ0 h2 R 0
      + b • Formalism.IndefR.Fin.U1.bR σ δ hδ hδ0 h2 R 1 := by
  simp [Formalism.IndefR.Fin.U1.mkE, Formalism.IndefR.Fin.U1.bR, Algebra.TensorProduct.basis_apply,
    Formalism.IndefR.Fin.U1.bE, TensorProduct.smul_tmul']

open scoped TensorProduct in
theorem aux_mkE_cP_cQ {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]
    (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (hδ0 : δ ≠ 0) (h2 : Module.finrank F E = 2)
    (R : Type) [CommRing R] [Algebra F R] (x : R ⊗[F] E) :
    Formalism.IndefR.Fin.U1.mkE (F := F) δ R (Formalism.IndefR.Fin.U1.cP σ δ hδ hδ0 h2 R x)
      (Formalism.IndefR.Fin.U1.cQ σ δ hδ hδ0 h2 R x) = x := by
  rw [aux_mkE_key σ δ hδ hδ0 h2 R]
  have := (Formalism.IndefR.Fin.U1.bR σ δ hδ hδ0 h2 R).sum_repr x
  rw [Fin.sum_univ_two] at this
  simpa [Formalism.IndefR.Fin.U1.cP, Formalism.IndefR.Fin.U1.cQ, Module.Basis.coord_apply] using this

open scoped TensorProduct in
theorem aux_mkE_inj {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]
    (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (hδ0 : δ ≠ 0) (h2 : Module.finrank F E = 2)
    (R : Type) [CommRing R] [Algebra F R] {a b a' b' : R}
    (h : Formalism.IndefR.Fin.U1.mkE (F := F) δ R a b = Formalism.IndefR.Fin.U1.mkE (F := F) δ R a' b') : a = a' ∧ b = b' := by
  rw [aux_mkE_key σ δ hδ hδ0 h2 R, aux_mkE_key σ δ hδ hδ0 h2 R] at h
  have hP := congrArg (Formalism.IndefR.Fin.U1.cP σ δ hδ hδ0 h2 R) h
  have hQ := congrArg (Formalism.IndefR.Fin.U1.cQ σ δ hδ hδ0 h2 R) h
  simp [Formalism.IndefR.Fin.U1.cP, Formalism.IndefR.Fin.U1.cQ, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply] at hP hQ
  exact ⟨hP, hQ⟩
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7}
variable (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
include hδ hδ0
theorem _root_.solution {a b a' b' : AF D.host.F} (h : pt (D := D) δ a b = pt δ a' b') : a = a' ∧ b = b'  := by
  exact aux_mkE_inj D.sp.cm.sig δ hδ hδ0 D.sp.cm.deg2 (AF D.host.F) h

