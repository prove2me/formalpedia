-- Prove2me | solution 2 for Formalism.MainNotions.G.CmpJ.PCmpLiftDesc.desc_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:15:46.189146+00:00
-- url     : https://prove2.me/submissions/d2929c5f-3687-4c8e-82c0-8629b8f79ef3

import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Definitions.hex_f0.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl Formalism.MainNotions.G.CmpJ.PCmpLift
variable {LL K : Type} [Field LL] [Field K] (e : LL →+* K)
theorem _root_.solution {σ : Type} (V : Submodule LL (MvPolynomial σ LL)) {Q : MvPolynomial σ LL}
    (hQ : MvPolynomial.map e Q ∈ Submodule.span K (MvPolynomial.map e '' (V : Set (MvPolynomial σ LL)))) : Q ∈ V := by
  classical
  by_contra hQV
  have hne : V.mkQ Q ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hQV
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual LL (MvPolynomial σ LL ⧸ V), φ (V.mkQ Q) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff LL _).1 h)
  set f : MvPolynomial σ LL →ₗ[LL] LL := φ ∘ₗ V.mkQ with hf
  have hfV : ∀ P ∈ V, f P = 0 := by
    intro P hP
    simp [hf, (Submodule.Quotient.mk_eq_zero V).2 hP]
  let F : MvPolynomial σ K →ₗ[K] K :=
    (MvPolynomial.basisMonomials σ K).constr K (fun s => e (f (MvPolynomial.monomial s 1)))
  have hFm : ∀ s (c : K), F (MvPolynomial.monomial s c) = c * e (f (MvPolynomial.monomial s 1)) := by
    intro s c
    have : MvPolynomial.monomial s c = c • (MvPolynomial.basisMonomials σ K s) := by
      rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Basis.constr_basis, smul_eq_mul]
  have hFmap : ∀ P : MvPolynomial σ LL, F (MvPolynomial.map e P) = e (f P) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial s c =>
      rw [MvPolynomial.map_monomial, hFm]
      have : MvPolynomial.monomial s c = c • (MvPolynomial.monomial s (1:LL)) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, map_mul]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  have hFker : Submodule.span K (MvPolynomial.map e '' (V : Set (MvPolynomial σ LL))) ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨P, hP, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [hFmap, hfV P hP, map_zero]
  have h0 := hFker hQ
  rw [LinearMap.mem_ker, hFmap] at h0
  have : f Q = 0 := by
    have := (map_eq_zero_iff e e.injective).1 h0
    exact this
  exact hφ this
