-- Prove2me | solution 1 for GlobalTheory.T.unitary_factor_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:02:25.460685+00:00
-- url     : https://prove2.me/submissions/da19c388-9852-4df1-98f7-6684157e75d8

import Mathlib
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalenceStatement
import Theorems.hex_14.hex_46.Thm_GlobalTheory_T_exists_nonzero_k_finite
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_T_intertwiner_nonzero_on_generating_set
import Theorems.hex_14.hex_2f.Thm_GlobalTheory_T_intertwiner_of_k_finite_vectors
import Theorems.hex_8d.hex_d2.Thm_GlobalTheory_T_irreducible_K_stable_finite_subspace
import Theorems.hex_6a.hex_0a.Thm_GlobalTheory_T_smooth_intertwiner_extension
import Theorems.hex_b3.hex_81.Thm_GlobalTheory_exists_inv_mem_UJset
import Theorems.hex_b4.hex_e0.Thm_GlobalTheory_hilbert_schur_selfAdjoint
import Theorems.hex_45.hex_68.Thm_GlobalTheory_star_eq_of_inv_UJset
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
namespace GlobalTheory
theorem uEquiv_of_intertwiner_ne_zero : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsURepOn (UJset ε) ρ → IsIrredOn (UJset ε) ρ → IsURepOn (UJset ε) π → IsIrredOn (UJset ε) π → ∀ B : H →L[ℂ] V, B ≠ 0 → (∀ g ∈ UJset ε, ∀ x, B (ρ g x) = π g (B x)) → UEquiv ε π ρ := by
  intro n ε H _ _ _ ρ V _ _ _ π hρ hρi hπ hπi B hB hBc

  have hBadj : ∀ g ∈ UJset ε, ∀ v, B.adjoint (π g v) = ρ g (B.adjoint v) := by
    intro g hg v
    obtain ⟨h, hh, hhg, hgh⟩ := exists_inv_mem_UJset hg
    have hcomp : B ∘L ρ h = π h ∘L B := ContinuousLinearMap.ext fun x => hBc h hh x
    have := congrArg ContinuousLinearMap.adjoint hcomp
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_eq_of_inv_UJset hρ hh hg hhg, star_eq_of_inv_UJset hπ hh hg hhg] at this
    exact (DFunLike.congr_fun this v).symm
  set A : H →L[ℂ] H := B.adjoint ∘L B with hAdef
  have hAsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hAdef, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  obtain ⟨c, hc⟩ := hilbert_schur_selfAdjoint H (UJset ε) (fun g => ρ g.1)
    (fun S hS hinv => hρi S hS (fun g hg v hv => hinv ⟨g, hg⟩ v hv)) A hAsa
    (fun g => ContinuousLinearMap.ext fun x => by
      simp only [ContinuousLinearMap.mul_apply, hAdef, ContinuousLinearMap.comp_apply]
      rw [hBc g.1 g.2 x, hBadj g.1 g.2])

  have hnorm : ∀ x, ((‖B x‖ ^ 2 : ℝ) : ℂ) = c * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have h1 : ⟪x, A x⟫_ℂ = ⟪B x, B x⟫_ℂ := by
      simp only [hAdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [hc] at h1
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right] at h1
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    push_cast
    exact_mod_cast h1.symm
  obtain ⟨x0, hx0⟩ : ∃ x0, B x0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hB (ContinuousLinearMap.ext hcon)
  have hx0' : x0 ≠ 0 := fun h => hx0 (by rw [h, map_zero])
  set r : ℝ := c.re with hr
  have hcr : c = (r : ℂ) := by
    have := hnorm x0
    have hpos : (0 : ℝ) < ‖x0‖ ^ 2 := by positivity
    have hc' : c = ((‖B x0‖ ^ 2 / ‖x0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, this, mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]
    rw [hr, hc', Complex.ofReal_re]
  have hnormr : ∀ x, ‖B x‖ ^ 2 = r * ‖x‖ ^ 2 := by
    intro x
    have := hnorm x
    rw [hcr, ← Complex.ofReal_mul] at this
    exact_mod_cast this
  have hrpos : 0 < r := by
    have := hnormr x0
    have h1 : (0 : ℝ) < ‖B x0‖ ^ 2 := by positivity
    have h2 : (0 : ℝ) < ‖x0‖ ^ 2 := by positivity
    nlinarith
  set s : ℝ := Real.sqrt r with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hrpos

  let U : H →L[ℂ] V := ((s⁻¹ : ℝ) : ℂ) • B
  have hU : ∀ x, ‖U x‖ = ‖x‖ := by
    intro x
    have hBx : ‖B x‖ = s * ‖x‖ := by
      rw [hs, ← Real.sqrt_sq (norm_nonneg (B x)), hnormr x, Real.sqrt_mul hrpos.le,
        Real.sqrt_sq (norm_nonneg x)]
    simp only [U, ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hspos, hBx]
    field_simp
  have hUc : ∀ g ∈ UJset ε, ∀ x, U (ρ g x) = π g (U x) := by
    intro g hg x
    simp only [U, ContinuousLinearMap.smul_apply, hBc g hg x, map_smul]
  let L : H →ₗᵢ[ℂ] V := { toLinearMap := U.toLinearMap, norm_map' := hU }
  have hrange : LinearMap.range L.toLinearMap = ⊤ := by
    rcases hπi (LinearMap.range L.toLinearMap)
      (L.antilipschitz.isClosed_range L.isometry.uniformContinuous) (by
        rintro g hg v ⟨x, rfl⟩
        exact ⟨ρ g x, (hUc g hg x)⟩) with h | h
    · exfalso
      have hmem : L x0 ∈ LinearMap.range L.toLinearMap := ⟨x0, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      apply hx0'
      rw [← norm_eq_zero, ← L.norm_map x0, hmem, norm_zero]
    · exact h
  have hsurj : Function.Surjective L := by
    intro y
    have : y ∈ LinearMap.range L.toLinearMap := by rw [hrange]; trivial
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx⟩
  let e : H ≃ₗᵢ[ℂ] V := LinearIsometryEquiv.ofSurjective L hsurj
  refine ⟨e.symm, fun g hg v => e.injective ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  show π g v = U (ρ g (e.symm v))
  rw [hUc g hg]
  congr 1
  exact (e.apply_symm_apply v).symm
end GlobalTheory
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.bounded_intertwiner_schur : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsURepOn (UJset ε) ρ → IsIrredOn (UJset ε) ρ → IsURepOn (UJset ε) π → IsIrredOn (UJset ε) π → ∀ B : H →L[ℂ] V, B ≠ 0 → (∀ g ∈ UJset ε, ∀ x, B (ρ g x) = π g (B x)) → UEquiv ε π ρ := by
  first | exact @GlobalTheory.uEquiv_of_intertwiner_ne_zero | exact GlobalTheory.uEquiv_of_intertwiner_ne_zero | (intros; apply GlobalTheory.uEquiv_of_intertwiner_ne_zero <;> assumption)
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.UnitaryFromModules
theorem uEquiv_of_isFactor : GlobalTheory.Published.HarishChandraAnalyticity → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε ρ → IsURepOn (UJset ε) ρ → IsIrrAdm ε π → IsURepOn (UJset ε) π → ∀ Z, IsFactor ε ρ Z (kFinVec ε ρ) π → UEquiv ε π ρ := by
  intro hHC n ε H _ _ _ ρ V _ _ _ π hρ hρU hπ hπU Z hF
  obtain ⟨-, hY, -, T, hmap, -, hK, hL⟩ := hF
  haveI : Nontrivial V := hπ.1
  obtain ⟨w, hwK, hw0⟩ := GlobalTheory.T.exists_nonzero_k_finite n ε V π hπU
  have hw : w ∈ (kFinVec ε ρ).map T := hmap ▸ hwK
  obtain ⟨y₀, hy₀, rfl⟩ := hw
  have hTK : ∀ y, IsKFin ε ρ y → IsKFin ε π (T y) := fun y hy =>
    (hmap ▸ Submodule.mem_map_of_mem (f := T) (show y ∈ kFinVec ε ρ from hy) : T y ∈ kFinVec ε π)
  obtain ⟨a₀, ha₀, hrz⟩ := (GlobalTheory.T.intertwiner_of_k_finite_vectors n ε H ρ V π hρ.2.1 hπ.2.1 T hmap
    (fun k hk y hy => hK k hk y hy)).2 (T y₀) hwK
  have hsm := (GlobalTheory.T.irreducible_K_stable_finite_subspace n ε V π hπU hπ.2.2).2
  have hco := GlobalTheory.T.smooth_intertwiner_extension hHC n ε H ρ V π hρ.2.1 hπ.2.1 hY hsm T hTK (fun k hk y hy => hK k hk y hy)
    (fun X hX y hy => hL X hX y hy) a₀ (T y₀) ha₀ hwK hrz
  obtain ⟨B, hB0, hB⟩ := GlobalTheory.T.intertwiner_nonzero_on_generating_set n ε H ρ V π hρU hρ.2.2 hπU T {y | IsKFin ε ρ y} y₀ a₀ hy₀ hw0 hco
  exact GlobalTheory.T.bounded_intertwiner_schur n ε H ρ V π hρU hρ.2.2 hπU hπ.2.2 B hB0 hB
end GlobalTheory.UnitaryFromModules
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.HarishChandraAnalyticity → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε ρ → IsURepOn (UJset ε) ρ → IsIrrAdm ε π → IsURepOn (UJset ε) π → ∀ Z, IsFactor ε ρ Z (kFinVec ε ρ) π → UEquiv ε π ρ := by
  first | exact @GlobalTheory.UnitaryFromModules.uEquiv_of_isFactor | exact GlobalTheory.UnitaryFromModules.uEquiv_of_isFactor | (intros; apply GlobalTheory.UnitaryFromModules.uEquiv_of_isFactor <;> assumption)
