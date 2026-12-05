-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.spanP_of_lowTNZ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:32.152429+00:00
-- url     : https://prove2.me/submissions/d8d14b19-06c2-45d7-bdae-5aaa104a1fdb

import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Definitions.hex_27.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_DensLow
import Theorems.hex_2d.hex_d0.Thm_Formalism_IndefR_Eqv_KerDiag_approx_id
import Theorems.hex_2f.hex_d3.Thm_Formalism_IndefR_Eqv_KerDiag_cont_orbit
import Theorems.hex_08.hex_19.Thm_Formalism_IndefR_Eqv_KerDiag_ksub_closure_top
import Theorems.hex_65.hex_f1.Thm_Formalism_IndefR_Eqv_KerDiag_ksub_rep
import Theorems.hex_f6.hex_dc.Thm_Formalism_IndefR_Eqv_KerDiag_ksub_sm
import Theorems.hex_e4.hex_b1.Thm_Formalism_IndefR_Eqv_KerDiag_spanP_of
import Theorems.hex_4e.hex_c4.Thm_Formalism_IndefR_SchurOrthogonalityAlt_conj_back_mem
import Theorems.hex_5a.hex_de.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gvPair_holds
import Theorems.hex_1e.hex_bf.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gvT_bd
import Theorems.hex_84.hex_84.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_conj_back
import Theorems.hex_00.hex_d1.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sum_gvT_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
namespace Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
theorem densLow_model (hlow : ∃ w0 : lowT M τ, ((w0 : M.sm τ) : M.H τ) ≠ 0) (ℓ : M.H τ →ₗ[ℂ] ℂ)
    (hℓ : Sobolev₂ (lieAt V τ) (M.rep τ) ℓ) (hK : ∀ w ∈ KfLow M τ, ℓ (w : M.H τ) = 0) :
    ∀ w : M.sm τ, ℓ (w : M.H τ) = 0 := by
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hKs : ∀ x ∈ Ksub M τ, ℓ x = 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := ksub_sm M τ x hx; exact hK w hw

  have hsmooth : ∀ Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∀ x : M.H τ, ℓ (gvT M τ Φ x) = 0 := by
    intro Φ hΦ hΦc
    obtain ⟨L, C, hL, hC⟩ := hℓ
    obtain ⟨c, hc⟩ := sum_gvT_le M τ hΦ hΦc L hL
    let LΦ : M.H τ →L[ℂ] ℂ := (ℓ ∘ₗ gvTL M τ Φ hΦ.continuous hΦc).mkContinuous (|C| * c)
      (fun x => gvT_bd M τ hΦ hΦc hC hc x)
    have hvan : ∀ x ∈ Ksub M τ, LΦ x = 0 := by
      intro x hx
      show ℓ (gvT M τ Φ x) = 0
      obtain ⟨w, -, hwx⟩ := ksub_sm M τ x hx
      have hxs : x ∈ M.sm τ := hwx ▸ w.2
      rw [gvPair_holds M τ Φ hΦ hΦc ℓ ⟨L, C, hL, hC⟩ x hxs]
      have : ∀ h : PI.UpqRep.UJ (M.ε τ), ℓ (M.σ τ (PI.UpqRep.umat h) x) = 0 := by
        intro h
        rw [← rep_conj_back M τ h]
        exact hKs _ (ksub_rep M τ (conj_back_mem M τ h) x hx)
      simp [this]
    have hall : ∀ x ∈ (Ksub M τ).topologicalClosure, LΦ x = 0 := by
      intro x hx
      have hcl : IsClosed {y : M.H τ | LΦ y = 0} := isClosed_eq LΦ.continuous continuous_const
      have : (Ksub M τ : Set (M.H τ)) ⊆ {y | LΦ y = 0} := fun y hy => hvan y hy
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
      exact closure_minimal this hcl hx
    intro x
    have := hall x (by rw [ksub_closure_top M τ hlow]; trivial)
    exact this
  intro w
  have hcont := cont_orbit M τ (ℓ := ℓ) hℓ w.2
  have h1 : ℓ (M.σ τ (PI.UpqRep.umat (1 : PI.UpqRep.UJ (M.ε τ))) (w : M.H τ)) = ℓ (w : M.H τ) := by
    rw [show PI.UpqRep.umat (1 : PI.UpqRep.UJ (M.ε τ)) = 1 from rfl, (M.ds τ).2.2.1.1.1,
      ContinuousLinearMap.one_apply]
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (norm_nonneg _))
  obtain ⟨Φ, hΦ, hΦc, hle⟩ := approx_id (M.ε τ) _ hcont hδ
  rw [← gvPair_holds M τ Φ hΦ hΦc ℓ hℓ _ w.2, hsmooth Φ hΦ hΦc, h1, zero_sub, norm_neg] at hle
  linarith
end Formalism.IndefR.Eqv.KerDiag
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
namespace Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
section R
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
theorem densLow_of (h : LowTNZ R) : DensLow R :=
  fun i τ ℓ hℓ hK => densLow_model (R.MW i (sg0 D A)) τ (h i τ) ℓ hℓ hK
end R
end Formalism.IndefR.Eqv.KerDiag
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
theorem solution (h : LowTNZ R) : Formalism.IndefR.Eqv.Act.SpanP R := by
  exact spanP_of R (densLow_of R h)
