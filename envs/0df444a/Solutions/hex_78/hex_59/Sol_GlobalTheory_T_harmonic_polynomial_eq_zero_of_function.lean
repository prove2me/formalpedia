-- Prove2me | solution 1 for GlobalTheory.T.harmonic_polynomial_eq_zero_of_function
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:38.484919+00:00
-- url     : https://prove2.me/submissions/927680ab-34a5-4f9f-8847-dc6dc6050ed8

import Mathlib
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_b4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunctionStatement
import Theorems.hex_69.hex_98.Thm_GlobalTheory_ExportSeries_HarmInj_aeval_delta_unitri
import Theorems.hex_40.hex_78.Thm_GlobalTheory_ExportSeries_HarmInj_compare
import Theorems.hex_79.hex_9b.Thm_GlobalTheory_ExportSeries_HarmInj_fockL_fockSubst_adj
import Theorems.hex_d2.hex_fc.Thm_GlobalTheory_ExportSeries_HarmInj_fock_pos
import Theorems.hex_f3.hex_ad.Thm_GlobalTheory_ExportSeries_HarmInj_orth_end
import Theorems.hex_c4.hex_73.Thm_GlobalTheory_ExportSeries_HarmInj_star_val
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_ExportSeries_aeval_fockPt_fockSubst
import Theorems.hex_61.hex_d4.Thm_GlobalTheory_ExportSeries_harmFn_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix MvPolynomial
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
namespace GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
end GlobalTheory.ExportSeries
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
theorem harm_inj : ∀ (D : D7) (m n : ℕ) (w : Weight D n) (B : GLR D n), w.Good → (∀ τ, w.p τ + w.q τ ≤ m) →
    ∀ P ∈ harm m w B, harmFn m w B P = 0 → P = 0 := by
  intro D m n w B hG hm P hP h0
  have hv : ∀ y : GLR D n, MvPolynomial.aeval (fockPt w.p y) P = 0 := fun y => by
    have h1 := congrFun h0 (B * y)
    rw [harmFn_apply, inv_mul_cancel_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Units.ne_zero _)
  have he : MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (w.delta m) ≠ 0 :=
    (aeval_delta_unitri D m n w 1 hG hm (fun τ a b hab => by simp [Matrix.one_apply_ne (ne_of_gt hab)]) (fun τ a => by simp)).2
  refine orth_end fockL (MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) : PolF D m n →ₐ[ℂ] ℂ).toLinearMap (substRep D m n w.p)
    (w.delta m) P _ (fockL (w.delta m) (w.delta m)) he fock_pos (fun g F F' => fockL_fockSubst_adj D m n w.p g (star g) (star_val g) F F')
    (fun g => compare D m n w hG hm g) ?_ (fun g => ?_)
  · refine (Submodule.span_le.2 ?_ : harm m w B ≤ _) hP
    rintro _ ⟨u, rfl⟩
    beta_reduce
    rw [fockGL_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · change MvPolynomial.aeval (fockPt w.p (1 : GLR D n)) (fockSubst w.p g P) = 0
    rw [aeval_fockPt_fockSubst]
    exact hv _
end GlobalTheory.ExportSeries.HarmInj
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (m n : ℕ) (w : Weight D n) (B : GLR D n), w.Good → (∀ τ, w.p τ + w.q τ ≤ m) → ∀ P ∈ harm m w B, harmFn m w B P = 0 → P = 0 := by
  first | exact @GlobalTheory.ExportSeries.HarmInj.harm_inj | exact GlobalTheory.ExportSeries.HarmInj.harm_inj | (intros; apply GlobalTheory.ExportSeries.HarmInj.harm_inj <;> assumption)
