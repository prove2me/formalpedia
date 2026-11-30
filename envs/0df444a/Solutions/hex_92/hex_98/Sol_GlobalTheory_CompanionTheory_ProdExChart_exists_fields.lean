-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ProdExChart.exists_fields
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:52:05.033429+00:00
-- url     : https://prove2.me/submissions/287ecdf6-4e30-47af-82e2-50cc2630c365

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_48.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ChartExistence
import Theorems.hex_2e.hex_89.Thm_GlobalTheory_CompanionTheory_ProdExChart_isUnit_of_mem
import Theorems.hex_10.hex_37.Thm_GlobalTheory_CompanionTheory_ProdExChart_lie_conj
import Theorems.hex_b3.hex_b8.Thm_GlobalTheory_CompanionTheory_ProdExChart_ex_conj
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CompanionTheory_ProdExChart_contDiff_conj
import Theorems.hex_b8.hex_38.Thm_GlobalTheory_CompanionTheory_ProdExChart_prodEx_succ
import Theorems.hex_f7.hex_16.Thm_GlobalTheory_CompanionTheory_ProdExChart_prodEx_zero
import Theorems.hex_78.hex_72.Thm_GlobalTheory_CompanionTheory_ProdExChart_prodEx_mem
import Theorems.hex_99.hex_ea.Thm_GlobalTheory_CompanionTheory_ProdExChart_contDiff_tail
import Theorems.hex_38.hex_41.Thm_GlobalTheory_CompanionTheory_ProdExChart_contDiff_prodEx
import Theorems.hex_ad.hex_fd.Thm_CompanionTheory_D_Upq_Sm_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdExChart
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ProdExChart
theorem _root_.solution {Hm : Mat n} (h : Hm * Hm = 1) : ∀ {d : ℕ} (X : Fin d → Mat n),
    (∀ j, Lie Hm (X j)) → ∃ Z : Fin d → (Fin d → ℝ) → Mat n, (∀ j t, Lie Hm (Z j t)) ∧
      (∀ j t (τ : ℝ), prodEx X (t + τ • (Pi.single j 1 : Fin d → ℝ)) = prodEx X t * ex (Z j t) τ) ∧
      (∀ j, ContDiff ℝ ∞ (Z j)) ∧ ∀ j, Z j 0 = X j
  | 0, X, _ => ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0⟩
  | d + 1, X, hX => by
    obtain ⟨Z, h1, h2, h3, h4⟩ := solution h (fun j : Fin d => X j.succ) (fun j => hX j.succ)
    have hm := prodEx_mem (fun j : Fin d => X j.succ) (fun j => hX j.succ)
    refine ⟨Fin.cons (α := fun _ => (Fin (d + 1) → ℝ) → Mat n)
      (fun t => (prodEx (fun j : Fin d => X j.succ) (fun j => t j.succ))⁻¹ * X 0 *
        prodEx (fun j : Fin d => X j.succ) (fun j => t j.succ))
      (fun j t => Z j (fun i => t i.succ)), ?_, ?_, ?_, ?_⟩
    · intro j t
      refine Fin.cases ?_ (fun j => ?_) j
      · exact lie_conj h (hm _) (hX 0)
      · exact h1 j _
    · intro j t τ
      refine Fin.cases ?_ (fun j => ?_) j
      · have hu := isUnit_of_mem h (hm fun j => t j.succ)
        have e : (fun j : Fin d => (t + τ • (Pi.single 0 1 : Fin (d + 1) → ℝ)) j.succ) =
            fun j => t j.succ := funext fun j => by simp
        have e0 : (t + τ • (Pi.single 0 1 : Fin (d + 1) → ℝ)) 0 = t 0 + τ := by simp
        rw [prodEx_succ, prodEx_succ X t, Fin.cons_zero, ex_conj hu, e, e0, ex_add]
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
      · have e : (fun i : Fin d => (t + τ • (Pi.single j.succ 1 : Fin (d + 1) → ℝ)) i.succ) =
            (fun i => t i.succ) + τ • (Pi.single j 1 : Fin d → ℝ) := funext fun i => by
          simp [Pi.single_apply]
        have e0 : (t + τ • (Pi.single j.succ 1 : Fin (d + 1) → ℝ)) 0 = t 0 := by
          simp [(Fin.succ_ne_zero j).symm]
        rw [prodEx_succ, prodEx_succ X t, Fin.cons_succ, e, e0, h2, Matrix.mul_assoc]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact contDiff_conj h ((contDiff_prodEx _).comp contDiff_tail) (fun t => hm _) (X 0)
      · exact (h3 j).comp contDiff_tail
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · have := prodEx_zero (fun j : Fin d => X j.succ)
        change (prodEx (fun j : Fin d => X j.succ) 0)⁻¹ * X 0 * prodEx (fun j : Fin d => X j.succ) 0 = _
        rw [this]; simp
      · exact h4 j
end GlobalTheory.CompanionTheory.ProdExChart
