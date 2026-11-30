-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.isFrameB_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:34:18.418106+00:00
-- url     : https://prove2.me/submissions/1e2fc3cb-1e38-4950-8c3a-49be1562e17f

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_9d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeA
import Theorems.hex_f1.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul
import Theorems.hex_41.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_star_mul_self_of_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp))
    (u : M.Ty P → ℂ → ℂ) (he : IsFrameB P Bs e)
    (hu : ∀ ρ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u ρ) (Ann P) ∧ ∀ ζ ∈ Ann P, ‖u ρ ζ‖ = 1) :
    IsFrameB P Bs (fun ρ ζ => u ρ ζ • e ρ ζ) := by
  obtain ⟨hs, hf⟩ := he
  refine ⟨fun ρ => (hu ρ).1.smul (hs ρ), fun ζ hζ => ?_⟩
  obtain ⟨hF, hO, hX⟩ := hf ζ hζ
  have hn : ∀ ρ, star (u ρ ζ) * u ρ ζ = 1 := fun ρ => star_mul_self_of_norm ((hu ρ).2 ζ hζ)
  refine ⟨fun ρ => ?_, fun ρ ρ' => ?_, fun X hXF => ?_⟩
  · have h1 := hF ρ
    beta_reduce
    simp only [NF.Fib, Set.mem_setOf_eq] at h1 ⊢
    intro p hp
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h1 p hp]
  · beta_reduce
    rw [hsVec_smul, hsVec_smul, inner_smul_left, inner_smul_right, hO ρ ρ']
    split_ifs with h
    · subst h
      rw [mul_one]
      exact hn ρ
    · rw [mul_zero, mul_zero]
  · conv_lhs => rw [hX X hXF]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    beta_reduce
    rw [hsVec_smul, inner_smul_left, smul_smul]
    congr 1
    rw [show (starRingEnd ℂ) (u ρ ζ) = star (u ρ ζ) from rfl]
    linear_combination (-(inner ℂ (B.hsVec (e ρ ζ)) (B.hsVec X))) * hn ρ
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
