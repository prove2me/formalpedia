-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.trR_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:03:40.227177+00:00
-- url     : https://prove2.me/submissions/2564544f-3199-499a-bdde-24245c438d8c

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_9d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeA
import Theorems.hex_41.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_star_mul_self_of_norm
import Theorems.hex_36.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_toSm_mulZ
import Theorems.hex_6d.hex_c3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_rawR_phase
import Theorems.hex_c9.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_conj_smooth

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
    (u : M.Ty P → ℂ → ℂ)
    (hu : ∀ ρ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u ρ) (Ann P) ∧ ∀ ζ ∈ Ann P, ‖u ρ ζ‖ = 1)
    (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (ρ : M.Ty P) :
    trR P Bs (fun ρ ζ => u ρ ζ • e ρ ζ) Φ ρ = fnZ P (fun ζ => star (u ρ ζ)) * trR P Bs e Φ ρ := by
  simp only [trR]
  rw [rawR_phase]
  exact toSm_mulZ P (conj_smooth (hu ρ).1) (hu ρ).1
    (fun ζ hζ => by
      show u ρ ζ * star (u ρ ζ) = 1
      rw [mul_comm]
      exact star_mul_self_of_norm ((hu ρ).2 ζ hζ)) _
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
