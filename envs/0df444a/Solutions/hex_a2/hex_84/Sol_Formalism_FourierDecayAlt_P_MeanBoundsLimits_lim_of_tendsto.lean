-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MeanBoundsLimits.lim_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:26:41.393082+00:00
-- url     : https://prove2.me/submissions/67bb033c-904c-48a9-b62f-ae006758d4c0

import Definitions.hex_68.hex_16.Def_Formalism_HermitianCurvature_LatticeHerglotzBound
import Definitions.hex_28.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MiddleThirdEstimate
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Theorems.hex_07.hex_c8.Thm_Formalism_FourierDecayAlt_P_MeanBoundsLimits_bdd_const
import Theorems.hex_86.hex_3a.Thm_Formalism_FourierDecayAlt_P_MeanBoundsLimits_lim_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MeanBoundsLimits
open Classical
open Formalism.FourierDecayAlt.crystallineComparison
namespace Formalism.FourierDecayAlt.P.MeanBoundsLimits
theorem _root_.solution {f : ℕ} {Λ : AddSubgroup (V f)} {LIM : (Λ → ℂ) → ℂ}
    (hM : IsMeanInf Λ LIM) (F : V f → ℂ) (L : ℂ) (hF : Bdd (fun x : Λ => F x))
    (ht : Tendsto F (atInfAll f) (𝓝 L)) : LIM (fun x : Λ => F x) = L := by
  have hD : Bdd (fun x : Λ => F x - L) := by
    obtain ⟨b, hb⟩ := hF
    exact ⟨b + ‖L‖, fun x => (norm_sub_le _ _).trans (by linarith [hb x])⟩
  have h0 : LIM (fun x : Λ => F x - L) = 0 := by
    apply hM.2 _ hD
    have := (ht.comp (tendsto_comap (f := fun x : Λ => (x : V f)))).sub_const L
    simpa [Function.comp_def] using this
  have e : (fun x : Λ => F x) = (fun x : Λ => F x - L) + (fun _ => L) := by funext; simp
  rw [e, hM.1.1 _ _ hD (bdd_const L), h0, lim_const hM.1, zero_add]
end Formalism.FourierDecayAlt.P.MeanBoundsLimits
