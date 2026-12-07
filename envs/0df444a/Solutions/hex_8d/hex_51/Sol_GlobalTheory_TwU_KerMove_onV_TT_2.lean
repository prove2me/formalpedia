-- Prove2me | solution 2 for GlobalTheory.TwU.KerMove.onV_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:35.507185+00:00
-- url     : https://prove2.me/submissions/c4def0bb-e4f1-4902-9faf-8b47d80de85f

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_0f.hex_7f.Thm_GlobalTheory_TwU_KerMove_TT_apply
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_TwU_KerMove_tPull_embH
import Theorems.hex_5f.hex_0b.Thm_GlobalTheory_TwU_KerMove_onV_embH
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution (hδ0 : δ ≠ 0) (e : Matrix (Fin a) (Fin a) D.host.E) (e' : Matrix (Fin b) (Fin b) D.host.E) (he : e * star e = 1)
    (he' : e' * star e' = 1) (Ξ : Formalism.L2.Col.HomE D.host.E a b → ℂ) (v : TaylorLogMetric.VC D a b) :
    onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (fun x => Ξ (RR e e' x)) v =
      onV (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ Ξ (TT cc δ e e' he he' v) := by
  by_cases h : ∃ x, embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ x = v
  · obtain ⟨x, rfl⟩ := h
    rw [TT_apply, tPull_embH, onV_embH hδ0, onV_embH hδ0]
  · have h2 : ¬ ∃ x, embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ x = TT cc δ e e' he he' v := by
      rintro ⟨y, hy⟩
      apply h
      refine ⟨RR (star e) (star e') y, ?_⟩
      rw [← tPull_embH (cc := cc), hy]
      exact (TT cc δ e e' he he').left_inv v
    unfold onV
    rw [dif_neg h, dif_neg h2]
end GlobalTheory.TwU.KerMove
