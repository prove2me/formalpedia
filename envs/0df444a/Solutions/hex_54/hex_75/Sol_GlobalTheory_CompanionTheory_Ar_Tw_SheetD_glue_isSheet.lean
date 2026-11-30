-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.SheetD.glue_isSheet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:01.068469+00:00
-- url     : https://prove2.me/submissions/ab8bb73e-495f-4115-97c3-a82e92e8df20

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_00.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecomposition
import Theorems.hex_fa.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Tw_glue_mem_mcPts
import Theorems.hex_07.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Tw_segre_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.SheetD
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.Tw
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw.SheetD
theorem _root_.solution {p e : ℕ} {Q : Ideal (MRing ι)}
    {Ψ : (((o : Option K) → Tb ι o) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {v : Fin 2 → ℂ}
    (hv : v 0 ^ 2 + (p : ℂ) * v 1 ^ 2 = 0) (hv1 : v 1 ≠ 0) {y : Fin e → ℂ}
    {w : ((k : K) → ι k) → ℂ} {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ}
    (h : IsSheet Q (pj v Ψ) y w γ) :
    IsSheet (twist p Q) Ψ y (embL v w) (fun y' => glue (γ y') v) := by
  refine ⟨by rw [segre_glue, h.1], ?_⟩
  filter_upwards [h.2] with y' ⟨hd, hm, hΨ⟩
  refine ⟨?_, glue_mem_mcPts hm hv hv1, ?_⟩
  · refine differentiableAt_pi.mpr fun q => ?_
    obtain ⟨o, i⟩ := q
    cases o with
    | none => exact differentiableAt_const _
    | some k => exact differentiableAt_pi.mp hd ⟨k, i⟩
  · rw [segre_glue]; exact hΨ
end GlobalTheory.CompanionTheory.Ar.Tw.SheetD
