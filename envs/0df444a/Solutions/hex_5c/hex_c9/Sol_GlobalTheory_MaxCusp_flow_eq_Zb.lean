-- Prove2me | solution 1 for GlobalTheory.MaxCusp.flow_eq_Zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:11.315911+00:00
-- url     : https://prove2.me/submissions/3101feeb-1a0d-4ffb-a37e-291e04406635

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_1e.hex_b6.Thm_GlobalTheory_MaxCusp_flowV_uvec
import Theorems.hex_6f.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_flowV_uvec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (u : Fin d → Fin r → E) (a : Fin d → E) (s : X.Ψ → ℂ) (x : Frame X.Ψ r) :
    X.flow (∑ i, a i • u i) s x =
      Zb X u (fun τ i k => s τ * embC X a τ i * conj (embC X a τ k)) x := by
  rw [← flowV_uvec]
  have : uvec X u (embC X a) = X.embV (∑ i, a i • u i) := by
    funext τ p
    simp [uvec, embC, Data.embV, Data.emb, Finset.sum_apply]
  rw [this]
  rfl
end GlobalTheory.MaxCusp
