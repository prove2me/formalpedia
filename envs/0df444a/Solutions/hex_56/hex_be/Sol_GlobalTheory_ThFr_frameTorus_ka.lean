-- Prove2me | solution 1 for GlobalTheory.ThFr.frameTorus_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:18:24.064447+00:00
-- url     : https://prove2.me/submissions/db9f38c9-f141-40c5-af28-121bb61b9dcc

import Mathlib
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Theorems.hex_37.hex_43.Thm_GlobalTheory_CanTh_torus_ka
import Theorems.hex_61.hex_1b.Thm_GlobalTheory_ThFr_hMat_mulVec_per_bas
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv GT lat Hf)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {g : ℕ}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
variable {q0 : ℕ} (hr : X.p0 + q0 = r) {n : ℕ} (a b : Fin n → Fin g → ℝ)
  {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ} {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
variable (hs : IsSympl X bas) {x : Frame X.Ψ r} (ho : X.IsOrtho x)
variable (a b : Fin g → ℝ)
namespace GlobalTheory.ThFr
theorem _root_.solution (m k : Fin g → ℤ) :
    (frameTorus idx hs ho a b).ka (scaleUp X idx (per X x (bas (Sum.elim m k)) ∘ idx)) =
      CanTh.canMult a b m k :=
  CanTh.torus_ka _ _ _ _ a b (by
    rw [normCoord_scaleUp, hMat_mulVec_per_bas idx hs (mem_dom_of_isOrtho ho)])
end GlobalTheory.ThFr
