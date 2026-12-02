-- Prove2me | solution 1 for GlobalTheory.SUCovol.rmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:38:11.995989+00:00
-- url     : https://prove2.me/submissions/67e68ff6-f64e-4bd6-8831-90a66673264c

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSpecialUnitaryLyingOverFlagDomainStatement
import Definitions.hex_ff.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarSpecialUnitaryEqSmulHaarStatement
import Definitions.hex_cf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMass
import Theorems.hex_e8.hex_59.Thm_GlobalTheory_SUCovol_tri_of_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SUCovol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUCovol
theorem _root_.solution {Ψ : Finset (E →+* ℂ)} {b b' : Frame Ψ r} (hb : b ∈ Bor Ψ r) (hb' : b' ∈ Bor Ψ r) :
    rmul b b' ∈ Bor Ψ r := by
  intro τ
  have hm : mat (rmul b b') τ = mat b τ * mat b' τ := rfl
  refine ⟨by rw [hm, Matrix.det_mul]; exact mul_ne_zero (hb τ).1 (hb' τ).1, fun a c h => ?_⟩
  exact ((tri_of_mem hb τ).mul (tri_of_mem hb' τ)) h
end GlobalTheory.SUCovol
