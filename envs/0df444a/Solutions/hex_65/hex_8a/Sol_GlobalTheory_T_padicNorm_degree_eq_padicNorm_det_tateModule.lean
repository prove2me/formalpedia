-- Prove2me | solution 1 for GlobalTheory.T.padicNorm_degree_eq_padicNorm_det_tateModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:23:39.758404+00:00
-- url     : https://prove2.me/submissions/0baa4a78-71ed-4f5a-86e5-32ae69687143

import Mathlib
import Definitions.hex_dc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModule
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModuleStatement
import Theorems.hex_92.hex_bc.Thm_GlobalTheory_AV_AbVar_norm_deg_eq_norm_det
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A : AbVar K) (f : End A), ‖((deg (A := A) (B := A) f : ℕ) : ℤ_[l])‖ = ‖LinearMap.det (tend l A f)‖ := by
  first | (exact @GlobalTheory.AV.AbVar.norm_deg_eq_norm_det) | (exact GlobalTheory.AV.AbVar.norm_deg_eq_norm_det) | (intros; apply GlobalTheory.AV.AbVar.norm_deg_eq_norm_det  <;> assumption)
end _root_.GlobalTheory.T
