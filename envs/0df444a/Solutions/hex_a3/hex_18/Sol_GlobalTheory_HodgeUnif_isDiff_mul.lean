-- Prove2me | solution 1 for GlobalTheory.HodgeUnif.isDiff_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:55.084632+00:00
-- url     : https://prove2.me/submissions/2d1a5aae-8aaa-41e6-adf6-d5558a7f18c3

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCombinationInHodgeFiltration
import Theorems.hex_79.hex_12.Thm_GlobalTheory_GrpTangent_epsScale_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6f.hex_db.Thm_GlobalTheory_isDiff_sum_smul_of_isLieComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeUnif
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.HodgeUnif
theorem _root_.solution (hA : IsAbelianScheme A) (u : HolUnif A L g) {w w' : Fin g → ℂ} {v v' : epsR ℂ ⟶ A}
    (hv : IsTangent v) (hv' : IsTangent v') (h : u.IsDiff w v) (h' : u.IsDiff w' v') :
    u.IsDiff (w + w') (v * v') := by
  have := GlobalTheory.isDiff_sum_smul_of_isLieComb A hA L g 2 u ![v, v'] ![w, w'] ![1, 1] (v * v')
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    ⟨![v, v'], fun i => by
      fin_cases i <;> (rw [← GlobalTheory.GrpTangent.epsScale_left]; simp [GlobalTheory.GrpTangent.epsScale_one]),
      by simp [List.ofFn_succ]⟩
  simpa [Fin.sum_univ_two] using this
end GlobalTheory.HodgeUnif
