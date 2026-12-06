-- Prove2me | solution 1 for GlobalTheory.CongW.PlaceEmb.norm_p_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:52.575056+00:00
-- url     : https://prove2.me/submissions/d9754ad6-f802-4c02-98b4-74d0c2cf5697

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongWtLvLac
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.PlaceEmb
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CongW.PlaceEmb
theorem _root_.solution : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := norm_algebraMap' _ _
  have h2 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  rw [← h, map_natCast] at h2
  exact h2
end GlobalTheory.CongW.PlaceEmb
