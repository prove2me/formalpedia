-- Prove2me | solution 1 for PeterfalviProblem.pow_three_exp_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:56.008365+00:00
-- url     : https://prove2.me/submissions/6b5c5834-4a53-4de9-a6ff-b284bbe489f0

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_15.hex_ba.Thm_PeterfalviProblem_s_pow_three
attribute [local simp] PeterfalviProblem.conjGen_def



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) {z : G} (hz : z ∈ data.U) :
    z ^ (e * e * e) = z := by
  have hx3 : data.s ^ 3 = 1 := s_pow_three data hp
  have hg3 : conjGen data ^ 3 = 1 := by rw [conjGen_def, ← map_pow, hx3, map_one]
  have step : ∀ w ∈ data.U, conjGen data * w * (conjGen data)⁻¹ = w ^ e := by
    intro w hw
    rw [hexp w hw]
    group
  have e1 : conjGen data * z * (conjGen data)⁻¹ = z ^ e := step z hz
  have e2 : conjGen data * z ^ e * (conjGen data)⁻¹ = z ^ (e * e) := by
    rw [step _ (data.U.pow_mem hz e), ← pow_mul]
  have e3 : conjGen data * z ^ (e * e) * (conjGen data)⁻¹ = z ^ (e * e * e) := by
    rw [step _ (data.U.pow_mem hz (e * e)), ← pow_mul]
  calc z ^ (e * e * e)
      = conjGen data * (conjGen data * (conjGen data * z * (conjGen data)⁻¹) *
          (conjGen data)⁻¹) * (conjGen data)⁻¹ := by rw [e1, e2, e3]
    _ = conjGen data ^ 3 * z * (conjGen data ^ 3)⁻¹ := by
        rw [show conjGen data ^ 3 = conjGen data * conjGen data * conjGen data by
          rw [pow_succ, pow_succ, pow_one]]
        group
    _ = z := by rw [hg3]; group
end PeterfalviProblem
