-- Prove2me | solution 1 for PeterfalviProblem.conj_layer_two_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:45.312089+00:00
-- url     : https://prove2.me/submissions/63829c91-1840-44be-a79b-765dff7f71bb

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Theorems.hex_41.hex_19.Thm_PeterfalviProblem_conj_layer_of_exp

set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {a₀ a₁ a₂ b₀ b₁ b₂ : G}
namespace PeterfalviProblem
theorem _root_.solution {g v : G} {e : ℕ} (h₁ : g * v = v ^ e * g)
    (h₂ : g * v ^ e = (v ^ e) ^ e * g) (z : G) :
    v⁻¹ * (g⁻¹ * (g⁻¹ * z * g) * g) * v
      = g⁻¹ * (g⁻¹ * ((v ^ (e * e))⁻¹ * z * v ^ (e * e)) * g) * g := by
  rw [conj_layer_of_exp h₁ (g⁻¹ * z * g), conj_layer_of_exp h₂ z, ← pow_mul]
end PeterfalviProblem
