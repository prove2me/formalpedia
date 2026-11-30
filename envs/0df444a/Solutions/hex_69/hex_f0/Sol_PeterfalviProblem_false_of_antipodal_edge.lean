-- Prove2me | solution 1 for PeterfalviProblem.false_of_antipodal_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:39:44.984397+00:00
-- url     : https://prove2.me/submissions/d8cf0f97-ec20-43c1-a13a-effc61c30aa3

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_b9.hex_0a.Thm_PeterfalviProblem_SkewPair_comp
import Theorems.hex_db.hex_8c.Thm_PeterfalviProblem_skewPair_edge_left_ne_zero
import Theorems.hex_0b.hex_52.Thm_PeterfalviProblem_FrobFam_edge
import Theorems.hex_05.hex_31.Thm_PeterfalviProblem_FrobFam_comp
import Theorems.hex_9a.hex_44.Thm_PeterfalviProblem_FrobFam_false_of_self

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hne : normOneVal p₀ ≠ normOneVal r₀)
    (hopp : normOneVal r₁ ^ e - normOneVal p₁ ^ e
      = -(normOneVal r₀ ^ e - normOneVal p₀ ^ e))
    (hK : (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      + (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) ≠ 0) : False := by
  subst hp
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have f₁ := FrobFam.edge data rfl hq0 hexp hpp hrr
  have f₂ := FrobFam.edge data rfl hq0 hexp hrr hpp
  -- the swap edge's parameters coincide with `δ₁` and `δ₀` on the ratio class `-1`
  rw [show normOneVal p₀ ^ e - normOneVal r₀ ^ e
      = normOneVal r₁ ^ e - normOneVal p₁ ^ e by linear_combination -hopp,
    show normOneVal p₁ ^ e - normOneVal r₁ ^ e
      = normOneVal r₀ ^ e - normOneVal p₀ ^ e by linear_combination -hopp] at f₂
  exact FrobFam.false_of_self data rfl hqprime hq3 hqodd he hcube hexp
    (skewPair_edge_left_ne_zero hcube hne) (fun hZ => hK hZ.1) (f₁.comp f₂)
end PeterfalviProblem
