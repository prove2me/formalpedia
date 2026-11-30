-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.leg_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:56:13.913199+00:00
-- url     : https://prove2.me/submissions/52ed733b-785e-4a4e-ae5b-e64168800c87

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_9a.hex_a4.Thm_PeterfalviProblem_SkewPair_rescale
import Theorems.hex_0b.hex_52.Thm_PeterfalviProblem_FrobFam_edge
import Theorems.hex_97.hex_05.Thm_PeterfalviProblem_FrobFam_rescale

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace FrobFam
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hA0 : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0) {h : GaloisField p q} (hh0 : h ≠ 0)
    (hs : IsSquare (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))) :
    FrobFam data e h
      (h * ((normOneVal r₁ ^ e - normOneVal p₁ ^ e)
        * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))
      ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e))
        * (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)) ^ e)
      ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
        * (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)) ^ e) := by
  have hs0 : -(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hh0 (inv_ne_zero hA0))
  have hfam := (FrobFam.edge data hp hq hexp hrr hpp).rescale hs hs0
  rw [show (normOneVal p₀ ^ e - normOneVal r₀ ^ e)
        * -(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) = h by
      field_simp; ring,
    show (normOneVal p₁ ^ e - normOneVal r₁ ^ e)
        * -(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)
      = h * ((normOneVal r₁ ^ e - normOneVal p₁ ^ e)
        * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) by
      field_simp; ring] at hfam
  exact hfam
end FrobFam
end PeterfalviProblem
