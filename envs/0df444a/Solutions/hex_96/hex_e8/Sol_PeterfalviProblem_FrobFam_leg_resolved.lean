-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.leg_resolved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:58:41.168816+00:00
-- url     : https://prove2.me/submissions/1fe6f5fb-953c-41bf-af5d-71f692a6f043

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_37.hex_e6.Thm_PeterfalviProblem_FrobFam_leg_fwd
import Theorems.hex_bb.hex_77.Thm_PeterfalviProblem_FrobFam_leg_swap
import Theorems.hex_01.hex_08.Thm_PeterfalviProblem_legWeight_true
import Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow


attribute [local simp] PeterfalviProblem.legWeight_true
attribute [local simp] PeterfalviProblem.legWeight_false

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace FrobFam
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    {e : ℕ} (he : Odd e)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hA0 : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0) {h : GaloisField p q} (hh0 : h ≠ 0)
    (b : Bool)
    (hs : cond b (IsSquare (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))
      (IsSquare (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)))) :
    FrobFam data e h
      (h * ((normOneVal r₁ ^ e - normOneVal p₁ ^ e)
        * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹))
      (legWeight (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
          (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) b
        * (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ^ e)
      (legWeight (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e))
          (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) b
        * (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ^ e) := by
  cases b
  · have hfam := FrobFam.leg_swap data hp hq hexp hpp hrr hA0 hh0 hs
    simp only [legWeight]
    rw [show (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e))
          * (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)) ^ e
        = -(normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e))
          * (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ^ e by
        rw [he.neg_pow]; ring,
      show (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
          * (-(h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹)) ^ e
        = -(normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
          * (h * (normOneVal r₀ ^ e - normOneVal p₀ ^ e)⁻¹) ^ e by
        rw [he.neg_pow]; ring] at hfam
    exact hfam
  · simpa only [legWeight] using
      FrobFam.leg_fwd data hp hq hexp hpp hrr hA0 hh0 hs
end FrobFam
end PeterfalviProblem
