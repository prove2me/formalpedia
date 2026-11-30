-- Prove2me | solution 1 for GlobalTheory.ZH.FreeNear.avg_mul_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:18.149817+00:00
-- url     : https://prove2.me/submissions/7be95bda-2a0f-4f84-85f8-fea5e3c3b029

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_ZH_FreeNear_sum_char_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o A G B : Type} [CommRing o] [IsDomain o] [Ring A] [Algebra o A] [AddCommGroup G] [Fintype G]
  [AddCommGroup B]
namespace GlobalTheory.ZH.FreeNear
theorem _root_.solution [DecidableEq (G →+ B)] (ψ : AddChar B o) (hψ : ∀ a, ψ a = 1 → a = 0) (ρ : G → A)
    (hρ : ∀ a b, ρ a * ρ b = ρ (a + b)) (u : o) (hu : u * (Fintype.card G : o) = 1) (c c' : G →+ B) :
    (u • ∑ t, ψ (-(c t)) • ρ t) * (u • ∑ t, ψ (-(c' t)) • ρ t) =
      if c = c' then u • ∑ t, ψ (-(c t)) • ρ t else 0 := by
  have h1 : (∑ t, ψ (-(c t)) • ρ t) * (∑ t, ψ (-(c' t)) • ρ t) =
      (∑ s, ψ ((c' - c) s)) • ∑ t, ψ (-(c' t)) • ρ t := by
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => ?_
    rw [smul_mul_smul_comm, hρ, smul_smul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [AddMonoidHom.sub_apply, Equiv.coe_addLeft, map_add]
    abel
  rw [smul_mul_smul_comm, h1, sum_char_comp ψ hψ, smul_smul]
  by_cases h : c = c'
  · subst h
    rw [if_pos (sub_self c), if_pos rfl, _root_.mul_assoc, hu, _root_.mul_one]
  · rw [if_neg (fun h0 => h (sub_eq_zero.1 h0).symm), if_neg h, mul_zero, zero_smul]
end GlobalTheory.ZH.FreeNear
