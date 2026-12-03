-- Prove2me | solution 1 for GroundTheory.Global.exists_isomorphism_of_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:25:22.254379+00:00
-- url     : https://prove2.me/submissions/c3e587f1-790c-46c2-8cf6-b6d997d82ac8

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Theorems.hex_a4.hex_06.Thm_GroundTheory_Global_exists_eq_comp_frobeniusIsogeny
import Theorems.hex_44.hex_50.Thm_GroundTheory_Global_Isogeny_comap_bijective_of_degree_eq_one
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_6c.hex_f6.Thm_GroundTheory_Global_comp_dualOver
import Theorems.hex_36.hex_74.Thm_GroundTheory_Global_dualOver_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E')
    (hφ : isogenyPullback φ (invariantDifferential E') = 0) (hdeg : φ.degree = p) :
    ∃ ψ : Isogeny (frobeniusTwist E p) E', φ = ψ.comp (frobeniusIsogeny E p) ∧ ψ.degree = 1 ∧
      Function.Bijective ψ.comap ∧
      (dualOver ψ).comp ψ = mulIsogeny (frobeniusTwist E p) 1 one_ne_zero ∧
      ψ.comp (dualOver ψ) = mulIsogeny E' 1 one_ne_zero := by
  obtain ⟨ψ, hψ, hd, -⟩ := exists_eq_comp_frobeniusIsogeny p φ hφ
  have h1 : ψ.degree = 1 := by
    rw [hdeg] at hd
    exact (Nat.mul_eq_right hp.out.ne_zero).mp hd.symm
  refine ⟨ψ, hψ, h1, Isogeny.comap_bijective_of_degree_eq_one ψ h1, ?_, ?_⟩
  · rw [dualOver_comp]
    congr 1
    simp [h1]
  · rw [comp_dualOver]
    congr 1
    simp [h1]
end GroundTheory.Global
