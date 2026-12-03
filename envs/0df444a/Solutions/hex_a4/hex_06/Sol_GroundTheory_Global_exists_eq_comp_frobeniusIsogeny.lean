-- Prove2me | solution 1 for GroundTheory.Global.exists_eq_comp_frobeniusIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:14:55.005193+00:00
-- url     : https://prove2.me/submissions/6530abfe-2ac9-42cc-93c1-8d2e343f8878

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Theorems.hex_bc.hex_86.Thm_GroundTheory_Global_exists_comp_frobeniusIsogeny_eq
import Theorems.hex_76.hex_c4.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_comp
import Theorems.hex_5f.hex_6f.Thm_GroundTheory_Global_degree_frobeniusIsogeny
import Theorems.hex_3d.hex_fc.Thm_GroundTheory_Global_isSeparable_iff_isogenyPullback_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E')
    (hφ : isogenyPullback φ (invariantDifferential E') = 0) :
    ∃ ψ : Isogeny (frobeniusTwist E p) E', φ = ψ.comp (frobeniusIsogeny E p) ∧
      φ.degree = ψ.degree * p ∧ ψ.degree = φ.degree / p := by
  obtain ⟨ψ, hψ⟩ := exists_comp_frobeniusIsogeny_eq p φ
    fun h => (isSeparable_iff_isogenyPullback_ne_zero φ).mp h hφ
  have hd : φ.degree = ψ.degree * p := by
    rw [← hψ, Isogeny.degree_comp, degree_frobeniusIsogeny]
  exact ⟨ψ, hψ.symm, hd, by rw [hd, Nat.mul_div_cancel _ hp.out.pos]⟩
end GroundTheory.Global
