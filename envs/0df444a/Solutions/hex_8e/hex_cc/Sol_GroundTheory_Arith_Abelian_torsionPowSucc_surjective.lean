-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.torsionPowSucc_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:18.211131+00:00
-- url     : https://prove2.me/submissions/3ba7a141-ee54-4ef8-8887-daec376ac5cc

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_1f.hex_15.Thm_GroundTheory_Arith_Abelian_exists_zsmul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (r : ℕ) : Function.Surjective (torsionPowSucc E p r) := by
  intro R
  have hp0 : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨Q, hQ⟩ := exists_zsmul_eq E hp0 R.1
  rw [natCast_zsmul] at hQ
  refine ⟨⟨Q, ?_⟩, Subtype.ext hQ⟩
  rw [mem_torsionBy_natCast_iff, pow_succ, ← smul_smul, hQ]
  exact (mem_torsionBy_natCast_iff E _ _).mp R.2
end GroundTheory.Arith.Abelian
