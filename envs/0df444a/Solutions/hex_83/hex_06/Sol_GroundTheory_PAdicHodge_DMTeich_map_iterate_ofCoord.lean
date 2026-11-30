-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.map_iterate_ofCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:39.572053+00:00
-- url     : https://prove2.me/submissions/151e7a3a-15e2-4caf-9b02-e669e564c1a0

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_00.hex_ad.Thm_GroundTheory_PAdicHodge_DMTeich_map_ofCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (e : ℕ) (g : H →+ H)
    (hg : ∀ (a : T.B) (x : H), g (a • x) = (⇑F.toB)^[e] a • g x)
    {n : ℕ} (b : Fin n → H) (A : Matrix (Fin n) (Fin n) Γ)
    (hA : ∀ j, g (b j) = ∑ i, algebraMap Γ T.B (A i j) • b i) (x : Fin n → Γ) (N : ℕ) :
    (⇑g)^[N] (ofCoord T b x) =
      ofCoord T b ((⇑(matOp A ((F.φ : Γ →+* Γ) ^ e)))^[N] x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_ofCoord e g hg b A hA]
end GroundTheory.PAdicHodge.DMTeich
