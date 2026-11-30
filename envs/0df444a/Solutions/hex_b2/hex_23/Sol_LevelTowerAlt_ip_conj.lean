-- Prove2me | solution 1 for LevelTowerAlt.ip_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:57:11.451429+00:00
-- url     : https://prove2.me/submissions/34fba14c-64ed-4907-b826-cd24dcf60df5

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution (x y : Fin g → ℂ) : conj (R.ip x y) = R.ip y x := by
  simp only [RiemLat.ip, dotProduct, Matrix.mulVec, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
    Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hh : conj (R.Hm i j) = R.Hm j i := by simpa [RCLike.star_def] using R.herm.apply j i
  rw [hh]
  ring
end LevelTowerAlt
