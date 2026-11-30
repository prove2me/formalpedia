-- Prove2me | solution 1 for LevelTowerAlt.Sg.posDef_Hm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:35:32.515944+00:00
-- url     : https://prove2.me/submissions/be0ff7a0-139f-4a57-8912-856846136648

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Definitions.hex_cf.hex_d7.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HolomorphicFamilySmoothHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace LevelTowerAlt.Sg
theorem _root_.solution (R : RiemLat E g Λ) : R.Hm.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos R.herm fun x hx => ?_
  have h1 := R.pos (star x) (star_ne_zero.2 hx)
  rw [star_star] at h1
  refine Complex.pos_iff.2 ⟨h1, ?_⟩
  have h2 : star (star x ⬝ᵥ R.Hm *ᵥ x) = star x ⬝ᵥ R.Hm *ᵥ x := by
    rw [← star_dotProduct_star, star_star, star_mulVec, R.herm.eq, dotProduct_mulVec, dotProduct_comm]
  exact (Complex.conj_eq_iff_im.1 h2).symm
end LevelTowerAlt.Sg
