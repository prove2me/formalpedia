-- Prove2me | solution 1 for LevelTowerAlt.Sg.per_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:35:31.711876+00:00
-- url     : https://prove2.me/submissions/4cbdb82f-700b-4b52-b7dc-f032a9175c4f

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Definitions.hex_cf.hex_d7.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HolomorphicFamilySmoothHermitian
import Theorems.hex_fb.hex_06.Thm_LevelTowerAlt_Sg_mul_entry
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace LevelTowerAlt.Sg
theorem _root_.solution (R : RiemLat E g Λ) (e : Fin g ⊕ Fin g → Λ) :
    per R e * R.Hm * (per R e)ᴴ - (per R e * R.Hm * (per R e)ᴴ)ᵀ = frm R.form e := by
  ext k l
  have hh := (Matrix.isHermitian_mul_mul_conjTranspose (per R e) R.herm).apply l k
  have h1 : ((per R e * R.Hm * (per R e)ᴴ) k l).im = R.form (e k) (e l) := by
    rw [mul_entry]
    exact R.im _ _
  rw [Matrix.sub_apply, Matrix.transpose_apply, ← hh, Complex.star_def, Complex.sub_conj, h1]
  simp [frm]
  ring
end LevelTowerAlt.Sg
