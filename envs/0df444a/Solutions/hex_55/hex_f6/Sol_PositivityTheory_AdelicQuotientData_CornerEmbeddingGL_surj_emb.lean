-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.surj_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:28.780333+00:00
-- url     : https://prove2.me/submissions/c02d8b0b-4bf1-44eb-8848-584430fe5a82

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_cf.hex_8b.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_embM_det
import Theorems.hex_5d.hex_03.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_embM_cor
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {R : Type} [CommRing R] {k m : ℕ}
variable {ι : GL (Fin k) R →* GL (Fin m) R}
namespace PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
theorem _root_.solution (h : k ≤ m) (hι : IsEmb ι) (x : GL (Fin m) R) (hx : GlobalTheory k x) : ∃ g, x = ι g := by
  have hx' : embM m (cor h x.val) = x.val := embM_cor h _ hx
  have hd : IsUnit (cor h x.val).det := by
    have := (Matrix.isUnit_iff_isUnit_det _).mp x.isUnit
    rwa [← hx', embM_det h] at this
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mpr hd).unit, Units.ext ?_⟩
  rw [hι, IsUnit.unit_spec, hx']
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
