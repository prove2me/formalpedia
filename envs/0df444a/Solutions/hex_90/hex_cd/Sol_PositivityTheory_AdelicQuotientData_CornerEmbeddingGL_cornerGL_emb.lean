-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.cornerGL_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:04.405836+00:00
-- url     : https://prove2.me/submissions/18a34ec2-d572-4ae2-8f5e-a05d2035856f

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_1b.hex_8b.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_corner_embM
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
theorem _root_.solution {S : Type} [CommRing S] (s : R →ₙ+* S) {ιS : GL (Fin k) S →* GL (Fin m) S} (hι : IsEmb ι)
    (hS : IsEmb ιS) (g : GL (Fin k) R) : ιS (cornerGL k s g) = cornerGL m s (ι g) := by
  refine Units.ext ?_
  rw [hS]
  change embM m (1 - matN k s 1 + matN k s g.val) = 1 - matN m s 1 + matN m s (ι g).val
  rw [hι, corner_embM]
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
