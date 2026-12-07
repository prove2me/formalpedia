-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.blk_blkU_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:06:57.608284+00:00
-- url     : https://prove2.me/submissions/949d7053-9369-471a-ad86-cd2fa61e5a45

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
import Theorems.hex_7f.hex_5a.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_blk_val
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
open PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
attribute [local instance] sc_GA
attribute [local instance] borel_GA
attribute [local instance] sf_adele
attribute [local instance] neg_adele
attribute [local instance] PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_sf PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_add PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_neg
namespace PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
theorem _root_.solution {j : ℕ} (x : UnipotentBlockColumnIndex k j j → Ad E) : GlobalTheory (j + 1) (blkU x : GA E k) := by
  intro i c h
  rw [blk_val, dif_neg, add_zero]
  rintro ⟨h1, h2⟩
  omega
end PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
