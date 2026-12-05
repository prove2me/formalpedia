-- Prove2me | solution 1 for GlobalTheory.ArchRec.ParPair.gapGe
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:58.660089+00:00
-- url     : https://prove2.me/submissions/862467e5-ab06-46db-85f7-d74e2c337d16

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_7b.hex_88.Thm_GlobalTheory_ArchRec_ParPair_getD_mem
import Theorems.hex_e1.hex_57.Thm_GlobalTheory_ArchRec_ParPair_le_of_mem_al
import Theorems.hex_b7.hex_86.Thm_GlobalTheory_ArchRec_ParPair_le_of_mem_de
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ParPair
variable {R : Ranks} (h : HCParam R)
variable (i : Fin R.m)
theorem solution {g : ℚ} (hg : ∀ hi : i.1 + 1 < R.m, g ≤ h.b ⟨i.1 + 1, hi⟩ - h.b i) :
    GapGe (lamA (al h i) [] [] (de h i)) (g : ℝ) := by
  have key : ∀ (a : Fin ((al h i).length + ([] : List ℚ).length)) (b : Fin (([] : List ℚ).length + (de h i).length)),
      g ≤ lamA (al h i) [] [] (de h i) (.inl a) - lamA (al h i) [] [] (de h i) (.inr b) := by
    intro a b
    have ha := le_of_mem_al h i (getD_mem (al h i) (n := a) (by simpa using a.2))
    obtain ⟨hi, hb⟩ := le_of_mem_de h i (getD_mem (de h i) (n := b) (by simpa using b.2))
    have := hg hi
    simp only [lamA, ofBlocks, List.append_nil, List.nil_append]
    linarith
  rintro (a | a) (b | b) hab
  · exact absurd (by simp [sameBlock]) hab
  · exact le_abs.2 (Or.inl (by exact_mod_cast key a b))
  · refine le_abs.2 (Or.inr ?_)
    rw [← Rat.cast_neg, neg_sub]
    exact_mod_cast key b a
  · exact absurd (by simp [sameBlock]) hab
