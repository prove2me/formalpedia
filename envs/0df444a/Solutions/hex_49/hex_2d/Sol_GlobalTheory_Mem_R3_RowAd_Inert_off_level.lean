-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowAd.Inert.off_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:44.129879+00:00
-- url     : https://prove2.me/submissions/f0f33051-ff1e-422c-953b-84718d29ac04

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_bb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertNeighboursLiftsDoubleCosetTranslates
import Definitions.hex_19.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharEqOneInertPrimeOffLevel
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdentityIntegralUnitaryFrameCoordinatesOfUnitGra
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjHeckeFamIApply
import Theorems.hex_9f.hex_b0.Thm_GlobalTheory_InertNbr_isConjPl_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowAd GlobalTheory.Mem.R3.RowAd.Inert
namespace GlobalTheory.Mem.R3.RowAd.Inert
theorem _root_.solution (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) {U : Set I.ι}
    {L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)} (hL : LevOf X I U L) (t : TupU I U) (Q : PlI X.B px) :
    ∀ PP, PP ∈ (L.datXt t).Pg ∨ PP ∈ (L.datXt t).Q → PP ≠ Q.1 := by
  rintro PP (h | h) rfl
  · have h' : Q.1 ∈ L.Pg := h
    rw [hL.Pg] at h'
    exact Q.2.2.2 (Or.inr h')
  · refine (hL.is.Q_pl t _ h).2 _ h ?_
    exact GlobalTheory.InertNbr.isConjPl_self (D := X.toD7) Q.2.1
end GlobalTheory.Mem.R3.RowAd.Inert
