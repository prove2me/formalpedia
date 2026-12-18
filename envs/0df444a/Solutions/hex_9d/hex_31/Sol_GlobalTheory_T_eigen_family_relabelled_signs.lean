-- Prove2me | solution 1 for GlobalTheory.T.eigen_family_relabelled_signs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:49:42.04887+00:00
-- url     : https://prove2.me/submissions/7e895f8d-e3ba-478b-9035-e9eba5325a3d

import Mathlib
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilyRelabelledSigns
import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_95.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilyRelabelledSignsStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ef.hex_7c.Thm_GlobalTheory_RelabDR_fam_eq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D), (∀ i, GlobalTheory.RelabDR.sg O i = 1 ∨ GlobalTheory.RelabDR.sg O i = -1) ∧ ∀ (R : ℝ) (i : GlobalTheory.EigWhole.Var O), (∃ z, GlobalTheory.RelabDR.ix O i = .inl z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inl (z.1, (z.2 : ℕ))) (GlobalTheory.RelabDR.sg O i)) ∨ ∃ z k, GlobalTheory.RelabDR.ix O i = .inr z ∧ (letters O.S.Dw)[k]? = some z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inr k) (GlobalTheory.RelabDR.sg O i) := by
  first | exact @GlobalTheory.RelabDR.fam_eq_single | exact GlobalTheory.RelabDR.fam_eq_single | (intros; apply GlobalTheory.RelabDR.fam_eq_single <;> assumption)
end _root_.GlobalTheory.T
