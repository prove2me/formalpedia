-- Prove2me | solution 1 for GlobalTheory.T.eigen_family_signs_dimension_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:19:01.245825+00:00
-- url     : https://prove2.me/submissions/cc93bd6c-7202-41f5-ba31-2dc3e0f7d263

import Mathlib
import Definitions.hex_84.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilySignsDimensionCount
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_74.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetupStatement
import Definitions.hex_96.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilySignsDimensionCountStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_36.hex_82.Thm_GlobalTheory_RelabDR_relabel_diffPolDR
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TwoLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D), ∃ (ix : GlobalTheory.EigWhole.Var O → Letter O.S.Dw ⊕ Letter O.S.Dw) (sg : GlobalTheory.EigWhole.Var O → ℤ) (n e : ℕ) (Q : MvPolynomial (Letter O.S.Dw) ℝ), n + 1 = dimGr D.what₂.Tau O.N O.j ∧ n + 1 + e = dimFl D.what₂.Tau O.N ∧ (∀ i, sg i = 1 ∨ sg i = -1) ∧ (∀ (R : ℝ) i, (∃ z, ix i = .inl z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inl (z.1, (z.2 : ℕ))) (sg i)) ∨ ∃ z k, ix i = .inr z ∧ (letters O.S.Dw)[k]? = some z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inr k) (sg i)) ∧ Q.IsHomogeneous e ∧ GlobalTheory.GoodMetric.antisymm Q = 0 ∧ (GlobalTheory.EigWholeDR.diffPolDR O).IsHomogeneous (n + 1 + e + 1) ∧ aeval (fun i => (C (sg i : ℝ) * X (ix i) : MvPolynomial (Letter O.S.Dw ⊕ Letter O.S.Dw) ℝ)) (GlobalTheory.EigWholeDR.diffPolDR O) = (∑ z, X (Sum.inr z) ^ 2 - ∑ z, X (Sum.inl z) ^ 2) * rename Sum.inl ((∑ z, X z) ^ n * Q) := by
  first | exact @GlobalTheory.RelabDR.relabel_diffPolDR | exact GlobalTheory.RelabDR.relabel_diffPolDR | (intros; apply GlobalTheory.RelabDR.relabel_diffPolDR <;> assumption)
end _root_.GlobalTheory.T
