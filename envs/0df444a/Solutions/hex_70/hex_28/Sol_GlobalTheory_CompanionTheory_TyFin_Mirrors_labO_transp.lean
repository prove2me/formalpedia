-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.Mirrors.labO_transp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T10:44:01.938491+00:00
-- url     : https://prove2.me/submissions/a4c3f6e1-a7b6-4ce2-9644-cebc5eb3bef8

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_6d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerProductCuspidalIso
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsomorphismProperties
import Definitions.hex_27.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Simple
import Definitions.hex_7f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Transp
import Definitions.hex_5f.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_ExistsNeZeroTensor
import Definitions.hex_26.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirrorPartitions
import Theorems.hex_7d.hex_12.Thm_GlobalTheory_CompanionTheory_TyFin_Mirrors_cuspIso_trans
import Theorems.hex_95.hex_dd.Thm_GlobalTheory_CompanionTheory_TyFin_Mirrors_cuspIso_transp
import Theorems.hex_3e.hex_fd.Thm_GlobalTheory_CompanionTheory_TyFin_Mirrors_lab_eq_of_cuspIso
import Theorems.hex_21.hex_4c.Thm_PI_GreenLabelSurjWork_transp_simple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin PI.GreenLabelSurjWork
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.Mirrors
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {C : LabelConv K}
variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
namespace GlobalTheory.CompanionTheory.TyFin.Mirrors
theorem _root_.solution (O : LabelMap K C) {d : ℕ} (e : Fin d ≃ β) {σ : FDRep ℂ (GL (Fin d) K)}
    (hσ : Simple σ) : labO O (transp e σ) = O.lab d σ :=
  (lab_eq_of_cuspIso O hσ (transp_simple _ _ (transp_simple _ _ hσ))
    (cuspIso_trans (cuspIso_transp e σ) (cuspIso_transp (Fintype.equivFin β) (transp e σ)))).symm
end GlobalTheory.CompanionTheory.TyFin.Mirrors
