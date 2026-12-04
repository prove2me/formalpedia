-- Prove2me | solution 2 for PositivityTheory.HtPt.Rfin.a_nonunit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:30.185915+00:00
-- url     : https://prove2.me/submissions/db124424-84a4-44b1-8ce3-d8cee83d14e2

import Definitions.hex_43.hex_f5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RomNonunit
import Mathlib
import Definitions.hex_aa.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExists
import Definitions.hex_96.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdDigits
import Definitions.hex_50.hex_d8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ANonunit
import Theorems.hex_aa.hex_d1.Thm_PositivityTheory_HtPt_Pmono_r_mono
import Theorems.hex_6a.hex_42.Thm_PositivityTheory_HtPt_Rd_a_nonunit_of
import Theorems.hex_7d.hex_3a.Thm_PositivityTheory_HtPt_Rom_a_nonunit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rfin
namespace PositivityTheory.HtPt.Rfin
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) (t : N), t ∉ K → GenAF p AA.carrier K.toAddSubgroup → ∀ τ : MulChar F R, IsFund p τ → ∀ c' c : R, idealX AA.carrier K t τ = Ideal.span {c'} → idealX AA.carrier K t (τ ^ p) = Ideal.span {c} → v (algebraMap R C c') ^ p < v (algebraMap R C c) → c ∈ idealD p AA.carrier K t (τ ^ p) :=
  Rom.a_nonunit_of @Pmono.r_mono
end PositivityTheory.HtPt.Rfin
