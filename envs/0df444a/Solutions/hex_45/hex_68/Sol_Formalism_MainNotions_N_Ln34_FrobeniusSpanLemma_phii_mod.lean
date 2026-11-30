-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:39.086059+00:00
-- url     : https://prove2.me/submissions/990b9603-8a2f-4200-8803-a82cf1b77fe7

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_ce.hex_e1.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_PhiBasis_of
import Theorems.hex_93.hex_1b.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_A
import Theorems.hex_b7.hex_e1.Thm_Formalism_MainNotions_LiftingTheory_PhiBasis_of
import Theorems.hex_d5.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_phii_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
theorem _root_.solution (W : LocWach PD LL O v n) [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
    (a : Fin PD.p → LetA O n) (j : ℕ) (b : LetA O n)
    (h : ∑ k : Fin PD.p, letπ ^ (k : ℕ) * W.φA (a k) = ((PD.p : ℕ) : LetA O n) ^ j * b) :
    ∀ k, ∃ a' : LetA O n, a k = ((PD.p : ℕ) : LetA O n) ^ j * a' := by
  obtain ⟨e, he⟩ := PhiBasis_of W b
  have h0 : ∑ k : Fin PD.p, letπ ^ (k : ℕ) *
      W.φA (a k - ((PD.p : ℕ) : LetA O n) ^ j * e k) = 0 := by
    simp_rw [map_sub, map_mul, map_pow, map_natCast, mul_sub]
    rw [Finset.sum_sub_distrib, h, he, Finset.mul_sum]
    apply sub_eq_zero.2
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  intro k
  exact ⟨e k, sub_eq_zero.1 (phii_A W _ h0 k)⟩
end Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
