-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.phii_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:09.428395+00:00
-- url     : https://prove2.me/submissions/d210e2c2-1d63-479e-91c1-ef0be8ee9609

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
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
end Formalism.MainNotions.LiftingTheory
