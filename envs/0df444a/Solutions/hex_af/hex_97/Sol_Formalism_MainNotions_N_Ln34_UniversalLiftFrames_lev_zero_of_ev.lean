-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.lev_zero_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:53:56.283295+00:00
-- url     : https://prove2.me/submissions/7cb10503-cc47-4ca6-9824-2376a11ba72a

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
import Theorems.hex_7a.hex_5f.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_Vs_Ui
import Theorems.hex_e0.hex_80.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_ev_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (c : ZMod n) (ζ : LL) (Eπ : LetA O n) (h' : ℕ)
variable {W c ζ Eπ h'}
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
theorem _root_.solution (h1 : coeff 1 (W.lev c ζ Eπ) ≠ 0) (a : LetA O n) (t₀ : ℤ)
    (h : ∀ t < t₀, ev W c ζ Eπ h' a t = 0) (i : ℕ) (hi : (i : ℤ) < t₀ + h') :
    coeff i (W.lev c ζ a) = 0 := by
  have e : W.lev c ζ a = (W.lev c ζ a * Ui W c ζ Eπ h') * Vs W c ζ Eπ ^ h' := by
    rw [mul_assoc, mul_comm (Ui W c ζ Eπ h'), Vs_Ui h1, mul_one]
  rw [e, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hev := h ((p.1 : ℤ) - h') (by omega)
  rw [ev_eq a (by omega), show ((p.1 : ℤ) - h' + h').toNat = p.1 by omega] at hev
  rw [hev, zero_mul]
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
