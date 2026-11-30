-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.lev_const_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:46:38.134438+00:00
-- url     : https://prove2.me/submissions/c3d46a36-ae40-4bfb-a1e1-200c41cdb947

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
import Theorems.hex_69.hex_a8.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__eq_b5cc98c8c34b
import Theorems.hex_7b.hex_0d.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__Ui_6213b5ffbd39
import Theorems.hex_e0.hex_80.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_ev_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries
section PS
variable {LL : Type*} [Field LL]
end PS
section Ev
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (c : ZMod n) (ζ : LL) (Eπ : LetA O n) (h' : ℕ)
variable {W c ζ Eπ h'}
private theorem coeff_lev_pow_eq_zero_of_lt (h0 : constantCoeff (W.lev c ζ Eπ) = 0) (j : ℕ) (hj : j < h') :
    coeff j (W.lev c ζ (Eπ ^ h')) = 0 := by
  rw [levΛ_eq h0, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
private theorem coeff_lev_eq_sum_coeff_lev_pow_mul_ev (h0 : constantCoeff (W.lev c ζ Eπ) = 0) (h1 : coeff 1 (W.lev c ζ Eπ) ≠ 0)
    (a : LetA O n) (i : ℕ) :
    coeff i (W.lev c ζ a) = ∑ j ∈ Finset.range (i + h' + 1),
      coeff j (W.lev c ζ (Eπ ^ h')) * ev W c ζ Eπ h' a ((i : ℤ) - j) := by
  have e1 : coeff i (W.lev c ζ a) =
      coeff (i + h') (W.lev c ζ (Eπ ^ h') * (W.lev c ζ a * Ui W c ζ Eπ h')) := by
    have e : W.lev c ζ (Eπ ^ h') * (W.lev c ζ a * Ui W c ζ Eπ h') = W.lev c ζ a * X ^ h' := by
      rw [← levΛ_Ui h0 h1]
      ring
    rw [e, PowerSeries.coeff_mul_X_pow]
  rw [e1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [ev_eq a (by omega), show ((i : ℤ) - j + h').toNat = i + h' - j by omega]
end Ev
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
end
end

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
theorem _root_.solution (h0 : constantCoeff (W.lev c ζ Eπ) = 0) (h1 : coeff 1 (W.lev c ζ Eπ) ≠ 0)
    (a : LetA O n) (t₁ : ℤ) (h : ∀ t < t₁, t ≠ 0 → ev W c ζ Eπ h' a t = 0) (i : ℕ)
    (hi : (i : ℤ) < t₁ + h') :
    coeff i (W.lev c ζ a) = ev W c ζ Eπ h' a 0 * coeff i (W.lev c ζ (Eπ ^ h')) := by
  rw [coeff_lev_eq_sum_coeff_lev_pow_mul_ev h0 h1 a i, Finset.sum_eq_single i]
  · rw [sub_self, mul_comm]
  · intro j _ hji
    by_cases hjh : j < h'
    · rw [coeff_lev_pow_eq_zero_of_lt h0 j hjh, zero_mul]
    · rw [h ((i : ℤ) - j) (by omega) (by omega), mul_zero]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (by omega)) hi'
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
