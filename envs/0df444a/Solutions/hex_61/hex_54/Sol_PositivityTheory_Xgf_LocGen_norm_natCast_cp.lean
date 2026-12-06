-- Prove2me | solution 1 for PositivityTheory.Xgf.LocGen.norm_natCast_cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:36:39.120907+00:00
-- url     : https://prove2.me/submissions/fbb8bd21-46ff-4ec8-b36c-4e789cba7b29

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.LocGen
namespace PositivityTheory.Xgf.LocGen
theorem _root_.solution (p : Nat.Primes) (n : ℕ) (hn : ¬ (p : ℕ) ∣ n) : ‖(n : ℂ_[p])‖ = 1 := by
  have h : ((n : ℚ_[(p : ℕ)]) : ℂ_[(p : ℕ)]) = (n : ℂ_[(p : ℕ)]) := by push_cast; rfl
  rw [← h, PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd p.2).2 hn
end PositivityTheory.Xgf.LocGen
