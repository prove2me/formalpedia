-- Prove2me | solution 1 for PositivityTheory.Xgf.NR.good_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:18:47.375813+00:00
-- url     : https://prove2.me/submissions/b0182ccc-1289-497f-a5a5-7b3c86547a84

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR
namespace PositivityTheory.Xgf.NR
theorem _root_.solution {x : ℚ} (hx : Good x) : Good x⁻¹ := by
  have e : ∀ p : Nat.Primes, Real.log ‖((x⁻¹ : ℚ) : ℂ_[p])‖ = -Real.log ‖(x : ℂ_[p])‖ :=
    fun p => by rw [Rat.cast_inv, norm_inv, Real.log_inv]
  refine ⟨hx.1.subset fun p hp => ?_, ?_⟩
  · intro h; exact hp (by rw [e, h, neg_zero])
  · rw [Rat.cast_inv, norm_inv, Real.log_inv, finsum_congr e, finsum_neg_distrib]
    linarith [hx.2]
end PositivityTheory.Xgf.NR
