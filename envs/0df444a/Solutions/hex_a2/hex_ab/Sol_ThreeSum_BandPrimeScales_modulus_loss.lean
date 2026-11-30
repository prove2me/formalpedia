-- Prove2me | solution 1 for ThreeSum.BandPrimeScales.modulus_loss
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:34:23.036285+00:00
-- url     : https://prove2.me/submissions/cb237245-dab7-4ea1-ab07-6c212ff60fc8

import Definitions.hex_45.hex_76.Def_Submission_ThreeSum_LightBandPrimeConstruction
import Definitions.hex_e8.hex_c0.Def_Submission_ThreeSum_BandRawAScore
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_5a.hex_f0.Def_Submission_ThreeSum_BandPrimeScales
import Theorems.hex_26.hex_02.Thm_ThreeSum_BandPrimeScales_modulus_bounds
import Theorems.hex_b9.hex_db.Thm_ThreeSum_BandPrimeChoice_modulus_bounds
import Theorems.hex_61.hex_ee.Thm_ThreeSum_LightBandPrimeConstruction_modulus_bounds
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightPrimeChain_modulus_bounds
import Theorems.hex_8a.hex_42.Thm_ThreeSum_PrimeChain_modulus_bounds
import Definitions.hex_2f.hex_8b.Def_WeightedCache3SUM_Alias_9e4cafb1427c81bb


set_option autoImplicit false
open ThreeSum ThreeSum.BandPrimeScales
open BandCandidateRows Scales BandScales CostLedger
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
namespace ThreeSum.BandPrimeScales
theorem _root_.solution (n nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    radix n ≤ primeLoss radix n*modulus n nA nB nC A B C rs :=
  primeDepth_loss_bound radix (modulus_bounds n nA nB nC A B C rs).1
end ThreeSum.BandPrimeScales
