-- Prove2me | solution 1 for GlobalTheory.TwistGoodCompare.nonneg_of_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:10:18.381017+00:00
-- url     : https://prove2.me/submissions/e8932b8f-e7c4-4af5-a48a-2660838b39f6

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
import Theorems.hex_f8.hex_9c.Thm_GlobalTheory_TwistGoodCompare_mem_below
import Theorems.hex_be.hex_15.Thm_GlobalTheory_TwistGoodCompare_val_eq_zero_of_not_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems (TwDatum Twisted SameBelow SamePair LiesUnder TwistedPlaceSettings namedPrimes expDat GoodDatum GoodSystem
  recorded ExistsChoice WithToricIntegralityConstant FamTwGood TwGoodClosed)
open GlobalTheory GlobalTheory.TwistGoodCompare
variable {D : D7}
namespace GlobalTheory.TwistGoodCompare
theorem _root_.solution {w w' : D.what₂.places.Pl} (h : below w = below w') (x : ↥D.LL0)
    (hx : 0 ≤ D.what₂.places.val w (x : D.what₂.LL)) : 0 ≤ D.what₂.places.val w' (x : D.what₂.LL) := by
  obtain ⟨n, ⟨d, hd⟩, e | e⟩ := (below w).exists_primeCompl_mul_eq_or_mul_eq (K := ↥D.LL0) x
  · have e' : (x : D.what₂.LL) * ((d : ↥D.LL0) : D.what₂.LL) = ((n : ↥D.LL0) : D.what₂.LL) := by
      exact_mod_cast congrArg Subtype.val e
    have h1 := (D.what₂.places.val w').map_mul (x : D.what₂.LL) ((d : ↥D.LL0) : D.what₂.LL)
    rw [e', val_eq_zero_of_not_mem w' (x := d) (h ▸ hd), add_zero] at h1
    rw [← h1]
    exact val_int_nonneg w' (isIntegral_coe n)
  · have e' : (x : D.what₂.LL) * ((n : ↥D.LL0) : D.what₂.LL) = ((d : ↥D.LL0) : D.what₂.LL) := by
      exact_mod_cast congrArg Subtype.val e
    have h1 := (D.what₂.places.val w).map_mul (x : D.what₂.LL) ((n : ↥D.LL0) : D.what₂.LL)
    rw [e', val_eq_zero_of_not_mem w hd] at h1
    have hn : n ∉ (below w).asIdeal := fun hn => by
      have := lt_of_lt_of_le ((mem_below w n).1 hn) (le_add_of_nonneg_left hx)
      rw [← h1] at this
      exact lt_irrefl _ this
    have h2 := (D.what₂.places.val w').map_mul (x : D.what₂.LL) ((n : ↥D.LL0) : D.what₂.LL)
    rw [e', val_eq_zero_of_not_mem w' (x := d) (h ▸ hd), val_eq_zero_of_not_mem w' (x := n) (h ▸ hn), add_zero] at h2
    exact h2.le
end GlobalTheory.TwistGoodCompare
