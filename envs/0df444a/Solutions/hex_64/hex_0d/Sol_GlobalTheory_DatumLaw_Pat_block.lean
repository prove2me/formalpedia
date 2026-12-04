-- Prove2me | solution 1 for GlobalTheory.DatumLaw.Pat.block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:55:41.838461+00:00
-- url     : https://prove2.me/submissions/a66dcf87-2cdc-4893-8968-7917193b241b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_68.hex_9b.Thm_GlobalTheory_DatumLaw_dB_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {κ : Type} [CommRing κ]
variable {k rS r t a : ℕ} {A B C : ℕ → ℕ → κ}
namespace GlobalTheory.DatumLaw
namespace Pat
theorem _root_.solution (hA : Pat k rS r t a A) (hB : Pat k rS r t a B)
    (hC : ∀ p p', p < a → p' < a → C p p' = ∑ l ∈ Finset.range a, A p l * B l p') {i : ℕ} (hi : r + i * t + t ≤ a) :
    dB C (r + i * t) t = dB A (r + i * t) t * dB B (r + i * t) t := by
  have hd : ∀ u, u < t → (r + i * t + u - r) / t = i := fun u hu => by
    rw [show r + i * t + u - r = u + i * t by omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, zero_add]
  refine dB_mul hi (fun u l hu hl => ?_) (fun u l hu h1 h2 => ?_) fun u u' hu hu' => hC _ _ (by omega) (by omega)
  · by_cases hlr : l < r
    · exact (hA.1 l hlr).2 _ (by omega) (by omega) (Or.inl (by omega))
    · refine hA.2 _ _ (by omega) (by omega) (by omega) ?_
      rw [hd u hu, Nat.div_lt_iff_lt_mul (by omega)]
      omega
  · refine hB.2 _ _ (by omega) (by omega) h2 ?_
    rw [hd u hu, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul]
    omega
end Pat
end GlobalTheory.DatumLaw
