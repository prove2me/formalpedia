-- Prove2me | solution 1 for GlobalTheory.UnrEuler.unrFac_nu_nat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:20:14.892614+00:00
-- url     : https://prove2.me/submissions/1428ab60-3c8d-464a-bc84-fc48e585da37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_54.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinVac
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZero
import Theorems.hex_e0.hex_c8.Thm_GlobalTheory_UnrEuler_unrFac_ne_zero_of_re_pos
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory GlobalTheory.UnrEuler
namespace GlobalTheory.UnrEuler
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (B : Base F E)
    (X : Chars F E) (a a' : ℕ), X.IsGood B a a' → ∀ (𝔞 : FractionalIdeal (𝓞 E)⁰ E) (k : ℕ), 1 ≤ k → ∀ v, v ∉ X.T →
      unrFac X.ν 𝔞 (k : ℂ) v ≠ 0 := by
  intro F E _ _ _ _ _ B X a a' _ 𝔞 k hk v _
  refine unrFac_ne_zero_of_re_pos _ _ ?_ v
  rw [Complex.natCast_re]
  exact_mod_cast hk
end GlobalTheory.UnrEuler
