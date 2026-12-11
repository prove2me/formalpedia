-- Prove2me | solution 1 for GlobalTheory.FrobOrbit.cm_generator_sq_quadratic_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T21:01:22.899826+00:00
-- url     : https://prove2.me/submissions/5c46fe22-73e6-4672-8a7e-0ce03610863a

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRing
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjEqNegOfSqEqNegNat
import Definitions.hex_4c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitOfUnramifiedPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
open GlobalTheory GlobalTheory.FrobOrbit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
namespace GlobalTheory.FrobOrbit
theorem _root_.solution : ∃ m : 𝓞 E, H.w0 ^ 2 = H.w0 - 2 * m := by
  obtain ⟨n, hn⟩ : ∃ n, H.d + 1 = 8 * n := ⟨(H.d + 1) / 8, by have := H.d_mod; omega⟩
  refine ⟨n, ?_⟩
  have h1 : (H.d : 𝓞 E) + 1 = 8 * n := by exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 E) hn
  have h4 : (4 : 𝓞 E) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  have h2 := H.rt_sq
  have h3 := H.two_weight_eq_one_add_root
  linear_combination (2 * H.w0 + H.rt - 1) * h3 + h2 - h1
end GlobalTheory.FrobOrbit
