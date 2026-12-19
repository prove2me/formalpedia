-- Prove2me | solution 1 for GlobalTheory.Ord2.norm_natCast_l_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:12:10.833254+00:00
-- url     : https://prove2.me/submissions/b8e3ae10-16b1-41de-8a62-6db4499ab990

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_ec.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMemCoef
import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Theorems.hex_c9.hex_23.Thm_GlobalTheory_Ord2_norm_natCast_l
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6f.hex_ec.Thm_GlobalTheory_UnramValue_norm_natCast_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2
theorem _root_.solution : ‖((l : ℕ) : Qbar l)‖ < 1 := by
  rw [norm_natCast_l]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
end GlobalTheory.Ord2
