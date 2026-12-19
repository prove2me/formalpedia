-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.HTCoUniq.valuation_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:45:27.571955+00:00
-- url     : https://prove2.me/submissions/9217eaa8-112d-4b6b-b205-a8bff2ee4a14

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_dd.hex_d1.Thm_GlobalTheory_EmbInj_valuation_lt_one_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_Pst_Induces_valuation_lt_one_iff
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_TrueGeo_ExtConj_valuation_lt_one_iff
import Theorems.hex_10.hex_56.Thm_PI_InvTopW_norm_natCast_lt_one
import Theorems.hex_02.hex_bc.Thm_ReciprocityTheory_Neutral_Cmp_Compat_valuation_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
open ReciprocityTheory.Neutral.Cmp
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
omit [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
namespace GlobalTheory.LambdaValuationPowers.HTCoUniq
theorem _root_.solution (hj : Compat l A j) : A.valuation (l : Ω) < 1 := by
  rw [hj.valuation_lt_one_iff, map_natCast]; exact norm_natCast_lt_one
end GlobalTheory.LambdaValuationPowers.HTCoUniq
