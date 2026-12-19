-- Prove2me | solution 1 for GlobalTheory.K4.TwistClauses.chiK_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T19:06:58.211788+00:00
-- url     : https://prove2.me/submissions/3aefb076-a147-46cb-9327-48007e882ccf

import Mathlib
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_f9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUse
import Definitions.hex_de.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEqOneOfIsUnitToZModPow
import Theorems.hex_5b.hex_79.Thm_GlobalTheory_K4_TwistClauses_exists_cycRes_eq
import Theorems.hex_84.hex_b0.Thm_GlobalTheory_K4_TwistClauses_chi_pow
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_89.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_chi_pow
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f4.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_chi_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TwistClauses
variable {l : ℕ} [hl : Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable {ψ : ZMod l → Qbar l} {χ : G ℚ Ω →* (Qbar l)ˣ}
namespace GlobalTheory.K4.TwistClauses
theorem _root_.solution [IsAlgClosure ℚ Ω] (hχ : ∀ s, (χ s : Qbar l) = ψ (cycRes l Ω s)) {r : ℕ} (hr : r ≠ 0)
    (x : (ZMod (l ^ r))ˣ) : chiK l ψ r x ^ (l - 1) = 1 := by
  obtain ⟨t, ht⟩ := exists_cycRes_eq (Ω := Ω) hr x
  rw [chiK, ← ht, ← hχ]
  exact chi_pow hχ t
end GlobalTheory.K4.TwistClauses
