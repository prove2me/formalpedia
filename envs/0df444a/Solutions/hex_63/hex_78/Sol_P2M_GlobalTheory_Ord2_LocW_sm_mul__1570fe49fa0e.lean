-- Prove2me | solution 1 for P2M_GlobalTheory_Ord2_LocW_sm_mul__1570fe49fa0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:11:23.568078+00:00
-- url     : https://prove2.me/submissions/5ab08960-1c11-455a-8aa3-5aef94a99df0

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtensionStatement
import Definitions.hex_af.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlace
import Theorems.hex_2e.hex_f9.Thm_GlobalTheory_Ord2_LocW_sm_mul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_2d.hex_75.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_sm_mul
import Theorems.hex_b6.hex_c3.Thm_GlobalTheory_DRFil_sm_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_75.hex_7d.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_mul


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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.LocW
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.LocW
theorem _root_.solution {L : ℝ} {k x : Qbar l} (hx : ‖x‖ ≤ L) (hk : ‖k‖ ≤ 1) : ‖x * k‖ ≤ L := by
  rw [mul_comm]; exact sm_mul hk hx
end GlobalTheory.Ord2.LocW
