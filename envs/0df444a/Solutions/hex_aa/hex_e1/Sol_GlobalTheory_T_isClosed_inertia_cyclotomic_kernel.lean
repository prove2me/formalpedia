-- Prove2me | solution 1 for GlobalTheory.T.isClosed_inertia_cyclotomic_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:08:26.274243+00:00
-- url     : https://prove2.me/submissions/f0bd0f99-3c94-4c6b-8c85-90945c51b979

import Mathlib
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernelStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_ab.hex_38.Thm_GlobalTheory_isClosed_Ine_inf_ker_cycMod
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω] (A : ValuationSubring Ω) (m : ℕ), IsClosed ((Ine (F := ℚ) A ⊓ (cycMod ℚ Ω l m).ker : Subgroup (G ℚ Ω)) : Set (G ℚ Ω)) := by
  first | exact @GlobalTheory.isClosed_Ine_inf_ker_cycMod | exact GlobalTheory.isClosed_Ine_inf_ker_cycMod | (intros; apply GlobalTheory.isClosed_Ine_inf_ker_cycMod <;> assumption)
end _root_.GlobalTheory.T
