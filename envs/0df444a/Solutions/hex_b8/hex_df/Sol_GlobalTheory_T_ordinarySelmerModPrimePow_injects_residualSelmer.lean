-- Prove2me | solution 1 for GlobalTheory.T.ordinarySelmerModPrimePow_injects_residualSelmer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:22:04.917635+00:00
-- url     : https://prove2.me/submissions/97696221-a918-426a-937d-4a86f691cc37

import Mathlib
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerModPrimePowInjectsResidualSelmer
import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerModPrimePowInjectsResidualSelmerStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_27.hex_99.Thm_GlobalTheory_Ord2_SelLower_sel_lower
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ (c : Coef l) (hint : ∀ s i j, mat W s i j ∈ c.O) (hN : ∀ a ∈ NS Ω (S : Set Pl), W a = 1) (n : ℕ), 1 ≤ n → ∃ cls : (G ℚ Ω → Fin 2 → Qbar l) → H1 (rhoS c n W hint S hN), (∀ y, GwCount.SelN c n S A W y → cls y ∈ SelG c n W hint S hN A) ∧ ∀ y y', GwCount.SelN c n S A W y → GwCount.SelN c n S A W y' → cls y = cls y' → Cob1 c n W ⊤ (y - y') := by
  first | exact @GlobalTheory.Ord2.SelLower.sel_lower | exact GlobalTheory.Ord2.SelLower.sel_lower | (intros; apply GlobalTheory.Ord2.SelLower.sel_lower <;> assumption)
end _root_.GlobalTheory.T
