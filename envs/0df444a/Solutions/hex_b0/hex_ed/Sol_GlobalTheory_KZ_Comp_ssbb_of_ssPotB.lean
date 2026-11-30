-- Prove2me | solution 1 for GlobalTheory.KZ.Comp.ssbb_of_ssPotB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:07.692795+00:00
-- url     : https://prove2.me/submissions/61d367aa-ebf8-4c84-8f63-10a12269647a

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquivStatement
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialSpanHeckeLetterStableStatement
import Definitions.hex_99.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemKummerStatement
import Definitions.hex_19.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemVBStatement
import Definitions.hex_e0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRelatedPairFstEqZeroOfTrivialStatement
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleTensorOfSemisimplePotentials
import Theorems.hex_db.hex_d2.Thm_GlobalTheory_KZ_Comp_lift_mem_lam
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_5b.hex_66.Thm_GlobalTheory_T_exists_eichlerShimuraPotential_of_mem_VB
import Theorems.hex_81.hex_63.Thm_GlobalTheory_T_exists_eichlerShimuraPotential_of_mem_kummer
import Theorems.hex_6b.hex_79.Thm_GlobalTheory_T_kummerPotentialSpan_hecke_letter_stable
import Theorems.hex_14.hex_16.Thm_GlobalTheory_T_kummerRelatedPair_fst_eq_zero_of_trivial
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_T_semisimpleHeckePoly_transport_ringEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Comp
namespace GlobalTheory.KZ.Comp
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l w : ℕ) [Fact l.Prime], l ≠ 2 → 5 ≤ N → Nat.Coprime N l → Odd w → ∀ {E : Type} [Field E] [Algebra ℤ_[l] E] (ι : E ≃+* ℂ) (lam : Letter → E), SSPotB N l w (fun T => ι (lam T)) → X.SSBB N l w E lam := by
  intro Ω _ _ _ ε X hε hj N l w _ hl2 hN hNl hw E _ _ ι lam hSS
  haveI : CharZero E := RingHom.charZero ι.toRingHom
  obtain ⟨P, hPA, hP1, hP⟩ := GlobalTheory.T.semisimpleHeckePoly_transport_ringEquiv N l w ι lam hSS
  refine ⟨P, hPA, hP1, fun x hx T hT => ?_⟩
  obtain ⟨G, hG, hxG⟩ := GlobalTheory.T.exists_eichlerShimuraPotential_of_mem_VB ε X N l w (GlobalTheory.T.exists_eichlerShimuraPotential_of_mem_kummer ε X hε hj N l w hl2 hN hNl hw) x hx
  have h1 := lift_mem_lam ε X N l P (x, G) hxG
  have h2 := GlobalTheory.T.kummerPotentialSpan_hecke_letter_stable ε X N l T _ h1
  have h3 := (H3.abelian₂ X l E).sub_mem h2 ((H3.abelian₂ X l E).smul_mem (lam T) h1)
  have h4 : ((X.opV N l E T - lam T • (1 : Module.End E (E ⊗[ℤ_[l]] X.Fn l)))
        (FreeAlgebra.lift E (X.opV N l E) P x),
      (opL E N l T - lam T • (1 : Module.End E (ℂ → MvPolynomial (Fin 2) E)))
        (FreeAlgebra.lift E (opL E N l) P G)) ∈ H3.abelian₂ X l E := by
    simpa using h3
  exact GlobalTheory.T.kummerRelatedPair_fst_eq_zero_of_trivial ε X hε hj N l w (by omega) inferInstance _ _ h4 (hP G hG T hT)
end GlobalTheory.KZ.Comp
