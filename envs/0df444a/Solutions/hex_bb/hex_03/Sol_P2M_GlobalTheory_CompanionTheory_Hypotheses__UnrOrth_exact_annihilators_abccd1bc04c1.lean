-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exact_annihilators_abccd1bc04c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:38.410966+00:00
-- url     : https://prove2.me/submissions/8f0aacc1-62a1-470e-b1f7-93856475787f

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_6b.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_of_le_of_card_591727fbe378
import Theorems.hex_0d.hex_93.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_mul_card_perp_efc86d183ea2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_22.hex_cc.Thm_GlobalTheory_ZModDual_card_dual_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
namespace GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
theorem _root_.solution (n : ℕ) [NeZero n] {Q P : Type} [AddCommGroup Q] [Module (ZMod n) Q]
    [Finite Q] [AddCommGroup P] [Module (ZMod n) P] [Finite P]
    (B : Q →ₗ[ZMod n] P →ₗ[ZMod n] ZMod n) (hB : Function.Bijective B)
    (hB' : Function.Bijective B.flip) (U : Submodule (ZMod n) P) (V : Submodule (ZMod n) Q)
    (hUV : ∀ y ∈ V, ∀ x ∈ U, B y x = 0) (hcard : Nat.card U * Nat.card V = Nat.card P) :
    (∀ x, x ∈ U ↔ ∀ y ∈ V, B y x = 0) ∧ (∀ y, y ∈ V ↔ ∀ x ∈ U, B y x = 0) := by
  have hQP : Nat.card Q = Nat.card P :=
    (Nat.card_eq_of_bijective B hB).trans (GlobalTheory.ZModDual.card_dual_eq n P)
  have c1 := card_mul_card_perp n B hB U
  have c2 := card_mul_card_perp n B.flip hB' V
  have hUpos : 0 < Nat.card U := Nat.card_pos
  have hVpos : 0 < Nat.card V := Nat.card_pos
  have eV : V = U.dualAnnihilator.comap B := by
    refine eq_of_le_of_card (fun y hy => ?_) ?_
    · exact (Submodule.mem_dualAnnihilator _).2 fun x hx => hUV y hy x hx
    · exact (Nat.eq_of_mul_eq_mul_left hUpos (c1.trans hcard.symm)).le
  have eU : U = V.dualAnnihilator.comap B.flip := by
    refine eq_of_le_of_card (fun x hx => ?_) ?_
    · exact (Submodule.mem_dualAnnihilator _).2 fun y hy => hUV y hy x hx
    · rw [mul_comm] at hcard
      exact (Nat.eq_of_mul_eq_mul_left hVpos (c2.trans (hQP.trans hcard.symm))).le
  refine ⟨fun x => ?_, fun y => ?_⟩
  · conv_lhs => rw [eU]
    exact Submodule.mem_dualAnnihilator _
  · conv_lhs => rw [eV]
    exact Submodule.mem_dualAnnihilator _
end GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
