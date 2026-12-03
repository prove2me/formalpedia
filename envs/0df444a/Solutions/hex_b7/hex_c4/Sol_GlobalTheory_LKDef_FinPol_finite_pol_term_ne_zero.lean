-- Prove2me | solution 1 for GlobalTheory.LKDef.FinPol.finite_pol_term_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:43:24.303985+00:00
-- url     : https://prove2.me/submissions/e8aeaa32-43eb-49d8-86ac-2f338e09bada

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedGammaIrr
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpairEigenRootNormSq
import Definitions.hex_bb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinpolyDefinitePairsTermNeZero
import Theorems.hex_24.hex_d7.Thm_GlobalTheory_LKDef_FinPol_integral_of_term_ne_zero
import Theorems.hex_1d.hex_21.Thm_GlobalTheory_LKDef_FinPol_finite_pol_int
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_LKBound_integral_of_term_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.FinPol
open GlobalTheory.LKMid.Northcott
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKDef.FinPol
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 →
    ∀ (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f →
      (∀ k ∈ L.K.toSubgroup, ∀ k' ∈ L.K.toSubgroup, ∀ g, f (k * g * k') = f g) →
    ∀ (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ), IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' →
      (∀ k ∈ K', ∀ k' ∈ K', ∀ g, f' (k * g * k') = f' g) →
      {P0 : Polynomial G.F | ∃ P : GlobalTheory.LKDef.DPair G, P.pol = P0 ∧ Irreducible P.pol ∧
        P.term L.K.toSubgroup f 1 K' f' ≠ 0}.Finite := by
  intro p _ G _ L f hf _ K' f' hf' _
  obtain ⟨N, hN, hb⟩ := integral_of_term_ne_zero p G L f 1 K' f' one_pos hf hf'
  refine (finite_pol_int G N hN).subset ?_
  rintro _ ⟨P, rfl, hi, ht⟩
  exact ⟨P, rfl, hb P hi ht⟩
end GlobalTheory.LKDef.FinPol
