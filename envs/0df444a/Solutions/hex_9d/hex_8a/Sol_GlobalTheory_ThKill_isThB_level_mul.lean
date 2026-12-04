-- Prove2me | solution 1 for GlobalTheory.ThKill.isThB_level_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:00:06.335332+00:00
-- url     : https://prove2.me/submissions/91860f53-6ae1-4edb-87eb-f84084bdb143

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsionStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKillsFplusDiscreteForm
import Theorems.hex_b3.hex_1b.Thm_GlobalTheory_ThKill_gamma1_le_of_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThKill
namespace GlobalTheory.ThKill
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (A : ValuationSubring Ω)
    (N M l n : ℕ) [Fact l.Prime] (b : X.Fn l) (φ : HahnSeries ℚ Ω) (h : IsThB X A N l n b φ) :
    IsThB X A (N * M) l n b φ := by
  obtain ⟨f, hI, hc, hδ, hD⟩ := h
  have hle : CongruenceSubgroup.Gamma1 (N * M * l ^ n) ≤ CongruenceSubgroup.Gamma1 (N * l ^ n) :=
    gamma1_le_of_dvd ⟨M, by ring⟩
  refine ⟨f, fun γ hγ => hI γ (hle hγ), hc, fun δ hδ' hneg => ?_, hD⟩
  obtain ⟨g, hg, e⟩ := hδ δ (gamma1_le_of_dvd (dvd_mul_right N M) hδ') hneg
  exact ⟨g, fun γ hγ => hg γ (hle hγ), e⟩
end GlobalTheory.ThKill
