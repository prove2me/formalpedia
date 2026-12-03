-- Prove2me | solution 1 for GlobalTheory.MemLoc.FrobLaws.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:51:31.640149+00:00
-- url     : https://prove2.me/submissions/dc1293cb-dbdb-4883-9588-506949276232

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FrobLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Polynomial
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.FrobLaws
theorem _root_.solution {x : Om l} (hx : x ∈ MaximalUnramifiedExtension l) :
    ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧
      ∀ h h' : GQ l, (∀ ζ : Om l, ζ ^ m = 1 → h ζ = h' ζ) → h x = h' x := by
  have key : ∀ {a b : Om l}, (∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧
      ∀ h h' : GQ l, (∀ ζ : Om l, ζ ^ m = 1 → h ζ = h' ζ) → h a = h' a) →
      (∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧
      ∀ h h' : GQ l, (∀ ζ : Om l, ζ ^ m = 1 → h ζ = h' ζ) → h b = h' b) →
      ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧
      ∀ h h' : GQ l, (∀ ζ : Om l, ζ ^ m = 1 → h ζ = h' ζ) → h a = h' a ∧ h b = h' b := by
    rintro a b ⟨m, hm, hlm, ha⟩ ⟨n, hn, hln, hb⟩
    refine ⟨m * n, Nat.mul_pos hm hn, fun hd => ((hl.out.dvd_mul).1 hd).elim hlm hln,
      fun h h' H => ⟨ha h h' fun ζ hζ => H ζ ?_, hb h h' fun ζ hζ => H ζ ?_⟩⟩
    · rw [pow_mul, hζ, one_pow]
    · rw [mul_comm, pow_mul, hζ, one_pow]
  unfold MaximalUnramifiedExtension at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, hlm, hx⟩ := hx
    exact ⟨m, hm, hlm, fun h h' H => H x hx⟩
  | algebraMap c =>
    exact ⟨1, one_pos, hl.out.not_dvd_one, fun h h' _ => by rw [h.commutes, h'.commutes]⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm, hlm, H⟩ := key ha hb
    exact ⟨m, hm, hlm, fun h h' H' => by rw [map_add, map_add, (H h h' H').1, (H h h' H').2]⟩
  | inv a _ ha =>
    obtain ⟨m, hm, hlm, H⟩ := ha
    exact ⟨m, hm, hlm, fun h h' H' => by rw [map_inv₀, map_inv₀, H h h' H']⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm, hlm, H⟩ := key ha hb
    exact ⟨m, hm, hlm, fun h h' H' => by rw [map_mul, map_mul, (H h h' H').1, (H h h' H').2]⟩
end GlobalTheory.MemLoc.FrobLaws
