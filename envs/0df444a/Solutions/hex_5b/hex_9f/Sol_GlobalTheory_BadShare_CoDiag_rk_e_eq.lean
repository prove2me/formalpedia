-- Prove2me | solution 1 for GlobalTheory.BadShare.CoDiag.rk_e_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:11:29.33781+00:00
-- url     : https://prove2.me/submissions/fdd0a222-ece9-4fc4-96f5-66fb38b8665e

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape
import Theorems.hex_2b.hex_95.Thm_GlobalTheory_BadShare_CoDiag_rk_eq_of_conj
import Theorems.hex_db.hex_a6.Thm_GlobalTheory_BadShare_CoDiag_exists_potential
import Theorems.hex_2a.hex_77.Thm_GlobalTheory_BadShare_CoDiag_exists_unit_shift
import Theorems.hex_4a.hex_b0.Thm_GlobalTheory_BadShare_CoDiag_conj_diagUnit_apply
import Theorems.hex_fd.hex_1c.Thm_GlobalTheory_BadShare_CoDiag_mem_conj_diagUnit
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_BadShare_CoDiag_edge_lt
import Theorems.hex_3a.hex_0e.Thm_GlobalTheory_BadShare_CoDiag_edge_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.CoDiag
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ (GG g N) M), ∀ L L' : Lev g N, L.sharp = L'.sharp → L.s = L'.s → L.k = L'.k →
    rk ρ L.e = rk ρ L'.e := by
  intro g _ N M _ _ _ ρ L L' h1 h2 h3
  have hM : L'.Mem = L.Mem := by
    funext u
    unfold Lev.Mem
    rw [h1, h2, h3]
  have hE : L'.Edge = L.Edge := by
    funext a b
    unfold Lev.Edge
    rw [h1, h2, h3]
  obtain ⟨c, hc⟩ := exists_unit_shift g L.ψ L'.ψ L.hψ L'.hψ
  obtain ⟨t, ht⟩ := exists_potential L.Edge (edge_lt L) (edge_unique L) (fun a => c * L'.co a * (L.co a)⁻¹)
  refine rk_eq_of_conj ρ _ _ (diagUnit t) fun u => ?_
  have hchi : L'.chi (diagUnit t * u * (diagUnit t)⁻¹) = L.chi u := by
    unfold Lev.chi
    rw [hc, hE, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rw [conj_diagUnit_apply, ht a b hab]
      simp only [Units.val_inv_eq_inv_val, Units.val_mul]
      have := (t a).ne_zero
      have := c.ne_zero
      have := (L.co a).ne_zero
      have := (L'.co a).ne_zero
      field_simp
    · simp
  unfold Lev.e eps
  rw [hchi, hM]
  simp only [mem_conj_diagUnit]
end GlobalTheory.BadShare.CoDiag
