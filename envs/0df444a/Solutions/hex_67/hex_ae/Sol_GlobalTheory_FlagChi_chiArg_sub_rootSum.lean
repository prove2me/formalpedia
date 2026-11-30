-- Prove2me | solution 1 for GlobalTheory.FlagChi.chiArg_sub_rootSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:39:29.300195+00:00
-- url     : https://prove2.me/submissions/ae987a5b-ccec-4736-9532-ef555c1e50e4

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_5a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumMod
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_FlagChi_rootSum_eq
import Theorems.hex_a8.hex_ce.Thm_GlobalTheory_FlagChi_pair_zmod
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_55.hex_25.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sum
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_4a.hex_97.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_sigA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagChi
open Formalism.L2.SG.Pf.unitaryCongruence
namespace GlobalTheory.FlagChi
theorem _root_.solution : ∀ (I : AutInst) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I) (bw bwd : Fin k → VA I) (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F), IsRefFrame I g e0 f0 z0 bw bwd ew → I.n = 2 * ρ + k + 1 → ∀ β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F), IsLiftFrame I g (flagVec e0 f0 z0 bw bwd) β → (∀ i j, ZMod' I g (gramIn I β i j - flagGram (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) I.n ρ k i j)) → ∀ x : I.Gf, (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β → ZMod' I g (chiArg I e0 f0 z0 bw bwd x - rootSum ρ k ew (matIn I β x)) := by
  intro I g ρ k e0 f0 z0 bw bwd ew hF hn β hβ hG x hx
  obtain ⟨-, -, -, -, ⟨hid, hor, hint, -⟩, ⟨hw, hwd⟩, -, -⟩ := hF
  rw [rootSum_eq hn]
  unfold chiArg
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Z_add I g (Z_sum I g _ _ fun a _ => ?_) (Z_sum I g _ _ fun i _ => ?_)
  · have ha := a.2
    have key := pair_zmod I g ρ k _ β hβ hG x hx ⟨2 * ρ + k - a.1, by omega⟩
      ⟨if a.1 + 1 < ρ then a.1 + 1 else ρ + k, by split_ifs <;> omega⟩ ⟨a.1, by omega⟩ (by show 2 * ρ + k - a.1 ≠ _; omega)
      (by show a.1 = dualIdx ρ k (2 * ρ + k - a.1); unfold dualIdx; split_ifs <;> omega)
    have e1 : flagVec e0 f0 z0 bw bwd (2 * ρ + k - a.1) = f0 a := by
      unfold flagVec
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
      congr 1
      apply Fin.ext
      show 2 * ρ + k - (2 * ρ + k - a.1) = a.1
      omega
    have e2 : flagVec e0 f0 z0 bw bwd (if a.1 + 1 < ρ then a.1 + 1 else ρ + k) = nxt e0 z0 a := by
      unfold nxt
      by_cases h : a.1 + 1 < ρ
      · rw [if_pos h, dif_pos h]
        unfold flagVec
        rw [dif_pos h]
      · rw [if_neg h, dif_neg h]
        unfold flagVec
        rw [dif_neg (by omega), dif_neg (by omega), if_pos rfl]
    rw [← e1, ← e2]
    exact key
  · have hi := i.2
    by_cases h : i.1 + 1 < k
    swap
    · rw [dif_neg h, dif_neg h, sub_zero]
      exact Z_zero I g
    rw [dif_pos h, dif_pos h]
    have key := pair_zmod I g ρ k _ β hβ hG x hx ⟨ρ + (k - (i.1 + 1)), by omega⟩
      ⟨ρ + (i.1 + 1), by omega⟩ ⟨ρ + i.1, by omega⟩ (by show ρ + (k - (i.1 + 1)) ≠ _; omega)
      (by show ρ + i.1 = dualIdx ρ k (ρ + (k - (i.1 + 1))); unfold dualIdx; split_ifs <;> omega)
    have c : ∀ l : Fin k, flagVec e0 f0 z0 bw bwd (ρ + l.1) = bw l + bwd (Fin.rev l) := by
      intro l
      have hl := l.2
      have : (⟨ρ + l.1 - ρ, by omega⟩ : Fin k) = l := Fin.ext (by show ρ + l.1 - ρ = l.1; omega)
      unfold flagVec
      rw [dif_neg (by omega), dif_pos (by omega), this]
    have e1 : bwd i = sigA I ew • flagVec e0 f0 z0 bw bwd (ρ + (k - (i.1 + 1))) := by
      have := c (Fin.rev i)
      rw [Fin.val_rev, Fin.rev_rev] at this
      rw [this, smul_add, hw, smul_smul, mul_comm, hor, zero_smul, zero_add]
      exact hwd i
    have e2 : bw ⟨i.1 + 1, h⟩ = ew • flagVec e0 f0 z0 bw bwd (ρ + (i.1 + 1)) := by
      rw [c ⟨i.1 + 1, h⟩, smul_add, hwd, smul_smul, hor, zero_smul, add_zero]
      exact hw _
    rw [e1, e2, Matrix.mulVec_smul, hA_smul_left, hA_smul_right, sigA_sigA, ← mul_assoc, hid, ← mul_sub]
    exact Z_smul I g hint key
end GlobalTheory.FlagChi
