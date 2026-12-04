-- Prove2me | solution 1 for GlobalTheory.JSW.Cut.Block.exists_blocks_cell_cor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:20.598484+00:00
-- url     : https://prove2.me/submissions/d1bd6eef-d30c-4ec3-907f-a26a2ba96b92

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_a7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockGroupUnipotentDoubleCosetCellBlockDia
import Theorems.hex_d8.hex_7b.Thm_GlobalTheory_JSW_Cut_Block_mir_left_inj
import Theorems.hex_e8.hex_9c.Thm_GlobalTheory_JSW_KirFin_continuous_cor
import Theorems.hex_cd.hex_5c.Thm_GlobalTheory_JSW_KirFin_exists_mir
import Theorems.hex_20.hex_64.Thm_GlobalTheory_JSW_KirFin_isCompact_blocks
import Theorems.hex_30.hex_41.Thm_GlobalTheory_JSW_KirFin_lr_mir
import Theorems.hex_05.hex_e6.Thm_GlobalTheory_JSW_KirFin_lr_mul_congr
import Theorems.hex_fa.hex_9f.Thm_GlobalTheory_JSW_KirFin_lr_of_mem
import Theorems.hex_73.hex_03.Thm_GlobalTheory_JSW_KirFin_mir_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut GlobalTheory.JSW.Cut.Block
open GlobalTheory.JSW.KirFin GlobalTheory.SmGL
variable {F : Type} [NormedField F] {m : ℕ}
namespace GlobalTheory.JSW.Cut.Block
theorem _root_.solution : ∀ {F : Type} [NormedField F] {m : ℕ} (U : Subgroup (GL (Fin (m + 2)) F)), IsCompact (U : Set (GL (Fin (m + 2)) F)) → IsOpen (U : Set (GL (Fin (m + 2)) F)) → ∃ B : Subgroup (GL (Fin (m + 1)) F), IsCompact (B : Set (GL (Fin (m + 1)) F)) ∧ IsOpen (B : Set (GL (Fin (m + 1)) F)) ∧ (∀ b, GlobalTheory.JSW.KirFin.cor b ∈ U → b ∈ B) ∧ ∀ h₀ h : GL (Fin (m + 1)) F, GlobalTheory.JSW.KirFin.cor h ∈ GlobalTheory.JSW.Cut.cell (GlobalTheory.JSW.KirFin.cor h₀) (U : Set (GL (Fin (m + 2)) F)) ↔ h ∈ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin (m + 1)) F)) := by
  intro F _ m U hUc hUo
  refine ⟨blocks U, isCompact_blocks hUc, ?_, fun b hb => ⟨0, hb⟩, fun h₀ h => ?_⟩
  · exact Subgroup.isOpen_mono (H₁ := U.comap cor) (fun b hb => ⟨0, hb⟩) (hUo.preimage continuous_cor)
  constructor
  · rintro ⟨n, hn, u, hu, e⟩
    obtain ⟨n', x, rfl⟩ := exists_mir (lr_of_mem hn)
    have hlu : lr u = lr 1 := by
      have h1 : lr (cor h) = lr (1 * u) := by
        rw [e]
        refine lr_mul_congr ?_ u
        rw [lr_mul_congr (lr_of_mem hn) _, one_mul]
        exact lr_mir h₀ 0
      rw [one_mul] at h1
      rw [← h1]
      exact lr_mir h 0
    obtain ⟨a, y, rfl⟩ := exists_mir hlu
    refine ⟨n', mir_mem_iff.1 hn, a, ⟨y, hu⟩, ?_⟩
    change mir h 0 = mir n' x * mir h₀ 0 * mir a y at e
    rw [mir_mul, mir_mul] at e
    exact mir_left_inj e
  · rintro ⟨n', hn', a, ⟨y, hy⟩, rfl⟩
    refine ⟨mir n' (-((n' * h₀).val *ᵥ y)), mir_mem_iff.2 hn', mir a y, hy, ?_⟩
    change mir (n' * h₀ * a) 0 = mir n' _ * mir h₀ 0 * mir a y
    rw [mir_mul, mir_mul, mulVec_zero, zero_add, add_neg_cancel]
end GlobalTheory.JSW.Cut.Block
