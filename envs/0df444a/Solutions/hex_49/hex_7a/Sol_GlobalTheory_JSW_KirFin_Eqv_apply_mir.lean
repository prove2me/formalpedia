-- Prove2me | solution 1 for GlobalTheory.JSW.KirFin.Eqv.apply_mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:47.576594+00:00
-- url     : https://prove2.me/submissions/4eb8ef27-b6d3-47d3-9ce9-7b7ebbb3b3d2

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Theorems.hex_4c.hex_05.Thm_GlobalTheory_JSW_KirFin_mir_eq
import Theorems.hex_73.hex_03.Thm_GlobalTheory_JSW_KirFin_mir_mem_iff
import Theorems.hex_f4.hex_a7.Thm_GlobalTheory_JSW_KirFin_superDiag_mir
import Theorems.hex_b2.hex_a1.Thm_P2M_GlobalTheory_JSW_KirFin_superDiag_one__f297e01f1b27

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]
variable {m : ℕ}
namespace GlobalTheory.JSW.KirFin
namespace Eqv
theorem _root_.solution {ψ : AddChar F ℂ} {W : GL (Fin (m + 2)) F → ℂ} (h : Eqv ψ W) (g : GL (Fin (m + 1)) F)
    (x : Fin (m + 1) → F) : W (mir g x) = ψ (x (Fin.last m)) * W (cor g) := by
  rw [mir_eq, h _ (mir_mem_iff.2 (one_mem _)), superDiag_mir, superDiag_one', zero_add]
  rfl
end Eqv
end GlobalTheory.JSW.KirFin
