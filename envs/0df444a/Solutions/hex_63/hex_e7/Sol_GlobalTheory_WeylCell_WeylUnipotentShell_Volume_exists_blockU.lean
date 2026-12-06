-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.Volume.exists_blockU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:32:46.574768+00:00
-- url     : https://prove2.me/submissions/168ff9d9-ebff-4863-91eb-71b2a742fccc

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary
import Theorems.hex_53.hex_27.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockHom_injective
import Theorems.hex_85.hex_22.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockHom_submatrix
import Theorems.hex_69.hex_a3.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_InBlock_out
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_LGrp_mem_borelU_U


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory.WeylCell.WeylUnipotentShell.Volume
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.WeylCell.WeylUnipotentShell.Volume
theorem _root_.solution {σ : L →+* L} {A : Fin n} (hA : A.rev.val = A.val + 2) {u : GU σ n} (hu : InBlock A u) :
    ∃ w, blockU σ A hA w = u := by
  set e := three A hA with he
  have h1 := blockHom_submatrix e _ (hu.out hA)
  set X := (u.1.val).submatrix e e with hX
  have hinv := (mem_GU_iff_adjJ σ _).1 u.2
  have h2 : blockHom e (adjJ σ X) = (u.1⁻¹).val := by
    rw [← adjJ_blockHom σ e (three_rev A hA), h1, hinv]
  have h3 : X * adjJ σ X = 1 := blockHom_injective e (by rw [map_mul, map_one, h1, h2, Units.mul_inv])
  have h4 : adjJ σ X * X = 1 := blockHom_injective e (by rw [map_mul, map_one, h1, h2, Units.inv_mul])
  let g : GL (Fin 3) L := ⟨X, adjJ σ X, h3, h4⟩
  have hg : g ∈ GU σ 3 := (mem_GU_iff_adjJ σ g).2 rfl
  refine ⟨⟨⟨g, hg⟩, (mem_borelU_U σ 3 _).2 ⟨fun a b hab => hu.1.1 (e a) (e b) ?_, fun a => hu.1.2 (e a)⟩⟩,
    Subtype.ext (Units.ext h1)⟩
  rw [Fin.lt_def] at hab ⊢
  rw [he, three_val, three_val]
  omega
end GlobalTheory.WeylCell.WeylUnipotentShell.Volume
