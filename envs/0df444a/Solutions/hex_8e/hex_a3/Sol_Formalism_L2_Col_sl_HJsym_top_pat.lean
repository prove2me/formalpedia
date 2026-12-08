-- Prove2me | solution 1 for Formalism.L2.Col.sl_HJsym_top_pat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:28.131157+00:00
-- url     : https://prove2.me/submissions/1c4134d6-f666-4034-8718-8a7a2a20514c

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_c2.hex_5f.Thm_Formalism_L2_Col_sl_mem_HJsym_iff
import Theorems.hex_38.hex_cf.Thm_Formalism_L2_Col_sl_allow_iff
import Theorems.hex_b2.hex_47.Thm_Formalism_L2_Col_sl_ocbM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {N k j t rS r : ℕ} (h : r ≤ N) (hr : r = k + j) (hNd : N = k + j + j * t) (hc : j = 2 * rS + 1)
    (ht : 0 < t) (M : GL (Fin N) κ) : M ∈ HJsym κ N k r t j rS h ↔ ocbXPat k rS j t M := by
  rw [sl_mem_HJsym_iff h (by omega) ht (by omega)]
  have hsimp : ∀ x, (if x < k then x else x + 0) = x := fun x => by split_ifs <;> rfl
  constructor
  · rintro ⟨hd, ho⟩
    refine ⟨fun p hp => ?_, fun p p' hp hp' hne hnz => ?_⟩
    · rw [sl_ocbM M ⟨p, by omega⟩ ⟨p, by omega⟩]
      exact hd ⟨p, by omega⟩ (show p < r by omega)
    · have := ho ⟨p, hp⟩ ⟨p', hp'⟩ (fun e => hne (congrArg Fin.val e)) (by rw [← sl_ocbM]; exact hnz)
      have h2 := (sl_allow_iff (k := k) (rS := rS) (j := j) (t := t) (c := 0) (by omega) hne).mp
      rw [hsimp, hsimp, Nat.add_zero, ← hr] at h2
      exact h2 this
  · rintro ⟨hd, ho⟩
    refine ⟨fun P hP => ?_, fun P P' hne hnz => ?_⟩
    · have := hd P.val (by omega)
      rw [sl_ocbM] at this
      exact this
    · have hne' : P.val ≠ P'.val := fun e => hne (Fin.ext e)
      have := ho P.val P'.val P.2 P'.2 hne' (by rw [sl_ocbM]; exact hnz)
      have h2 := (sl_allow_iff (k := k) (rS := rS) (j := j) (t := t) (c := 0) (by omega) hne').mpr this
      rw [hsimp, hsimp, Nat.add_zero, ← hr] at h2
      exact h2
end Formalism.L2.Col
