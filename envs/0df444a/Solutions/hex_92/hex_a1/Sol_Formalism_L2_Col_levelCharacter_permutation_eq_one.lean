-- Prove2me | solution 1 for Formalism.L2.Col.levelCharacter_permutation_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:16:31.720155+00:00
-- url     : https://prove2.me/submissions/5732c92b-7f01-492b-b407-356f9babd375

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_f0.hex_44.Thm_Formalism_L2_Col_nz_blkDet
import Theorems.hex_b1.hex_e6.Thm_Formalism_L2_Col_nz_pM_bt
import Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
namespace Formalism.L2.Col
theorem _root_.solution {κ K : Type} [CommRing κ] [Field K] {n r : ℕ} (bl : List ℕ) (χ : ℕ → κˣ →* Kˣ)
    (s : Equiv.Perm (Fin n)) (hfix : ∀ b : Fin n, b.val < r → s b = b)
    (hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) (hχ : ∀ (c : ℕ) (ε : ℤˣ), χ c (sgnU κ ε) = 1) :
    (⟨HK n κ r bl, lamK χ n r bl⟩ : Lev κ K n).ev (permGL κ s) = 1 := by
  have hm : permGL κ s ∈ HK n κ r bl := by
    refine mem_HK.mpr ⟨nz_pM_bt κ s hco, fun i j hi _ => ?_⟩
    rw [permGL_val, pM_apply, Matrix.one_apply, hfix j ‹_›]
  rw [Lev.ev_of_mem _ hm]
  show detChar χ n r bl ⟨permGL κ s, HK_le_blockUT n κ r bl hm⟩ = 1
  rw [detChar_apply]
  refine Finset.prod_eq_one fun c _ => ?_
  obtain ⟨ε, hε⟩ := nz_blkDet (β := coarse r bl) s hco (c + 1)
  rw [hε κ, hχ]
end Formalism.L2.Col
