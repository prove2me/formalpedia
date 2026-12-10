-- Prove2me | solution 1 for GlobalTheory.Transport.Pen.le_of_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:18.07086+00:00
-- url     : https://prove2.me/submissions/74dfdd6f-648b-4fab-952e-aad99015eeb1

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_b5.hex_1e.Thm_GlobalTheory_Mem_ColAd_int_of_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open Matrix
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {a b c : ℕ}
variable {v}
namespace GlobalTheory.Transport.Pen
theorem _root_.solution {A : Matrix (Fin a) (Fin a) k} {B : Matrix (Fin a) (Fin b) k} (h : Lt v (A - 1)) (h' : Le v (A * B)) :
    Le v B := by
  intro i j
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin a × Fin a)) (fun l => v ((A - 1) l.1 l.2))
    ⟨(i, i), Finset.mem_univ _⟩
  exact GlobalTheory.Mem.ColAd.int_of_mulVec (v := v) (A := A) (fun r s => hm (r, s) (Finset.mem_univ _)) (h _ _) (x := fun l => B l j)
    (fun r => h' r j) i
end GlobalTheory.Transport.Pen
