-- Prove2me | solution 1 for Formalism.L2.Col.twAn_sum_valsQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:38:14.75639+00:00
-- url     : https://prove2.me/submissions/b688fb16-f094-4ca7-81e2-22ebec999655

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_df.hex_b2.Thm_Formalism_L2_Col_twAnPhi_inj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Col
theorem _root_.solution {q A B : ℕ} (hq : (q : E) ≠ 0) (G : (ι → E) → K) :
    ∑ t ∈ Fintype.piFinset (fun _ : ι => LocE.valsQ E q A B), G t =
      ∑ k : ι → Fin (q ^ (A + B)), G (fun f => twAnPhi q A (k f)) := by
  classical
  symm
  apply Finset.sum_bij (fun k _ => fun f => twAnPhi (E := E) q A (k f))
  · intro k _
    rw [Fintype.mem_piFinset]
    intro f
    exact Finset.mem_image.2 ⟨k f, Finset.mem_range.2 (k f).2, rfl⟩
  · intro k _ k' _ h
    funext f
    exact Fin.ext (twAnPhi_inj hq (congrFun h f))
  · intro t ht
    rw [Fintype.mem_piFinset] at ht
    have hc : ∀ f, ∃ i : Fin (q ^ (A + B)), twAnPhi (E := E) q A i = t f := fun f => by
      obtain ⟨i, hi, he⟩ := Finset.mem_image.1 (ht f)
      exact ⟨⟨i, Finset.mem_range.1 hi⟩, he⟩
    exact ⟨fun f => (hc f).choose, Finset.mem_univ _, funext fun f => (hc f).choose_spec⟩
  · intro k _
    rfl
end Formalism.L2.Col
