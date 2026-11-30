-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.column_mirabolic_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:02:26.074987+00:00
-- url     : https://prove2.me/submissions/01e4003b-38e9-4b17-8f3b-bd843095102c

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_21.hex_cc.Thm_GlobalTheory_CompanionTheory_JSBound_col_add
import Theorems.hex_9e.hex_86.Thm_GlobalTheory_CompanionTheory_JSBound_col_zero
import Theorems.hex_4b.hex_33.Thm_GlobalTheory_CompanionTheory_JSBound_inP_col
import Theorems.hex_63.hex_3a.Thm_GlobalTheory_CompanionTheory_JSBound_inP_succ
import Theorems.hex_c5.hex_c1.Thm_GlobalTheory_CompanionTheory_JSBound_det_col
import Theorems.hex_f9.hex_ea.Thm_GlobalTheory_CompanionTheory_JSBound_psiN_col
import Theorems.hex_45.hex_99.Thm_GlobalTheory_CompanionTheory_JSBound_conj_col
import Theorems.hex_66.hex_0d.Thm_GlobalTheory_CompanionTheory_JSBound_extM_neg
import Theorems.hex_71.hex_5c.Thm_GlobalTheory_CompanionTheory_JSBound_extM_submatrix
import Theorems.hex_56.hex_37.Thm_GlobalTheory_CompanionTheory_JSBound_extM_row
import Theorems.hex_ee.hex_c7.Thm_GlobalTheory_CompanionTheory_JSBound_det_extM
import Theorems.hex_3d.hex_0b.Thm_GlobalTheory_CompanionTheory_JSBound_exists_block
import Theorems.hex_31.hex_f5.Thm_GlobalTheory_CompanionTheory_JSBound_last_mulVec
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_CompanionTheory_JSBound_exists_ext
import Theorems.hex_c5.hex_fd.Thm_GlobalTheory_CompanionTheory_JSBound_inU_col
import Theorems.hex_96.hex_86.Thm_GlobalTheory_CompanionTheory_JSBound_div_extM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution : ColumnsMirabolic := by
  unfold ColumnsMirabolic ForF
  intro F _ _ _ _ _ _ μ _ ψ _ n k hk
  refine ⟨fun x y => col_add k x y, col_zero k,
    fun x => ⟨inP_col k x, inU_col k x, det_col k x, psiN_col hk ψ x⟩,
    fun g hg => inP_succ hg, fun g hg => ?_, fun t => ?_⟩
  · have hg1 : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) →
        (g : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j := hg.1
    obtain ⟨t, ht, hdt⟩ := exists_block hk g hg
    exact ⟨t, hdt, fun x => conj_col hk g hg1 _ ht x, fun hgk x => last_mulVec hk g hgk _ ht x⟩
  · obtain ⟨g, hg⟩ := exists_ext hk t
    have hsub : (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) =
        (g : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) := by
      rw [hg, extM_submatrix]
    have hrow : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) →
        (g : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
      intro i j hi
      rw [hg]
      exact extM_row _ i j hi
    have hP : inP (k + 1) g := by
      unfold inP
      refine ⟨hrow, fun i j hj => ?_⟩
      rw [hg]
      exact extM_neg _ (fun h => by obtain ⟨h1, h2⟩ := h; omega)
    refine ⟨g, hP, by rw [hg, det_extM hk.le], fun x => conj_col hk g hrow _ hsub x, ?_⟩
    intro c hc
    rw [hg]
    exact div_extM c _ hk.le hc
end GlobalTheory.CompanionTheory.JSBound
