-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rodier.CellOrder.cell_eq_doubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:27:41.151701+00:00
-- url     : https://prove2.me/submissions/4f508aee-b0cc-486a-8177-551503fbb652

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_ae.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatCellHeightStratification
import Theorems.hex_41.hex_bc.Thm_GlobalTheory_CompanionTheory_Rodier_CellOrder_exists_diag_mul_unip
import Theorems.hex_60.hex_5e.Thm_GlobalTheory_CompanionTheory_Rodier_CellOrder_parab_eq_blockUpper
import Theorems.hex_a5.hex_0a.Thm_GlobalTheory_CompanionTheory_Rodier_CellOrder_unipB_le_blockUpper
import Theorems.hex_6c.hex_53.Thm_GroundTheory_Automorphic_Parabolic_conj_permGL_mem_blockUpper_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Parabolic DoubleCoset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.CellOrder
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.Rodier.CellOrder
theorem _root_.solution (w : Equiv.Perm (Fin N)) :
    cell k d hd w = doubleCoset (pm k w) (blockUpper k N (blkNat d hd) : Set (GL (Fin N) k))
      (blockUpper k N (idxNat (N := N))) := by
  ext g
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨p, hp, n, hn, rfl⟩
    rw [parab_eq_blockUpper] at hp
    exact ⟨p, hp, n, unipB_le_blockUpper k hn, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨t, ht, n, hn, rfl⟩ := exists_diag_mul_unip q hq
    refine ⟨p * (pm k w * t * (pm k w)⁻¹), ?_, n, hn, by group⟩
    rw [parab_eq_blockUpper]
    refine Subgroup.mul_mem _ hp ?_
    unfold pm
    rw [GroundTheory.Automorphic.Parabolic.conj_permGL_mem_blockUpper_iff]
    intro i j hij
    exact ht i j (fun h => by subst h; exact lt_irrefl _ hij)
end GlobalTheory.CompanionTheory.Rodier.CellOrder
