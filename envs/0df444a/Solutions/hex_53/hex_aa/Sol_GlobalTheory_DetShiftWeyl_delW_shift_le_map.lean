-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.delW_shift_le_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:37:42.239707+00:00
-- url     : https://prove2.me/submissions/63c28bed-0c50-48bb-a215-a80e5b44a24d

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_fc.hex_54.Thm_GlobalTheory_DetShiftWeyl_mem_weyl_shift_iff
import Theorems.hex_cd.hex_a1.Thm_GlobalTheory_DetShiftWeyl_eval_fullMinor
import Theorems.hex_c1.hex_30.Thm_GlobalTheory_DetShiftWeyl_detMul_apply
import Theorems.hex_81.hex_58.Thm_GlobalTheory_DetShiftWeyl_delW_le_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
namespace GlobalTheory.DetShiftWeyl
theorem _root_.solution (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ) (k : T → ℕ) :
    DelW p T N (fun τ r => ν τ r + k τ) ≤
      (DelW p T N ν ⊓ (polFunAdd ℂ_[p] T N).range).map (detMul ℂ_[p] N k) := by
  conv_lhs => unfold DelW
  rw [AddSubgroup.closure_le]
  rintro F ⟨r, f, hr, hf, rfl⟩
  choose g hg hfg using fun τ => (mem_weyl_shift_iff N (ν τ) (k τ) (f τ)).1 (hf τ)
  have hgen : (fun y : T → Matrix (Fin N) (Fin N) ℂ_[p] => r * ∏ τ, MvPolynomial.eval
      (fun kk : Fin N × Fin N => y τ kk.1 kk.2) (MvPolynomial.map (Int.castRingHom ℂ_[p]) (g τ))) ∈ DelW p T N ν :=
    AddSubgroup.subset_closure ⟨r, g, hr, hg, rfl⟩
  refine AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.mem_inf.mpr ⟨hgen, delW_le_range p T N ν hgen⟩, ?_⟩
  funext y
  simp only [detMul_apply, hfg, map_mul, map_pow, eval_fullMinor,
    Finset.prod_mul_distrib]
  ring
end GlobalTheory.DetShiftWeyl
