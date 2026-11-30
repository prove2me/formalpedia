-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.inU_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:35.526154+00:00
-- url     : https://prove2.me/submissions/000aad44-d006-42b1-9631-80817c3388de

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fa.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CMEqZeroOfNe
import Theorems.hex_14.hex_08.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_col_val
import Theorems.hex_70.hex_98.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_col_inv_val
import Theorems.hex_10.hex_1d.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_col_mem
import Theorems.hex_a6.hex_10.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_mul_cM
import Theorems.hex_16.hex_57.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_conj_expand
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_1d.hex_89.Thm_GroundTheory_Automorphic_Whittaker_psiN_inv
import Theorems.hex_81.hex_13.Thm_GroundTheory_Automorphic_Whittaker_psiN_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
theorem _root_.solution (ψ : AddChar F ℂ) {k : ℕ} (g : GL (Fin n) F) (hg : inU (k + 1) g)
    (x : Fin (k + 1) → F) :
    ∃ g' : GL (Fin n) F, inU (k + 1) g' ∧ col n k x * g = g' * col n k x ∧
      Whittaker.psiN ψ g' = Whittaker.psiN ψ g := by
  obtain ⟨hu, hc⟩ := hg
  have hcol : col n k x ∈ unipotent F n := col_mem k x
  have hcg := (unipotent F n).mul_mem hcol hu
  have hinv := (unipotent F n).inv_mem hcol
  have hv : ((col n k x * g * (col n k x)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (g : Matrix (Fin n) (Fin n) F) + cM n k x * (g : Matrix (Fin n) (Fin n) F) - cM n k x := by
    rw [Units.val_mul, Units.val_mul, col_val, col_inv_val]
    exact conj_expand (mul_cM (fun i j hj => hc i j (by omega)) x) (cM_mul k x x)
  refine ⟨col n k x * g * (col n k x)⁻¹, ⟨(unipotent F n).mul_mem hcg hinv, fun i j hj => ?_⟩,
    (inv_mul_cancel_right _ _).symm, ?_⟩
  · have hC : (cM n k x * (g : Matrix (Fin n) (Fin n) F)) i j = cM n k x i j := by
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ => by rw [hc l j hj], ← Matrix.mul_apply,
        mul_one]
    rw [hv, Matrix.sub_apply, Matrix.add_apply, hC, hc i j hj, add_sub_cancel_right]
  · have h0 := Whittaker.psiN_ne_zero ψ (col n k x)
    rw [Whittaker.psiN_mul ψ hcg hinv, Whittaker.psiN_mul ψ hcol hu, Whittaker.psiN_inv ψ hcol]
    field_simp
end GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
