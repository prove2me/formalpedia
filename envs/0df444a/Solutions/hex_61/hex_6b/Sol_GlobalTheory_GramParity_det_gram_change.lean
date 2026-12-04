-- Prove2me | solution 1 for GlobalTheory.GramParity.det_gram_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:30:06.380492+00:00
-- url     : https://prove2.me/submissions/a4e1bc77-8416-430f-95c3-2471465dbed9

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOrdLConjGramDetOfUnitGramAdicCompletion
import Theorems.hex_d0.hex_3a.Thm_GlobalTheory_GramParity_gram_eq
import Theorems.hex_d5.hex_95.Thm_GlobalTheory_GramParity_coords_eq
import Theorems.hex_95.hex_fd.Thm_Formalism_L2_Pj_FJ_gram_eq
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_Inertia_gram_eq
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_7b.Thm_GlobalTheory_Published_gram_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GramParity
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.GramParity
theorem _root_.solution {n : ℕ} (σ : L →+* L) (V : Submodule L (Fin n → L)) {ι : Type} [Fintype ι]
    [DecidableEq ι] (b c : Module.Basis ι L V) :
    (Matrix.of fun i j => ∑ k, σ ((b i : Fin n → L) k) * (b j : Fin n → L) k).det =
      σ (c.toMatrix b).det *
        (Matrix.of fun i j => ∑ k, σ ((c i : Fin n → L) k) * (c j : Fin n → L) k).det *
        (c.toMatrix b).det := by
  rw [gram_eq σ (fun i => (b i : Fin n → L)), gram_eq σ (fun i => (c i : Fin n → L))]
  rw [coords_eq V b c]
  rw [Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((of fun i k ↦ ((c i : V) : Fin n → L) k).map σ), ← Matrix.mul_assoc,
    Matrix.det_mul, Matrix.det_mul]
  congr 2
  rw [RingHom.map_det, ← Matrix.det_transpose]
  rfl
end GlobalTheory.GramParity
