-- Prove2me | solution 1 for GlobalTheory.EisRestrictDual.T_mul_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:08:56.585862+00:00
-- url     : https://prove2.me/submissions/b39981ad-1c62-4ff5-b36c-9f742021a843

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
import Theorems.hex_6d.hex_35.Thm_P2M_GlobalTheory_EisRestrictDual_lInv___75a3ce8aae31
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_EisRestrictDual_T_mulVec
import Theorems.hex_e9.hex_b0.Thm_GlobalTheory_EisRestrictDual_projOrthogonal_incl
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_ef.hex_0e.Thm_P2M_GlobalTheory_EisRestrict___apply_a494bc119274


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
open GlobalTheory.EisMidHt (firstColumn)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
namespace GlobalTheory.EisRestrictDual
theorem _root_.solution : T σ J X Y * P σ J X Y = 1 := by
  have h : ∀ u, (T σ J X Y * P σ J X Y) *ᵥ u = u := fun u => by
    rw [← Matrix.mulVec_mulVec, ← ι_apply, T_mulVec, projOrthogonal_incl, lInv_ι]
  exact Matrix.toLin'.injective (LinearMap.ext fun u => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_one, LinearMap.id_apply, h])
end GlobalTheory.EisRestrictDual
