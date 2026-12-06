-- Prove2me | solution 1 for GlobalTheory.EisRestrictDual.incl_restrictionMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:08:12.574793+00:00
-- url     : https://prove2.me/submissions/d5ad9045-e528-4969-9ea1-e26f1d6d8d69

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
import Theorems.hex_9c.hex_49.Thm_GlobalTheory_EisRestrictDual_projOrthogonal_mem
import Theorems.hex_fa.hex_27.Thm_P2M_GlobalTheory_EisRestrict_exists___eq_77d051fe6fc3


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
variable {σ J X Y}
variable (hxx : hE σ J (firstColumn X) (firstColumn X) = 0) (hyy : hE σ J (firstColumn Y) (firstColumn Y) = 0)
  (hxy : hE σ J (firstColumn X) (firstColumn Y) = 1) (hyx : hE σ J (firstColumn Y) (firstColumn X) = 1)
include hxx hyy hxy hyx
namespace GlobalTheory.EisRestrictDual
theorem _root_.solution (z : Fin n → E) : ι σ J X Y (T σ J X Y *ᵥ z) = projOrthogonal σ J X Y z := by
  obtain ⟨u, hu⟩ := exists_ι_eq σ J X Y (projOrthogonal_mem hxx hyy hxy hyx z)
  rw [T_mulVec, ← hu, lInv_ι]
end GlobalTheory.EisRestrictDual
