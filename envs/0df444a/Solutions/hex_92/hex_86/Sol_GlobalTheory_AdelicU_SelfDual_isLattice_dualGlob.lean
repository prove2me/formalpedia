-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.isLattice_dualGlob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:51:50.591214+00:00
-- url     : https://prove2.me/submissions/e204e0f4-a984-432d-bb35-fd52c008f1ee

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_35.hex_ed.Thm_GlobalTheory_AdelicU_SelfDual_eq_sum_col
import Theorems.hex_1c.hex_77.Thm_GlobalTheory_AdelicU_SelfDual_dual_mul_eq_one
import Theorems.hex_15.hex_07.Thm_GlobalTheory_AdelicU_SelfDual_dual_col_mem
import Theorems.hex_33.hex_86.Thm_GlobalTheory_AdelicU_SelfDual_dual_integral
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField F]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (hJ : J.det ≠ 0) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice E (dualGlob σ J L) := by
  classical
  obtain ⟨k, S, Φ, h1, hS, hΦ⟩ := exists_frame L hL
  have h2 := dual_mul_eq_one (σ := σ) hJ h1
  have h3 := dual_col_mem (σ := σ) hJ hΦ
  refine ⟨⟨Finset.univ.image fun j i => (J⁻¹ * (Φ.map (σ : E →+* E))ᵀ) i j, le_antisymm ?_ fun y hy => ?_⟩,
    eq_top_iff.2 fun y _ => ?_⟩
  · rw [Submodule.span_le]
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h3 j
  · rw [eq_sum_col h2 y]
    refine sum_mem fun j _ => ?_
    obtain ⟨r, hr⟩ := dual_integral hS y hy j
    rw [← hr, algebraMap_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩))
  · rw [eq_sum_col h2 y]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (h3 j))
end GlobalTheory.AdelicU.SelfDual
