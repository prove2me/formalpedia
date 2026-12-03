-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:17.297152+00:00
-- url     : https://prove2.me/submissions/45b55c24-98e9-4b75-bdb0-9bffd9d6ee44

import Mathlib
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_a4.Def_GroundTheory_AutomorphicForms_ReductionBlock
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Theorems.hex_33.hex_06.Thm_GroundTheory_Automorphic_Reduction_exists_reduced_of
import Theorems.hex_dd.hex_d9.Thm_GroundTheory_Automorphic_Reduction_exists_adelicNorm_vecMul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (n : ℕ) (g : AdelicGLn.AdelicGL K n),
    ∃ γ : GL (Fin n) K, ∃ b ∈ adelicBorel, ∃ k ∈ maxCompact,
      AdelicGLn.diagonal K n γ * g = b * k ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 →
        t₀ * adeleAbs ((b : Matrix (Fin n) (Fin n) 𝔸[K]) j j) ≤
          adeleAbs ((b : Matrix (Fin n) (Fin n) 𝔸[K]) i i) := by
  obtain ⟨C, hC, hD⟩ := exists_adelicNorm_vecMul_le (K := K)
  have hC2 : 0 < C ^ 2 := pow_pos hC 2
  refine ⟨(C ^ 2)⁻¹, inv_pos.2 hC2, fun n g => ?_⟩
  obtain ⟨γ, b, hb, k, hk, heq, hr⟩ := exists_reduced_of hC hD n g
  refine ⟨γ, b, hb, k, hk, heq, fun i j hij => ?_⟩
  rw [inv_mul_le_iff₀ hC2]
  exact hr i j hij
end GroundTheory.Automorphic.Reduction
