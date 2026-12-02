-- Prove2me | solution 1 for Formalism.L2.AlgTh.local_norm_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:17.602562+00:00
-- url     : https://prove2.me/submissions/8f68a05b-737f-4cb9-bffd-0173e202425c

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open RepresentativeBijection
namespace Formalism.L2.AlgTh
theorem _root_.solution : LocNormScale := by
  intro a₀ b₀ dK ha hdK lam hlam n _ _ h Λ θ p _ ι c hc hL
  obtain ⟨g₁, ε, h1, h2, h3, h4, h5⟩ := hL
  refine ⟨g₁, c ^ 4 * ε, h1, h2, h3, ?_, ?_⟩
  · rw [map_mul, map_pow, norm_mul, norm_pow]
    calc ‖ι c‖ ^ 4 * ‖ι ε‖ ≤ 1 ^ 4 * 1 := by gcongr
      _ = 1 := by norm_num
  · funext z
    have hz := congrFun h5 z
    simp only [Formalism.L2.Th1.H.tens4, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hz ⊢
    rw [hz]
    ring
end Formalism.L2.AlgTh
