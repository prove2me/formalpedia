-- Prove2me | solution 1 for Formalism.L2.Col.first_sum_source_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:35:58.252478+00:00
-- url     : https://prove2.me/submissions/0c8b1d4f-8067-4cd3-b55f-c183a0858931

import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Theorems.hex_7f.hex_ce.Thm_Formalism_L2_Col_free_point_comp_equiv
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_Col_clX_chArg_comp
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] {n' c' n c : ℕ} (psi : E → K) (vals : Finset E) (wt : K) (Φ : Loc.SF E K (n' + c') (n + c))
    (y : HomE E n' n) (κ : Sp E n' ≃ₗ[E] Sp E n') :
    Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Φ (y ∘ₗ κ.toLinearMap) =
      Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt (fun x => Φ (x ∘ₗ (clL_ext c' κ).toLinearMap)) y := by
  unfold Loc.E1
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [free_point_comp_equiv, clX_chArg_comp]
end Formalism.L2.Col
