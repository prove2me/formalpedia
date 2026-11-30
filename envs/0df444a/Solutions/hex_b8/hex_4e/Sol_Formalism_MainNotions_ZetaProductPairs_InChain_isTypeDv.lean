-- Prove2me | solution 1 for Formalism.MainNotions.ZetaProductPairs.InChain.isTypeDv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:13:20.1365+00:00
-- url     : https://prove2.me/submissions/8ebe8ea5-2204-42a1-968e-0ab5aaae4f7a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaProductPairs
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : ThetaX D}
namespace Formalism.MainNotions.ZetaProductPairs
namespace InChain
theorem _root_.solution {T : ThetaX D}
    (h1 : ∀ μ j, j < D.R.m → ∀ (Φ : T.Sch (D.sp.Y (j + 1)) (D.sp.Y j)) (F : T.cusp (D.sp.Y (j + 1))),
      IsTypeDv T (j + 1) (F : T.AF (D.sp.Y (j + 1))) →
      T.th _ _ (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F ∈ T.cusp (D.sp.Y j) →
      IsTypeDv T j (T.th _ _ (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F))
    {μ : D.what₂.Tup} {j : ℕ} {G : T.AF (D.sp.Y j)} (hG : InChain T μ j G) :
    G ∈ T.cusp (D.sp.Y j) → IsTypeDv T j G := by
  induction hG with
  | top x hx => exact fun _ => hx
  | step j hj Φ F _ ih => exact fun hc => h1 μ j hj Φ F (ih F.2) hc
end InChain
end Formalism.MainNotions.ZetaProductPairs
