-- Prove2me | solution 1 for GlobalTheory.T.thetaConstantBundle_pow_eight_iso_detHodge_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T16:44:45.448624+00:00
-- url     : https://prove2.me/submissions/8cd60815-a1b7-45a4-bf89-82e879b1860a

import Mathlib
import Definitions.hex_62.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFour
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_98.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFourStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_c6.hex_f0.Thm_GlobalTheory_KeyZh_key_zh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ZH.ArithBase o Ω] (S : ZH.ThetaSys o Ω) (ρ : S.Real) (M : ZH.RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Zh : ZH.ZHOut ρ M U₀ EE), 1 ≤ S.g → S.Over₀ M U₀ → IsOpen (abLocus Zh.G) → ∀ (δ : LB M.Z) (t : S.Gam → δ.Sec), δ.IsLB → (⨆ a, nonzeroLocus (t a)) = ⊤ → ZM.SecCoord δ t M.pt S.th → LBIso (lbPow δ 8) (lbPow (GlobalTheory.SiegelTor.hodge Zh.G S.g) 4) := by
  first | exact @GlobalTheory.KeyZh.key_zh | exact GlobalTheory.KeyZh.key_zh | (intros; apply GlobalTheory.KeyZh.key_zh <;> assumption)
end _root_.GlobalTheory.T
