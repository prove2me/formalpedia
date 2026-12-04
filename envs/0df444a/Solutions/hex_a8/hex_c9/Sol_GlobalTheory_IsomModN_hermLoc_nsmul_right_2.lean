-- Prove2me | solution 2 for GlobalTheory.IsomModN.hermLoc_nsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:38:24.748875+00:00
-- url     : https://prove2.me/submissions/a61aa143-877f-4486-bbf7-2805eb0bda66

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
import Theorems.hex_24.hex_54.Thm_GlobalTheory_IsomModN_hermLoc_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.IsomModN
theorem _root_.solution (n : ℕ) (x y : Fin r → LocAlg v) :
    hermLoc v G x (n • y) = n • hermLoc v G x y := by
  rw [← Nat.cast_smul_eq_nsmul (v.adicCompletionIntegers (maximalRealSubfield E)), hermLoc_smul_right, Nat.cast_smul_eq_nsmul]
end GlobalTheory.IsomModN
