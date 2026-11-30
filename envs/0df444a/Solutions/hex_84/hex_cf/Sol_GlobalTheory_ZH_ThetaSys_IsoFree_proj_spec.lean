-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.IsoFree.proj_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:34:42.801127+00:00
-- url     : https://prove2.me/submissions/db636c02-2211-4dd4-a1ae-3af339cd9ead

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_72.hex_2f.Thm_P2M_GlobalTheory_ZH_ThetaSys_commute___proj_ddbf285b02f0
import Theorems.hex_ff.hex_bc.Thm_GlobalTheory_ZH_ThetaSys_proj_mul_proj
import Theorems.hex_f6.hex_fc.Thm_GlobalTheory_ZH_ThetaSys_finsum_proj_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}
namespace GlobalTheory.ZH.ThetaSys
namespace IsoFree
theorem _root_.solution [IsDomain o] {T : AddSubgroup S.Gam} (hT : S.IsoFree T) :
    (∀ c c', S.proj T c * S.proj T c' = if c = c' then S.proj T c else 0) ∧ ∑ᶠ c, S.proj T c = 1 ∧
      ∀ c, ∀ h ∈ S.perp T, S.ρ h * S.proj T c = S.proj T c * S.ρ h :=
  ⟨proj_mul_proj hT.1, S.finsum_proj_eq_one T, fun c _ hh => (commute_ρ_proj c hh).eq⟩
end IsoFree
end GlobalTheory.ZH.ThetaSys
