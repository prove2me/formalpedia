-- Prove2me | solution 1 for P2M_GlobalTheory_ZH_heisSys___ne_one_04d4f5c27b5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:41:19.632256+00:00
-- url     : https://prove2.me/submissions/eae0e529-88e3-4f74-adf8-0a8c23c4b845

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_ZH_heisMat_zero_zero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
variable {o : Type} (Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {r N : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) {ζ : o} (hζ : IsPrimitiveRoot ζ ((r * N) ^ 2))
  (hu : IsUnit ((r * N : ℕ) : o))
variable (hodd : Odd N) (ϖ : o) (hϖ : ϖ ≠ 0)
namespace GlobalTheory.ZH
theorem _root_.solution [Nontrivial o] :
    (heisSys Ω hN hr hζ hu hodd ϖ hϖ).ρ (Pi.single (.inl (0 : Fin 1)) 1) ≠ 1 := fun h => by
  haveI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨hN⟩
  let i : (heisSys Ω hN hr hζ hu hodd ϖ hϖ).J := (0 : ZMod N)
  have h0 := (congrFun (congrFun h i) i).symm.trans (heisMat_zero_zero _ _ _
    fun e => one_ne_zero ((map_one (ZMod.castHom (dvd_mul_left N r) (ZMod N))).symm.trans e))
  exact one_ne_zero ((Matrix.one_apply_eq i).symm.trans h0)
end GlobalTheory.ZH
