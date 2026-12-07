-- Prove2me | solution 1 for UpperTheory.V.Ws.Po.gsp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:48:10.909471+00:00
-- url     : https://prove2.me/submissions/1905170e-e035-48d2-b247-570224c40256

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompSelf
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_f9.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartL
import Definitions.hex_e3.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartP
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CompKer
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PhiCond
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_c6.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ClosedOfSet
import Theorems.hex_05.hex_6e.Thm_P2M_UpperTheory_V_Ws_Po_smul_map__1cec054bc5ee
import Theorems.hex_65.hex_40.Thm_UpperTheory_V_Ws_Po_map_zero_iff
import Theorems.hex_54.hex_33.Thm_UpperTheory_V_GradeZeroInterpolatingElement_grp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Po
variable {R R' : Type} [CommRing R] [CommRing R']
namespace UpperTheory.V.Ws.Po
theorem _root_.solution (f : R →+* R') (ν : R) (g : GradeZeroInterpolatingElement.M4 R) :
    IsGSp (f ν) (f.mapMatrix g) ↔ ∀ i j, f ((adj g * g - ν • (1 : GradeZeroInterpolatingElement.M4 R)) i j) = 0 := by
  rw [← map_zero_iff, map_sub, sub_eq_zero, smul_map', map_one, map_mul, IsGSp, RingHom.mapMatrix_apply,
    (grp R).2.2.2.2.2.1]
  rfl
end UpperTheory.V.Ws.Po
