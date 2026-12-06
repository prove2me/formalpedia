-- Prove2me | solution 1 for GlobalTheory.OrdLoc.TangentDual.cont_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:19.528076+00:00
-- url     : https://prove2.me/submissions/e47dec15-32f2-497c-98c8-ebd506750c62

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_b4.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OnOrdinaryComponentIffContinuousCrystallineLiftStatement
import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_8d.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsTypeAndIsLocallyCrystallineRz
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_41.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_QcontDual
import Theorems.hex_d6.hex_69.Thm_UpperTheory_V_Loc_ptCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.TangentDual
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ)
namespace GlobalTheory.OrdLoc.TangentDual
theorem _root_.solution (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B]
    [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] (f : U.R →ₐ[O] B) (a b : Fin 3) :
    QCont l fun g => (push f U.r.hom g).mat a b :=
  (ptCont (l := l) U.R B f).1 (GQ l) (fun g => (U.r.hom g).mat a b) (U.r.cont a b)
end GlobalTheory.OrdLoc.TangentDual
