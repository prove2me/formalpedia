-- Prove2me | solution 1 for GlobalTheory.DeRhamSymbolBasis.shift_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:59:18.708053+00:00
-- url     : https://prove2.me/submissions/b949d560-432f-43ec-b55c-4a44d43b0173

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFamilyAdaptedToSeparatedFiltration
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamTensorCoordinatesOfBasis
import Definitions.hex_8b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamInvariantsCoordinatesFinrankEq
import Definitions.hex_12.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SerreTateLinearIndependentOfWeightwise
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsTwist
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_ce.Thm_GlobalTheory_DeRhamSymbol_act_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSymbolBasis
open GlobalTheory.DeRhamSymbol
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (J : ThetaL P AI)
omit J
namespace GlobalTheory.DeRhamSymbolBasis
theorem _root_.solution (a : ℤ) (g : GQ l) (x : P.R.BdR) :
    ((tU P ^ (-a) : P.R.BdRˣ) : P.R.BdR) * P.actQdR g x =
      algebraMap ℚ_[l] P.R.BdR ((P.χQ g ^ a : ℚ_[l]ˣ) : ℚ_[l]) *
        P.actQdR g (((tU P ^ (-a) : P.R.BdRˣ) : P.R.BdR) * x) := by
  rw [map_mul, DeRhamSymbol.act_zpow, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    map_one, one_mul]
end GlobalTheory.DeRhamSymbolBasis
