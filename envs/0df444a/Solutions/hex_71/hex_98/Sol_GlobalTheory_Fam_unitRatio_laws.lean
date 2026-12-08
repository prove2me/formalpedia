-- Prove2me | solution 1 for GlobalTheory.Fam.unitRatio_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:20.960955+00:00
-- url     : https://prove2.me/submissions/7f9f53bb-8f1f-49bb-bb80-f6c246c59278

import Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioParts
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VacOfShape
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsRootOfSUnitRatioUpToRootOfUnityClosureLaws
import Theorems.hex_88.hex_30.Thm_GlobalTheory_Fam_unitRatio_ne_zero
import Theorems.hex_c4.hex_8f.Thm_GlobalTheory_Fam_unitRatio_refl
import Theorems.hex_35.hex_be.Thm_GlobalTheory_Fam_unitRatio_mul
import Theorems.hex_95.hex_5b.Thm_GlobalTheory_Fam_unitRatio_div
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_Fam_unitRatio_of_pow_eq
import Theorems.hex_69.hex_62.Thm_GlobalTheory_Fam_unitRatio_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.Fam ValuativeRel IsLocalRing
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam
namespace GlobalTheory.Fam
theorem _root_.solution : ∀ S : ℕ → Prop, (∀ y : ℂ, y ≠ 0 → UnitRatio S y y) ∧ (∀ x y x' y' : ℂ, UnitRatio S x y → UnitRatio S x' y' → UnitRatio S (x * x') (y * y') ∧ UnitRatio S (x / x') (y / y') ∧ x ≠ 0) ∧ (∀ (x y : ℂ) (n : ℕ), y ≠ 0 → 0 < n → x ^ n = y ^ n → UnitRatio S x y) ∧ ∀ (I : Type) (s : Finset I) (x y : I → ℂ), (∀ i ∈ s, UnitRatio S (x i) (y i)) → UnitRatio S (∏ i ∈ s, x i) (∏ i ∈ s, y i) :=
  fun S => ⟨fun y hy => unitRatio_refl S hy,
    fun x y x' y' h h' => ⟨unitRatio_mul h h', unitRatio_div h h', unitRatio_ne_zero h⟩,
    fun x y n hy hn h => unitRatio_of_pow_eq S hy hn h,
    fun I s x y h => unitRatio_prod S s x y h⟩
end GlobalTheory.Fam
