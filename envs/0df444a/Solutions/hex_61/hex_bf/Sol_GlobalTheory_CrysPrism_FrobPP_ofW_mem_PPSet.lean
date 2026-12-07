-- Prove2me | solution 1 for GlobalTheory.CrysPrism.FrobPP.ofW_mem_PPSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:54:36.271399+00:00
-- url     : https://prove2.me/submissions/1301dc5a-14f2-4bda-94ac-e29431766176

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMemCrystallinePrismDividedPowerFamiliesStatement
import Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffFamilyFrobeniusCongrPowStatement
import Definitions.hex_37.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformizerFamilyFrobeniusCongrPowStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPowStatement
import Definitions.hex_69.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedVariablePowerFrobeniusCongrPowStatement
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerFamilySingleEqMulStatement
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBoxStatement
import Definitions.hex_c6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBoxStatement
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeriesStatement
import Definitions.hex_75.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCongrOfFiniteOfLocalDividedPowerStatement
import Definitions.hex_f0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPreservesLadicDecayDividedPowerStatement
import Definitions.hex_69.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_d2.Thm_GlobalTheory_CrysPrism_coeff_ofW
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_CrysPrism_dpDen_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism
open GlobalTheory.CrysPrism.FrobPP
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O)
variable {φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧}
namespace GlobalTheory.CrysPrism.FrobPP
theorem _root_.solution {w : ℕ × ℕ → Wq l a} (hw : LTo0 l w) : ofW t K e w ∈ PPSet t K e := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[l] K).injective
  refine ⟨w, hw, fun τ i n => ?_⟩
  rw [coeff_ofW]
  have : ((i.factorial * (n / e).factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (dpDen_pos e i n).ne'
  exact mul_div_cancel₀ _ this
end GlobalTheory.CrysPrism.FrobPP
