-- Prove2me | solution 1 for GlobalTheory.KeyConst.value_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:47:27.746246+00:00
-- url     : https://prove2.me/submissions/19f7b702-9be4-4262-98cb-1da3f161d8c4

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ProdCompEqOfFiniteFamily
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Theorems.hex_be.hex_16.Thm_GlobalTheory_KeyConst_value_eq
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyConst
namespace GlobalTheory.KeyConst
theorem _root_.solution {c N : ℕ} {ka : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ} (x : KeyIn ℂ)
    (hk : KaRuleK x.P.g c N ka) (U : Matrix (Fin x.P.g) (Fin x.P.g) ℂ → ℂ) (hU : IsValueFn (ka ℂ) 0 0 U)
    (τ Mx : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (c₀ : ℂ) (hc : c₀ ≠ 0) (hM : Mx.det ≠ 0)
    (hx : NormalAt x τ Mx 0 0 c₀) : (ka ℂ x : ℂ) = U τ * (Mx.det ^ 4 / c₀ ^ 8) ^ c := by
  have e : (fun i : Fin x.P.g => (((0 : Fin x.P.g → ℤ) i : ℤ) : ℂ) / 2) = 0 := by
    funext i; simp
  have hx' : NormalAt x τ Mx (fun i => (((0 : Fin x.P.g → ℤ) i : ℤ) : ℂ) / 2)
      (fun i => (((0 : Fin x.P.g → ℤ) i : ℤ) : ℂ) / 2) c₀ := by
    rw [e]; exact hx
  exact value_eq hk (fun i => (((0 : Fin x.P.g → ℤ) i : ℤ) : ℂ) / 2)
    (fun i => (((0 : Fin x.P.g → ℤ) i : ℤ) : ℂ) / 2) U hU x rfl τ Mx c₀ hc hM hx'
end GlobalTheory.KeyConst
