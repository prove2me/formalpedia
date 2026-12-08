-- Prove2me | solution 2 for GlobalTheory.ClsVal.exists_cvIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:25:43.299765+00:00
-- url     : https://prove2.me/submissions/f88409a0-3c4c-4142-9d74-e125b12c05f7

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSymplecticCoordinatesOfIsPeriod
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_fe.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkings
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Theorems.hex_36.hex_96.Thm_GlobalTheory_ClsVal_evR_eq_of_marked
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ClsVal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ], GoodEmb d.c₂ (algebraMap d.c₂.F ℂ) → d.l₂.A = 1 → d.cδ ∈ sec d.Xo₂ d.c₂ 0 0 → UnitC d → ∀ (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (L : Lt E r), 1 ≤ r → IsSympl X bas → SelfD X L → ∃ cv : (Dw.La →ₗ[𝓞 E] (Fin r → E)) → ℂ, (∀ mk, ‖cv mk‖ = 1) ∧ CvIs d X bas idx e L cv := by
  intro E _ _ _ H Dw l Xo c n d inst hσ hA hf hu r g X bas idx e L hr hs _
  obtain ⟨σ, rfl⟩ : ∃ σ : d.c₂.F →+* ℂ, inst = σ.toAlgebra :=
    ⟨algebraMap d.c₂.F ℂ, Algebra.algebra_ext _ _ fun _ => rfl⟩
  letI : Algebra d.c₂.F ℂ := σ.toAlgebra
  have key : ∀ mk : Dw.La →ₗ[𝓞 E] (Fin r → E), ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x ∈ X.dom, ∀ (y : FrPt d.Xo₂ d.c₂ ℂ)
      (A : AnFib X bas idx e x L y), IsMark d.l₂ L mk → A.Marked mk → evR d.Xo₂ d.c₂ d.cδ y = v := fun mk => by
    by_cases h : ∃ x ∈ X.dom, ∃ (y : FrPt d.Xo₂ d.c₂ ℂ) (A : AnFib X bas idx e x L y), A.Marked mk
    · obtain ⟨x', hx', y', A', hk'⟩ := h
      exact ⟨_, hu _ y', fun x hx y A hm hk =>
        evR_eq_of_marked σ hσ hA hf (hu _) hr hs hm.mem x hx x' hx' y y' A A' hk hk'⟩
    · exact ⟨1, norm_one, fun x hx y A _ hk => absurd ⟨x, hx, y, A, hk⟩ h⟩
  choose cv h1 h2 using key
  exact ⟨cv, h1, fun x hx y A mk => h2 mk x hx y A⟩
end GlobalTheory.ClsVal
