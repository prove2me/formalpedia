-- Prove2me | solution 1 for GlobalTheory.ExportType.type_of_exportTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:59.089029+00:00
-- url     : https://prove2.me/submissions/17b91d16-279b-4322-957e-d4ee2a813479

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevel
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Theorems.hex_89.hex_bc.Thm_GlobalTheory_ExportType_mem_levelTypeForms_of_universalCoeff_reading
import Theorems.hex_3b.hex_e5.Thm_GlobalTheory_ExportType_typeKept_of_tie
import Theorems.hex_09.hex_7a.Thm_GlobalTheory_ExportType_univTyped_of_tie
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_04.hex_99.Thm_GlobalTheory_SeriesTie_actRead_realRd
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF Vc Wc)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
variable {D : D7} {S T : HSp D}
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (Fm0 ExpDat)
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T₀ : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T₀ D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {Sr : NX.RatDat D.ntw} {YS : NX.NExpRealS Rl cG Sr}
  {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
namespace GlobalTheory.ExportType
theorem _root_.solution (Z : ExportTie YS v₀) (hU : Rl.toRealDat.LUnif) (hW : Rl.toRealDat.models_HW) :
    (∀ E : ExpDat D.nexp, GlobalTheory.TwAll.TypeKept E) ∧ UnivTyped D.nexp ∧
    (∀ i (j : Fin D.R.m) b Q M h P a x, Disjoint Q (D.ntw.S0 i) → Z.rd i j b x = Z.ρ.xi i j b D.nexp Q M h P a →
      x ∈ Fm0 D.nexp i ((j : ℕ) + 1) b) ∧
    ∀ i, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b (d : D.nexp.Dat i j b), D.nexp.th i j b d ∈ Fm0 D.nexp i j b := by
  have hA : ∀ i j b, ActRead (Z.rd i j b) := fun i j b =>
    actRead_realRd D Γ Pl0 I0 T₀ A3 Ks Rl cG Sr YS v₀ Z.ρ Z.good i j b _ Z.pin hU hW
  exact ⟨typeKept_of_tie Z.tie hA, univTyped_of_tie Z.tie hA,
    fun i j b _ _ _ _ _ _ hQ hx => mem_levelTypeForms_of_universalCoeff_reading (Z.tie i j b) (hA i j b) hQ hx,
    fun i _ hj b d => th_typed_of_tie Z.tie hA i hj b d⟩
end GlobalTheory.ExportType
