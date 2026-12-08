-- Prove2me | solution 1 for GlobalTheory.Asc.FamilyModel.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:58:04.51429+00:00
-- url     : https://prove2.me/submissions/3524b5e7-4a13-4f1c-910e-2a748e6a6717

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_02.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjBesselCharacterIsUnfoldingThetaFunctionOfGra
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_GenInhabited
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_31.hex_d5.Thm_GlobalTheory_Unf_CutChar_conjBessel_isTh
import Theorems.hex_8e.hex_0b.Thm_GlobalTheory_Unf_Inhab_exists_weil_pair
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_Unf_Inhab_nonempty_volU
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.rat_zero



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Asc GlobalTheory.Asc.FamilyModel
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ConjWeil
variable {D : D7}
namespace GlobalTheory.Asc.FamilyModel
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {ρ : ℕ} (B : BesLev D ρ) {W W₀ : HSp D}
    (dW : HypDec W W₀ ρ) (n : ℕ) (g : Fin n → GA D B.V₀) :
    ∃ a : Gen ψ B.V B.V₀ W ρ (Fin n), a.Is ∧ a.g = g ∧ a.m = Measure.count ∧ a.x₀ = dW.e ∧
      ∀ y, ∀ x ∈ flagN a.d, ‖a.Th y x‖ = 1 := by
  obtain ⟨χV, χW, om, hom⟩ := Inhab.exists_weil_pair hψ B.V W
  obtain ⟨vS⟩ := Inhab.nonempty_volM D W.rank ρ
  obtain ⟨vb⟩ := Inhab.nonempty_volM D ρ B.V₀.rank
  obtain ⟨vU⟩ := Inhab.nonempty_volU D ρ
  obtain ⟨vW⟩ := Inhab.nonempty_vol W
  have hg : gramQ W dW.e = 0 := by rw [gramQ, ← Matrix.mul_assoc]; exact dW.ee
  have hT := CutChar.conjBessel_isTh D ψ hψ ρ B W dW.e hg
  have hn : ∀ x, ‖star (psiBes ψ B.d 1 (vecB B.o B.ζ) x)‖ = 1 := fun x => by
    rw [norm_star, psiBes, psiE]; exact hψ.1.2.1 _
  refine ⟨⟨B.d, χV, χW, om, vS, B.vN, vb, vU, vW, dW.e, Measure.count, g, fun _ x => star (psiBes ψ B.d 1 (vecB B.o B.ζ) x)⟩,
    ⟨hom, ⟨(isIsoSub_e dW).1, fun u _ => ?_⟩, inferInstanceAs (SFinite Measure.count), continuous_of_discreteTopology, fun _ => hT,
      hT.cont.comp continuous_snd, fun _ => 1, measurable_const, fun _ x _ => (hn x).le, fun k => Integrable.of_finite⟩,
    rfl, rfl, rfl, fun _ x _ => hn x⟩
  show adj u.1 ⬝ ((rat (gramQ W dW.e) : Mx D ρ ρ) ⬝ u.1) = rat (gramQ W dW.e)
  rw [hg, rat_zero, Matrix.zero_mul, Matrix.mul_zero]
end GlobalTheory.Asc.FamilyModel
