-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.KsIso.stab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:22.761244+00:00
-- url     : https://prove2.me/submissions/53af6d8b-54a1-486f-a24b-a9600eb6def3

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {LL LL' LL'' Ks Ks' Ks'' WL WL' WL'' G G' G'' : Type} [Field LL] [Field LL'] [Field LL'']
  [Field Ks] [NumberField Ks] [Algebra Ks LL] [Field Ks'] [NumberField Ks'] [Algebra Ks' LL']
  [Field Ks''] [NumberField Ks''] [Algebra Ks'' LL'']
  [AddCommGroup WL] [Module LL WL] [Module Ks WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  [AddCommGroup WL'] [Module LL' WL'] [Module Ks' WL'] [Module (𝓞 Ks') WL'] [IsScalarTower (𝓞 Ks') Ks' WL']
  [AddCommGroup WL''] [Module LL'' WL''] [Module Ks'' WL''] [Module (𝓞 Ks'') WL''] [IsScalarTower (𝓞 Ks'') Ks'' WL'']
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {W' : (LL' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)]
  {W'' : (LL'' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W'' σ)] [∀ σ, InnerProductSpace ℂ (W'' σ)]
  [Group G] [Group G'] [Group G'']
open GlobalTheory.TwInputs.Move.KsIso
variable {ι : LL →+* LL'} {eK : Ks ≃+* Ks'} {γ : G ≃* G'} {A : Arith.FormsL LL Ks WL W G} {A' : Arith.FormsL LL' Ks' WL' W' G'}
namespace GlobalTheory.TwInputs.Move.KsIso
theorem _root_.solution (q : KsIso ι eK γ A A') :
    (∀ g x, x ∈ A.WK → A.ρ g x ∈ A.WK) ↔ ∀ g x, x ∈ A'.WK → A'.ρ g x ∈ A'.WK := by
  refine ⟨fun h g x hx => ?_, fun h g x hx => ?_⟩
  · have := (q.rho (γ.symm g) (q.φ.symm ⟨x, hx⟩) ⟨_, h _ _ (q.φ.symm ⟨x, hx⟩).2⟩).1 rfl
    rw [γ.apply_symm_apply, q.φ.apply_symm_apply] at this
    exact this ▸ Subtype.property _
  · have := (q.rho g ⟨x, hx⟩ (q.φ.symm ⟨_, h (γ g) _ (q.φ ⟨x, hx⟩).2⟩)).2 (by rw [q.φ.apply_symm_apply])
    exact this ▸ Subtype.property _
end GlobalTheory.TwInputs.Move.KsIso
