-- Prove2me | solution 1 for GlobalTheory.ArcCM.exists_arcIn_numberField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:21.05204+00:00
-- url     : https://prove2.me/submissions/2d1b05da-53b3-49ed-9682-5698670dc7cd

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubringStatement
import Definitions.hex_67.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationDataStatement
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegenerationStatement
import Definitions.hex_0b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRosatiActionWeilPairingBalancedTriple
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_97.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataDescentNumberField
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_ArcCM_DescNum_epi_of_isPullback_field
import Theorems.hex_8e.hex_9c.Thm_GlobalTheory_ArcCM_DescNum_isPolFibre_of_isPullDeg
import Theorems.hex_59.hex_8e.Thm_GlobalTheory_LamF_exists_oAct_rosatiConj
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_25.hex_93.Thm_GlobalTheory_T_arcData_descends_principalIdealSubring
import Theorems.hex_06.hex_4a.Thm_GlobalTheory_T_exists_numberField_normalised_degenerationData
import Theorems.hex_63.hex_5c.Thm_GlobalTheory_T_exists_numberField_qkPoints_complex_degeneration
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_75.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_polOActPull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory
namespace PolFibre
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
end PolFibre
end GlobalTheory
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory
namespace PolFibre
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {f : R →+* R'} {g : R' →+* R''} {P : Out.PolAV (Sp R)} {P' : Out.PolAV (Sp R')} {P'' : Out.PolAV (Sp R'')}
  {φ : P'.A.left ⟶ P.A.left}
end PolFibre
end GlobalTheory
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCM
theorem solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (K : Type) [Field K] [NumberField K] [Algebra c.F K] (σ₁ : K →+* ℂ) (σ : c.F →+* ℂ) (B : GlobalTheory.CM.PAT H (Sp (𝓞 K))) (aC : ArcIn Dw l (RingHom.id c.F) ℂ σ) (φ : aC.D₀.P.A.left ⟶ B.pol.A.left) (n : ℕ), letI := H.starRing; σ₁.comp (algebraMap c.F K) = σ → 0 < n → IsPolFibre (σ₁.comp (algebraMap (𝓞 K) K)) B.pol aC.D₀.P φ → (∀ x, (aC.oa.onB.act x).left ≫ φ = φ ≫ (B.t.act.act x).left) → TauCan aC.D₀ n → ∃ (K₂ : Type) (_ : Field K₂) (_ : NumberField K₂) (_ : Algebra c.F K₂) (i : K →ₐ[c.F] K₂) (σ₂ : K₂ →+* ℂ) (a : ArcIn Dw l (RingHom.id c.F) K₂ (algebraMap c.F K₂)) (p : Out.IsPullDeg σ₂ a.D₀ aC.D₀) (ψ : a.D₀.P.A.left ⟶ B.pol.A.left), σ₂.comp (i : K →+* K₂) = σ₁ ∧ InBC σ₂ a aC p ∧ TauCan a.D₀ n ∧ IsPolFibre ((i : K →+* K₂).comp (algebraMap (𝓞 K) K)) B.pol a.D₀.P ψ ∧ ∀ x, (a.oa.onB.act x).left ≫ ψ = ψ ≫ (B.t.act.act x).left := by
  intro hK E _ _ _ H Dw l c K _ _ _ σ₁ σ B aC φ n hσ hn hφ hact htau
  letI := H.starRing
  obtain ⟨oa, hoa, -⟩ := GlobalTheory.LamF.exists_oAct_rosatiConj hK.laws E H (fun _ => rfl) K B
  obtain ⟨P, φP, hP⟩ := exists_isPolFibre hK.laws.polBaseChange (algebraMap (𝓞 K) K) B.pol
  obtain ⟨φ₁, hφ₁, e₁⟩ := PolFibre.cancel hP hφ
  obtain ⟨K₂, _, _, i₂, σ₂, D₂, p₂, ψ₂, hi₂, hψ₂, e₂⟩ :=
    GlobalTheory.T.exists_numberField_normalised_degenerationData hK K σ₁ P aC.D₀ φ₁ n hn hφ₁ aC.even aC.bimult htau
  have hM : 0 < l.M' := Nat.lcm_pos (by have := l.three_le; omega) l.A_pos
  obtain ⟨K₃, _, _, i₃, σ₃, D₃, q, p₃, hi₃, e₃, hQ⟩ :=
    GlobalTheory.T.exists_numberField_qkPoints_complex_degeneration hK K₂ σ₂ D₂ aC.D₀ p₂ n l.M' hn hM aC.bimult htau.1
  have hψ : IsPolFibre ((i₃.comp i₂).comp (algebraMap (𝓞 K) K)) B.pol D₃.P ((prj q ≫ ψ₂) ≫ φP) :=
    PolFibre.comp hP (PolFibre.comp hψ₂ (DescNum.isPolFibre_of_isPullDeg q))
  have eψ : prj p₃ ≫ (prj q ≫ ψ₂) ≫ φP = φ := by
    rw [← e₁, ← e₂, ← e₃]; simp only [Category.assoc]
  generalize (prj q ≫ ψ₂) ≫ φP = ψ at hψ eψ
  obtain ⟨oB, hoB⟩ := polOActPull _ _ _ B.pol D₃.P ψ hψ.2.1 hψ.2.2 (𝓞 E) oa
  letI : Algebra c.F K₃ := ((i₃.comp i₂).comp (algebraMap c.F K)).toAlgebra
  let i : K →ₐ[c.F] K₃ := { i₃.comp i₂ with commutes' := fun _ => rfl }
  have hσ₃ : σ₃.comp (i₃.comp i₂) = σ₁ := by rw [← RingHom.comp_assoc, hi₃, hi₂]
  have hb : σ = σ₃.comp (algebraMap c.F K₃) := by rw [← hσ, ← hσ₃]; rfl
  have hp₃ := (pull_grp p₃).1
  have hcomm : ∀ x, (aC.oa.onB.act x).left ≫ prj p₃ = prj p₃ ≫ (oB.act x).left := fun x => by
    have w : prj p₃ ≫ D₃.P.A.hom = aC.D₀.P.A.hom ≫ spMap σ₃ := hp₃.w
    generalize prj p₃ = π at eψ w
    refine hψ.2.1.1.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, eψ, hoB, ← Category.assoc, eψ, hact, hoa]
    · rw [Category.assoc, Category.assoc, Over.w, w, ← Category.assoc, Over.w]
  obtain ⟨a, p', ha, hp', hbc, hta⟩ := GlobalTheory.T.arcData_descends_principalIdealSubring hK E H Dw l c c.F (RingHom.id c.F) K₃ ℂ σ₃ (algebraMap c.F K₃) σ
    aC D₃ p₃ n oB σ₃.injective hb hn htau hcomm (fun v => hQ _ (Nat.dvd_lcm_left _ _) _)
    (fun v => hQ _ (Nat.dvd_lcm_right _ _) _)
  subst ha
  obtain rfl := eq_of_heq hp'
  refine ⟨K₃, inferInstance, inferInstance, inferInstance, i, σ₃, a, p', ψ, hσ₃, hbc, hta, hψ, fun x => ?_⟩
  have hepi : Epi (prj p') := DescNum.epi_of_isPullback_field σ₃ hp₃
  have h := hbc.2.2.2.1 x
  generalize prj p' = π at eψ h hepi
  rw [← cancel_epi π, ← Category.assoc, ← h, Category.assoc, eψ, ← Category.assoc, eψ, hact]
