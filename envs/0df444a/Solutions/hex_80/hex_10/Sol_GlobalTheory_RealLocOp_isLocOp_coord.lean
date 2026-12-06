-- Prove2me | solution 1 for GlobalTheory.RealLocOp.isLocOp_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:16:46.07407+00:00
-- url     : https://prove2.me/submissions/e74dbe0a-fe8f-4a3d-b27e-c3072ff12a29

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_9e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePointStatement
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergSmoothRapidSuperpositionTranslatesStatement
import Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBase
import Theorems.hex_66.hex_a6.Thm_GlobalTheory_PlaceTensor_base_ne_zero
import Theorems.hex_8a.hex_b2.Thm_GlobalTheory_RealLocOp_exists_om
import Theorems.hex_51.hex_8d.Thm_GlobalTheory_RealLocOp_exists_superpos
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_RealLocOp_isLocOp_integral
import Theorems.hex_b7.hex_98.Thm_GlobalTheory_RealLocOp_line
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_RealWeil_isHeis_rhoB
import Theorems.hex_3f.hex_64.Thm_GlobalTheory_RealWeil_sm_of_theta
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealLocOp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
set_option maxHeartbeats 800000
theorem solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hμ : IsCovolOne (ratL T S) μ 𝓕) {X F₀ : BB ψ S T} (hb : IsBase ψ θ S T sS sT ΛS ΛT F₀.1)
    {τ : D.what₂.Tau} (hx : IsLocal ψ θ S T sS sT ΛS ΛT (.inr τ) X.1) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (E : V →L[ℝ] (Ix S T → ℂ)) (J : V ≃ₗᵢ[ℝ] V)
    (hJ : ∀ x, J (J x) = -x) (hE : ∀ x y, (star (E y) ⬝ᵥ HM S T *ᵥ E x).im = omJ J x y) (h1 : ∀ z, ∃ y, E z = atPl τ y)
    (h2 : ∀ y, ∃ z, E z = atPl τ y ∧ E (J z) = atPl τ (cplxO (sS τ) (sT τ) y)) :
    IsLocOp ψ S T μ 𝓕 F₀.1 (.inr τ) X.1 := by
  obtain ⟨om, hom, e⟩ := exists_om S T
  have hρ : IsHeis (fun x y => om x y) (rhoV hψ σ S T) := by
    simp only [e]
    exact isHeis_rhoB h hψ
  borelize V
  have h0 : F₀ ≠ 0 := fun h0 => base_ne_zero hb (by rw [h0]; rfl)
  obtain ⟨c, hc, hci, hX⟩ := exists_superpos om hom hρ hJ E (fun x y => (e _ _).trans (hE x y))
    (sm_of_theta h hψ X hx.1) h0 fun A hA hs hann => by
      refine line h hψ hb hx A (fun C hC => hA C (fun v f => ?_) X) hs fun y => ?_
      · obtain ⟨y, hy⟩ := h1 v
        exact hy ▸ hC y f
      · obtain ⟨z, e1, e2⟩ := h2 y
        exact e1 ▸ e2 ▸ hann z
  have := isLocOp_integral h hψ hμ volume E h1 hc hci F₀
  rwa [← hX] at this
