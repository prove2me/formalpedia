-- Prove2me | solution 1 for GlobalTheory.RealLocOp.line
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:07:26.808648+00:00
-- url     : https://prove2.me/submissions/2932b632-bc22-4ca3-8178-c88836fb6763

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
import Theorems.hex_b9.hex_ec.Thm_GlobalTheory_PlaceTensor_isLatVac_mono
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_PlaceTensor_latO_mono
import Theorems.hex_a1.hex_5b.Thm_GlobalTheory_RealLocOp_dH_comm_line
import Theorems.hex_8e.hex_50.Thm_GlobalTheory_RealLocOp_fix_iff
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_RealLocOp_isFockVacAt_iff
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_RealLocOp_rhoV_comm
import Theorems.hex_d0.hex_ff.Thm_GlobalTheory_RealLocOp_smul_atPl
import Theorems.hex_ff.hex_6c.Thm_GlobalTheory_RealWeil_rhoB_comm
import Theorems.hex_3f.hex_64.Thm_GlobalTheory_RealWeil_sm_of_theta
import Theorems.hex_ad.hex_38.Thm_GlobalTheory_RealWeil_theta_of_sm
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_T_restrictedTensor_vacuum_eq_smul_basePoint
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Quasi
variable {X Γ : Type} [AddCommGroup X] [TopologicalSpace X] {r : Γ → X} {q : Γ → X → ℂ}
end Quasi
end GlobalTheory.RealWeil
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
noncomputable section
open GlobalTheory GlobalTheory.RealLocOp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {X F₀ : BB ψ S T} (hb : IsBase ψ θ S T sS sT ΛS ΛT F₀.1)
    {τ : D.what₂.Tau} (hx : IsLocal ψ θ S T sS sT ΛS ΛT (.inr τ) X.1) (A : BB ψ S T →L[ℂ] BB ψ S T)
    (hA : ∀ C : BB ψ S T →L[ℂ] BB ψ S T,
      (∀ y f, C (rhoV hψ σ S T (atPl τ y) f) = rhoV hψ σ S T (atPl τ y) (C f)) → C (A X) = A (C X))
    (hs : GlobalTheory.RealWeil.Sm (rhoV hψ σ S T) (A X))
    (hann : ∀ y, dH (rhoV hψ σ S T) (atPl τ y) (A X) +
      Complex.I • dH (rhoV hψ σ S T) (atPl τ (cplxO (sS τ) (sT τ) y)) (A X) = 0) : ∃ c : ℂ, A X = c • F₀ := by
  have sm := sm_of_theta h hψ X hx.1
  have h1 : ∀ {u : WO S T}, u.map (infPart D) = 0 → heisO ψ S T u X.1 = X.1 →
      heisO ψ S T u (A X).1 = (A X).1 := fun hu e =>
    (fix_iff hψ _ _).2 (by rw [hA _ fun v => rhoB_comm h hψ hu _, (fix_iff hψ _ _).1 e])
  obtain ⟨U, hU, hl⟩ := hx.1.level
  have h2 := isLatVac_mono (latO_mono (P := fun _ => True) fun _ _ => Sum.inl_ne_inr) hx.2.1
  obtain ⟨a, ha⟩ := GlobalTheory.T.restrictedTensor_vacuum_eq_smul_basePoint D ψ θ S T sS sT ΛS ΛT _ hb (A X).1
    (theta_of_sm h hψ _ hs ⟨U, hU, fun u hu h0 => h1 h0 (hl u hu h0)⟩)
    ⟨fun u hu => h1 (GlobalTheory.SplitScalar.latO_fin (AddSubgroup.nsmul_mem _ hu 2)) (h2.1 u hu),
      fun e he u hu hh => h1 (GlobalTheory.SplitScalar.latO_fin hu) (h2.2 e he u hu hh)⟩
    fun τ' => (isFockVacAt_iff h hψ hs τ' _).2 fun y => by
      by_cases ht : τ' = τ
      · subst ht
        exact hann y
      · have hd : ∀ y, dH (rhoV hψ σ S T) (atPl τ' y) (A X) = A (dH (rhoV hψ σ S T) (atPl τ' y) X) := fun y =>
          dH_comm_line A _ (fun t => hA _ fun v f => by rw [smul_atPl, rhoV_comm h hψ ht]) sm hs
        rw [hd, hd, ← map_smul, ← map_add,
          (isFockVacAt_iff h hψ sm τ' _).1 (hx.2.2 τ' fun e => ht (Sum.inr_injective e)) y, map_zero]
  exact ⟨a, QB_ext fun w => congrFun ha w⟩
