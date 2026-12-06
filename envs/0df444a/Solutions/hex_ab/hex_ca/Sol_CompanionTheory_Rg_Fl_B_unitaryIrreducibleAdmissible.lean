-- Prove2me | solution 1 for CompanionTheory.Rg.Fl.B.unitaryIrreducibleAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:19.289383+00:00
-- url     : https://prove2.me/submissions/adc5488c-0fd4-4162-8adf-6963b0efc49a

import Definitions.hex_75.hex_25.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_AdmissibleOf
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_aa.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StatementCommutativeStatement
import Definitions.hex_7e.hex_23.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SimpleOfCommutativeStatementStatement
import Definitions.hex_2e.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StatementStarStatement
import Definitions.hex_43.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeAlgebraStatementStatement
import Definitions.hex_9d.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ModularityStatementStatement
import Definitions.hex_e5.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TransferStatementBisStatement
import Definitions.hex_be.hex_9b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ProjectionStatementStatement
import Definitions.hex_53.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PairingStatementStatement
import Definitions.hex_60.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FixedVectorStatementStatement
import Definitions.hex_b2.hex_57.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MovingStatementStatement
import Definitions.hex_37.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeparatedMovingStatementStatement
import Definitions.hex_5d.hex_64.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsomorphismStatementStatement
import Definitions.hex_d0.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatementStatement
import Definitions.hex_5a.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FactorizationStatementStatement
import Definitions.hex_dd.hex_64.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CartanDecompositionGLStatement
import Definitions.hex_05.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatementStatement
import Definitions.hex_1c.hex_4e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatementStatement
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Definitions.hex_b9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeriesStatement
import Definitions.hex_5d.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensorStatement
import Definitions.hex_f4.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DeltaStatementStatement
import Definitions.hex_65.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HenselStatementStatement
import Definitions.hex_c5.hex_18.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SandwichStatementStatement
import Definitions.hex_7e.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AnisotropicOfHenselAndSandwichStatement
import Definitions.hex_02.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistenceOfSandwichStatementStatement
import Definitions.hex_a6.hex_50.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PairingOfSandwichStatementStatement
import Definitions.hex_41.hex_0b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneOfHenselAndPairingStatement
import Definitions.hex_cc.hex_17.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SplittingOfSandwichAndPairingStatement
import Definitions.hex_71.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FrameOfAnisotropicPlaneSplittingStatement
import Definitions.hex_c2.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_WittStatementStatement
import Definitions.hex_8a.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TorusStatementStatement
import Definitions.hex_79.hex_02.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfFrameWittTorusStatement
import Definitions.hex_22.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwahoriStatementStatement
import Definitions.hex_c5.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LatticeCongruenceSubgroupsOpenCompactStatement
import Definitions.hex_c1.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsometricLatticeCongruenceSubgroupsStatement
import Definitions.hex_9e.hex_89.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_FinalB
import Theorems.hex_fa.hex_56.Thm_CompanionTheory_Rg_Fl_B_locPI
import Theorems.hex_71.hex_ef.Thm_CompanionTheory_Rg_Fl_admissible_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped InnerProductSpace
noncomputable section
namespace CompanionTheory.D.gk.admitted
namespace FinOfPIAux
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H]
theorem inner_left (σ : G →* (H →L[ℂ] H)) (hσ : ∀ g v, ‖σ g v‖ = ‖v‖) (g : G) (v w : H) :
    ⟪σ g v, w⟫_ℂ = ⟪v, σ g⁻¹ w⟫_ℂ := by
  let U : H →ₗᵢ[ℂ] H := { toLinearMap := (σ g : H →ₗ[ℂ] H), norm_map' := hσ g }
  have h1 : ⟪σ g v, σ g (σ g⁻¹ w)⟫_ℂ = ⟪v, σ g⁻¹ w⟫_ℂ := U.inner_map_map v (σ g⁻¹ w)
  have h2 : σ g (σ g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rwa [h2] at h1
end FinOfPIAux
end CompanionTheory.D.gk.admitted
end
end
section
open scoped InnerProductSpace
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted
namespace GlobalTheory.CompanionTheory.FixedProj
theorem stProj : StProj := by
  unfold StProj
  intro G H _ _ _ _ σ hiso K
  let V : Submodule ℂ H :=
    { carrier := {v | ∀ k ∈ K, σ k v = v}
      add_mem' := fun {a b} ha hb k hk => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha k hk, hb k hk]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun c v hv k hk => by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        rw [map_smul, hv k hk] }
  have hmem : ∀ v, v ∈ V ↔ ∀ k ∈ K, σ k v = v := fun v => Iff.rfl
  have hVc : IsClosed (V : Set H) := by
    have hV : (V : Set H) = ⋂ k ∈ K, {v | σ k v = v} := by
      ext v
      simp only [Set.mem_iInter]
      exact hmem v
    rw [hV]
    exact isClosed_biInter fun k _ => isClosed_eq (σ k).continuous continuous_id
  haveI : CompleteSpace V := hVc.completeSpace_coe
  have hin : ∀ g v w, inner ℂ (σ g v) w = inner ℂ v (σ g⁻¹ w) := CompanionTheory.D.gk.admitted.FinOfPIAux.inner_left σ hiso
  refine ⟨V.starProjection, ?_, ?_, ?_⟩
  · unfold IsAvg
    refine ⟨?_, ?_, ?_⟩
    · intro v k hk
      exact (hmem _).1 (V.starProjection_apply_mem v) k hk
    · intro v hv
      exact Submodule.starProjection_eq_self_iff.2 ((hmem v).2 hv)
    · intro v k hk
      have horth : σ k v - v ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have h1 : inner ℂ u (σ k v) = inner ℂ u v := by
          have h := hin k⁻¹ u v
          rw [inv_inv, (hmem u).1 hu k⁻¹ (K.inv_mem hk)] at h
          exact h.symm
        rw [inner_sub_right, h1, sub_self]
      have h0 := (Submodule.starProjection_apply_eq_zero_iff V).2 horth
      rw [map_sub, sub_eq_zero] at h0
      exact h0
  · intro u w
    exact Submodule.inner_starProjection_left_eq_right (K := V) u w
  · intro T hT
    have hTσ : ∀ g v, T (σ g v) = σ g (T v) := fun g v =>
      congrArg (fun S : H →L[ℂ] H => S v) (hT g)
    have hTV : ∀ v ∈ V, T v ∈ V := fun v hv k hk => by
      rw [← hTσ, (hmem v).1 hv k hk]
    have hadj : ∀ w ∈ V, ContinuousLinearMap.adjoint T w ∈ V := by
      intro w hw k hk
      apply ext_inner_right ℂ
      intro z
      rw [hin, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hTσ, ← hin,
        (hmem w).1 hw k hk]
    ext v
    have h1 : V.starProjection (T (V.starProjection v)) = T (V.starProjection v) :=
      Submodule.starProjection_eq_self_iff.2 (hTV _ (V.starProjection_apply_mem v))
    have hu : v - V.starProjection v ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal (K := V) v
    have h2 : V.starProjection (T (v - V.starProjection v)) = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff V).2
      rw [Submodule.mem_orthogonal] at hu ⊢
      intro w hw
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hu _ (hadj w hw)
    have hv : v = V.starProjection v + (v - V.starProjection v) := by abel
    show T (V.starProjection v) = V.starProjection (T v)
    conv_rhs => rw [hv]
    simp only [map_add]
    rw [h1, h2, add_zero]
end GlobalTheory.CompanionTheory.FixedProj
end
section
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.ProjectionStatement : StProj := by
  first | exact @GlobalTheory.CompanionTheory.FixedProj.stProj | exact GlobalTheory.CompanionTheory.FixedProj.stProj | (intros; apply GlobalTheory.CompanionTheory.FixedProj.stProj <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.Fl CompanionTheory.Rg.Fl.B
theorem solution : GlobalTheory.Published.UnitaryIrreducibleAdmissible := by
  exact admissible_of locPI GlobalTheory.T.ProjectionStatement
