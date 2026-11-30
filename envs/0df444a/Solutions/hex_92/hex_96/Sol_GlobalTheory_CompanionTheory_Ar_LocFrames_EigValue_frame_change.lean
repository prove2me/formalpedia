-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue.frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:41.184382+00:00
-- url     : https://prove2.me/submissions/441774fc-92e0-47a0-b18e-99ac7da82a91

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_8f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentComplexPointTangents
import Theorems.hex_31.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_EigValue_sum_smul_comb
import Theorems.hex_7b.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_EigValue_coef_eq
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_EigValue_exists_coef
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
variable {A Ω T F V N : Type} [CommRing A] [Field Ω] [CommRing T] [AddCommGroup F] [Module A F]
  [AddCommGroup V] [Module Ω V] [AddCommGroup N] [Module T N]
namespace GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
theorem _root_.solution {g : A →+* Ω} (hg : Function.Injective g) {θ : A →+* T} (j : F →ₛₗ[g] V)
    (hj : Function.Injective j) (jy : F →ₛₗ[θ] N) {r n : ℕ} (f : Fin r → F) (e : Fin n → F)
    (hf : LinearIndependent Ω fun k => j (f k)) (he : LinearIndependent Ω fun i => j (e i))
    (hs : Submodule.span g.range (Set.range fun k => j (f k)) = Submodule.span g.range (Set.range fun i => j (e i)))
    (hu : LinearIndependent T fun k => jy (f k)) :
    LinearIndependent T (fun i => jy (e i)) ∧
      Submodule.span T (Set.range fun i => jy (e i)) = Submodule.span T (Set.range fun k => jy (f k)) := by
  choose C hC using fun i => exists_coef j hj f (e i) (hs ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose D hD using fun k => exists_coef j hj e (f k) (hs.symm ▸ Submodule.subset_span ⟨k, rfl⟩)
  let Cm : Matrix (Fin n) (Fin r) A := Matrix.of C
  let Dm : Matrix (Fin r) (Fin n) A := Matrix.of D
  have key : ∀ {a b : ℕ} (x : Fin a → F) (P : Matrix (Fin a) (Fin b) A) (Q : Matrix (Fin b) (Fin a) A) (y : Fin b → F),
      LinearIndependent Ω (fun i => j (x i)) → (∀ i, x i = ∑ k, P i k • y k) → (∀ k, y k = ∑ i, Q k i • x i) →
      P * Q = 1 := by
    intro a b x P Q y hx hP hQ
    ext i l
    have h1 : x i = ∑ m, (Matrix.vecMul (P i) Q) m • x m := by
      rw [← sum_smul_comb]
      conv_lhs => rw [hP i]
      exact Finset.sum_congr rfl fun k _ => by rw [hQ k]
    have h2 : j (x i) = ∑ m, g ((Matrix.vecMul (P i) Q) m) • j (x m) := by
      conv_lhs => rw [h1]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => j.map_smulₛₗ _ _
    have h3 := congrFun (coef_eq hx i _ h2) l
    have h4 : (Matrix.vecMul (P i) Q) l = (1 : Matrix (Fin a) (Fin a) A) i l := by
      apply hg
      rw [h3, Matrix.one_apply, Pi.single_apply]
      by_cases hh : i = l
      · simp [hh]
      · simp [hh, Ne.symm hh]
    rw [← h4, Matrix.mul_apply]
    simp only [Matrix.vecMul, dotProduct]
  have hCD : Cm * Dm = 1 := key e Cm Dm f he hC hD
  have hDC : Dm * Cm = 1 := key f Dm Cm e hf hD hC
  have hCDt : Cm.map θ * Dm.map θ = 1 := by
    rw [← Matrix.map_mul, hCD, Matrix.map_one _ (map_zero θ) (map_one θ)]
  have hDCt : Dm.map θ * Cm.map θ = 1 := by
    rw [← Matrix.map_mul, hDC, Matrix.map_one _ (map_zero θ) (map_one θ)]
  have hw : ∀ i, jy (e i) = ∑ k, (Cm.map θ) i k • jy (f k) := fun i => by
    conv_lhs => rw [hC i]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => jy.map_smulₛₗ _ _
  have hv : ∀ k, jy (f k) = ∑ i, (Dm.map θ) k i • jy (e i) := fun k => by
    conv_lhs => rw [hD k]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => jy.map_smulₛₗ _ _
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    simp_rw [hw] at ha
    rw [sum_smul_comb] at ha
    have h0 : Matrix.vecMul a (Cm.map θ) = 0 := by
      funext k
      exact Fintype.linearIndependent_iff.1 hu _ ha k
    have h1 : a = Matrix.vecMul (Matrix.vecMul a (Cm.map θ)) (Dm.map θ) := by
      rw [Matrix.vecMul_vecMul, hCDt, Matrix.vecMul_one]
    rw [h1, h0, Matrix.zero_vecMul]
    rfl
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show jy (e i) ∈ _
    rw [hw i]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show jy (f k) ∈ _
    rw [hv k]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
