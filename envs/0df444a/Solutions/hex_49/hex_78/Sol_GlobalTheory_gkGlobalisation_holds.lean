-- Prove2me | solution 1 for GlobalTheory.gkGlobalisation_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:10:56.173091+00:00
-- url     : https://prove2.me/submissions/a8d7a36f-eac3-4b6f-8f6d-115daa22b417

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_08.hex_fc.Thm_CompanionTheory_D_gk_HC_K_finite_smooth_vectors
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Dec_FormF_rangeType
import Theorems.hex_93.hex_0a.Thm_GlobalTheory_DerivedAction_abstract
import Theorems.hex_6f.hex_cd.Thm_GlobalTheory_GKLie_bracket_mem
import Theorems.hex_8a.hex_0b.Thm_GlobalTheory_GKLie_conj_single
import Theorems.hex_a7.hex_a2.Thm_GlobalTheory_GKLie_cre_add_cim
import Theorems.hex_4f.hex_4b.Thm_GlobalTheory_GKLie_etr_intertwine
import Theorems.hex_d3.hex_28.Thm_GlobalTheory_GKLie_kset_facts
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_GKModule_isKStableOn_kFinVec
import Theorems.hex_7c.hex_47.Thm_GlobalTheory_GKPort_Closure_actM_vE
import Theorems.hex_53.hex_fa.Thm_GlobalTheory_GKPort_Closure_casimir_eq_etr
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_GKPort_Closure_dRep_skew
import Theorems.hex_82.hex_94.Thm_GlobalTheory_GKPort_Closure_exists_kIso_ne_bot
import Theorems.hex_c5.hex_f5.Thm_GlobalTheory_GKPort_Closure_isGKSub_kFinVec
import Theorems.hex_69.hex_72.Thm_GlobalTheory_GKPort_Closure_isURepOn_Kset
import Theorems.hex_8f.hex_45.Thm_GlobalTheory_GKPort_Closure_kType_exists
import Theorems.hex_ca.hex_87.Thm_GlobalTheory_GKPort_Closure_le_iSup_vIso
import Theorems.hex_5d.hex_9f.Thm_GlobalTheory_GKPort_Closure_mem_of_mem_closure
import Theorems.hex_ed.hex_de.Thm_GlobalTheory_GKPort_Closure_vAct_decomp
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_GKPort_Closure_vAct_kconj
import Theorems.hex_bd.hex_a4.Thm_GlobalTheory_GKPort_Closure_vAct_of_mem
import Theorems.hex_70.hex_08.Thm_GlobalTheory_GKPort_Closure_vIso_kStable
import Theorems.hex_cf.hex_0c.Thm_GlobalTheory_GKPort_Closure_vIso_le
import Theorems.hex_4e.hex_75.Thm_GlobalTheory_GKPort_Closure_vK_coe
import Theorems.hex_bf.hex_77.Thm_GlobalTheory_GKPort_KFinLink_lieIrr_of
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_HcPort_casimirActsByScalar_indefUnitary
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_HcPort_graphD
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_HcPort_kfinDense_UJC
import Theorems.hex_80.hex_da.Thm_GlobalTheory_KFinDual_decomp
import Theorems.hex_39.hex_f7.Thm_GlobalTheory_KFinDual_kIso_le
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_KFinDual_kIso_orth
import Theorems.hex_19.hex_5b.Thm_GlobalTheory_KFinDual_map_kIso_le
import Theorems.hex_ce.hex_db.Thm_GlobalTheory_recursive_matrixPower_eq_matrix_pow
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_scalarMatrix_mul_algebraMatrix_mul_apply
import Theorems.hex_bb.hex_88.Thm_P2M_GlobalTheory_GKLie_single_mul_single__47c160de2f2d
import Theorems.hex_71.hex_82.Thm_P2M_GlobalTheory_GKPort_Closure_finiteDimensional_kIso__e8d8cf492987
import Theorems.hex_23.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_casU_eq_casimir
import Theorems.hex_f5.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_closure_genSub_stable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped InnerProductSpace
namespace GlobalTheory
theorem etr_conj_scalar_matrix {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P) (k : ℕ) :
    Formalism.REAL.etr (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k = Formalism.REAL.etr E k := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  set L : Matrix (Fin n) (Fin n) A := (algebraMap ℂ A).mapMatrix P.transpose with hL
  set R : Matrix (Fin n) (Fin n) A := (algebraMap ℂ A).mapMatrix (P⁻¹).transpose with hR
  have hLR : L * R = 1 := by
    rw [hL, hR, ← map_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_one, map_one]
  have hRL : R * L = 1 := by
    rw [hL, hR, ← map_mul, ← Matrix.transpose_mul, h1, Matrix.transpose_one, map_one]
  have hE : Matrix.of (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) = L * Matrix.of E * R := by
    ext a b
    rw [hL, hR, scalarMatrix_mul_algebraMatrix_mul_apply]
    rfl
  have hpow : ∀ m : ℕ, (L * Matrix.of E * R) ^ m = L * (Matrix.of E) ^ m * R := by
    intro m
    induction m with
    | zero => simp [hLR]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc L * Matrix.of E ^ m * R * (L * Matrix.of E * R)
          = L * Matrix.of E ^ m * (R * L) * Matrix.of E * R := by simp only [mul_assoc]
        _ = L * (Matrix.of E ^ m * Matrix.of E) * R := by rw [hRL]; simp only [mul_assoc, one_mul]
  have hk := recursive_matrixPower_eq_matrix_pow (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k
  rw [hE, hpow, ← recursive_matrixPower_eq_matrix_pow] at hk
  have hent : ∀ a, Formalism.REAL.epow (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k a a
      = ∑ c, ∑ d, (P c a * P⁻¹ a d) • Formalism.REAL.epow E k c d := by
    intro a
    have := congrFun (congrFun hk a) a
    rw [hL, hR, scalarMatrix_mul_algebraMatrix_mul_apply] at this
    exact this
  unfold Formalism.REAL.etr
  simp only [hent]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h1, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end GlobalTheory
end
section
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.gelfandTrace_conj_invertible_scalarMatrix : ∀ {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P → ∀ k : ℕ, Formalism.REAL.etr (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k = Formalism.REAL.etr E k := by
  first | exact @GlobalTheory.etr_conj_scalar_matrix | exact GlobalTheory.etr_conj_scalar_matrix | (intros; apply GlobalTheory.etr_conj_scalar_matrix <;> assumption)
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem vAct_conj_etr (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P) (k : ℕ) :
    etr (fun a b => vAct hρ hV (P * single a b 1 * P⁻¹)) k = etr (fun a b => vAct hρ hV (single a b 1)) k := by
  have : (fun a b => vAct hρ hV (P * single a b 1 * P⁻¹)) =
      fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • vAct hρ hV (single c d 1) := by
    funext a b
    rw [conj_single]
    simp only [map_sum, map_smul]
  rw [this]
  exact GlobalTheory.T.gelfandTrace_conj_invertible_scalarMatrix (fun a b => vAct hρ hV (single a b 1)) P hP k
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem casimir_kequiv (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    {κ : Matrix (Fin n) (Fin n) ℂ} (hκ : κ ∈ Kset ε) (v w : V) (hw : (w : H) = ρ κ v) :
    ((ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) w : V) : H) = ρ κ ((ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) v : V) : H) := by
  have hw' : w = vK hV κ hκ v := Subtype.ext (by rw [hw, vK_coe])
  have hU : IsUnit κ := (isUnit_iff_isUnit_det κ).2 (isUnit_det_of_left_inverse (kset_facts hκ).1)
  have hint := etr_intertwine (fun a b => vAct hρ hV (single a b 1))
    (fun a b => vAct hρ hV (κ * single a b 1 * κ⁻¹)) (vK hV κ hκ) (fun a b => vAct_kconj hρ hV hκ _) 2
  rw [vAct_conj_etr hρ hV κ hU 2] at hint
  have hE : vE hρ hV = fun a b => vAct hρ hV (single a b 1) := rfl
  rw [casimir_eq_etr, hE]
  rw [hw', ← vK_coe hV κ hκ, ← Module.End.mul_apply, ← Module.End.mul_apply, hint]
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem casimir_mem_vIso (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) (Λ : Fin n → ℝ)
    (x : V) (hx : (x : H) ∈ vIso ε ρ V Λ) :
    ((ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) x : V) : H) ∈ vIso ε ρ V Λ := by
  set C : Module.End ℂ V := ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) with hC
  let P : Submodule ℂ V := (vIso ε ρ V Λ).comap (V.subtype ∘ₗ C)
  have hle : vIso ε ρ V Λ ≤ P.map V.subtype := by
    refine sSup_le ?_
    rintro S ⟨hSV, hS⟩ y hy
    refine ⟨⟨y, hSV hy⟩, ?_, rfl⟩
    haveI := hS.1
    let ι : S →ₗ[ℂ] V := Submodule.inclusion hSV
    let T : S →L[ℂ] H := LinearMap.toContinuousLinearMap (V.subtype ∘ₗ C ∘ₗ ι)
    have hT : ∀ s : S, T s = ((C (ι s) : V) : H) := fun _ => rfl
    show ((C ⟨y, hSV hy⟩ : V) : H) ∈ vIso ε ρ V Λ
    have hy' : ((C ⟨y, hSV hy⟩ : V) : H) = T ⟨y, hy⟩ := rfl
    rw [hy']
    by_cases h0 : T = 0
    · rw [h0]; simp
    · have hty := GlobalTheory.Dec.FormF.rangeType n ε Λ H ρ S H ρ T hS (fun k hk a b hab => by
        rw [hT, hT]
        exact casimir_kequiv hρ hV hk (ι a) (ι b) hab) h0
      have hle : LinearMap.range (T : S →ₗ[ℂ] H) ≤ V := by
        rintro _ ⟨s, rfl⟩
        exact (C (ι s)).2
      exact le_sSup (s := {S : Submodule ℂ H | S ≤ V ∧ IsKTypeOf ε ρ Λ S}) ⟨hle, hty⟩ ⟨_, rfl⟩
  obtain ⟨x', hx', he⟩ := hle hx
  have : x' = x := Subtype.ext he
  subst this
  exact hx'
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem vAct_bracket_of_mem (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) (hY : Y ∈ lieSet ε) :
    vAct hρ hV (X * Y - Y * X) = vAct hρ hV X * vAct hρ hV Y - vAct hρ hV Y * vAct hρ hV X := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [vAct_of_mem hρ hV (bracket_mem hX hY), LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    Submodule.coe_sub]
  simp only [vAct_of_mem hρ hV hX, vAct_of_mem hρ hV hY]
  exact (dRep_add_bracket hρ (hV.smooth v v.2) hX hY).2
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem vAct_bracket (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    vAct hρ hV (X * Y - Y * X) = vAct hρ hV X * vAct hρ hV Y - vAct hρ hV Y * vAct hρ hV X := by
  have hm : ∀ X1 X2 Y1 Y2 : Matrix (Fin n) (Fin n) ℂ,
      (X1 + Complex.I • X2) * (Y1 + Complex.I • Y2) - (Y1 + Complex.I • Y2) * (X1 + Complex.I • X2) =
        (X1 * Y1 - Y1 * X1) + Complex.I • (X1 * Y2 - Y2 * X1) + Complex.I • (X2 * Y1 - Y1 * X2) -
          (X2 * Y2 - Y2 * X2) := by
    intro X1 X2 Y1 Y2
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
      smul_sub, smul_add, smul_neg, neg_smul, Complex.I_mul_I]
    module
  have h := hm (cre ε X) (cim ε X) (cre ε Y) (cim ε Y)
  rw [cre_add_cim, cre_add_cim] at h
  rw [h, map_sub, map_add, map_add, map_smul, map_smul, vAct_bracket_of_mem hρ hV (cre_mem X) (cre_mem Y),
    vAct_bracket_of_mem hρ hV (cre_mem X) (cim_mem Y), vAct_bracket_of_mem hρ hV (cim_mem X) (cre_mem Y),
    vAct_bracket_of_mem hρ hV (cim_mem X) (cim_mem Y), vAct_decomp hρ hV X, vAct_decomp hρ hV Y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
    smul_sub, smul_add, smul_neg, neg_smul, Complex.I_mul_I]
  module
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem isGlRep_vE (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) :
    ReciprocityTheory.ChartRestriction.DS.IsGlRep (vE hρ hV) := by
  intro a b c d
  simp only [vE]
  rw [← vAct_bracket, single_mul_single', single_mul_single', map_sub]
  split_ifs <;> simp
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem isDerivedOn_vE (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) :
    ReciprocityTheory.ChartRestriction.DS.IsDerivedOn ε ρ V (vE hρ hV) := by
  refine ⟨isGlRep_vE hρ hV, fun k hk v hv => hV.kStable k hk v hv, fun X hX v => ?_⟩
  rw [actM_vE, vAct_of_mem hρ hV hX]
  have h : HasDerivAt (fun t : ℝ => ρ (NormedSpace.exp (t • X)) (v : H)) (dRep ρ X v) 0 :=
    (differentiableAt_orbit (hV.smooth v v.2) hX).hasDerivAt
  simpa only [Complex.coe_smul] using h
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem casimir_symm (hU : IsURepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) (x y : V) :
    ⟪ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) x, y⟫_ℂ = ⟪x, ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) y⟫_ℂ := by
  have hI := ReciprocityTheory.ChartRestriction.DS.isInfUnitary_of_isDerivedOn hU (isDerivedOn_vE hU.1 hV)
  simp only [ReciprocityTheory.ChartRestriction.DS.casimir, LinearMap.sum_apply, Module.End.mul_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hI, hI, ← mul_assoc]
  have : ReciprocityTheory.ChartRestriction.DS.adjSign ε a b * ReciprocityTheory.ChartRestriction.DS.adjSign ε b a = 1 := by
    unfold ReciprocityTheory.ChartRestriction.DS.adjSign
    by_cases h : ε a = ε b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [this, one_mul]
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem rep_mem_closure_of_vIso [CompleteSpace H] (hU : IsURepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    (hA : IsAdmissibleSub ε ρ V) (Λ : Fin n → ℝ) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) {x : H}
    (hx : x ∈ vIso ε ρ V Λ) : ρ g x ∈ V.topologicalClosure := by
  classical
  have hD := isDerivedOn_vE hU.1 hV
  set C : Module.End ℂ V := ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) with hC
  let A' : Submodule ℂ V := (vIso ε ρ V Λ).comap V.subtype
  haveI hfin : FiniteDimensional ℂ (vIso ε ρ V Λ) := hA Λ
  haveI : FiniteDimensional ℂ A' := by
    have e := Submodule.equivMapOfInjective V.subtype Subtype.val_injective A'
    have : FiniteDimensional ℂ (A'.map V.subtype) :=
      Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
    exact LinearEquiv.finiteDimensional e.symm
  have hCA : ∀ y ∈ A', C y ∈ A' := fun y hy => casimir_mem_vIso hU.1 hV Λ y hy
  let T : Module.End ℂ A' := C.restrict hCA
  have hT : T.IsSymmetric := fun a b => casimir_symm hU hV a.1 b.1
  have htop : (⨆ μ, Module.End.eigenspace T μ) = ⊤ := by
    have := hT.orthogonalComplement_iSup_eigenspaces_eq_bot
    exact Submodule.orthogonal_eq_bot_iff.1 this
  have main : ∀ y : A', ρ g ((y : V) : H) ∈ V.topologicalClosure := by
    intro y
    have hy : y ∈ ⨆ μ, Module.End.eigenspace T μ := by rw [htop]; trivial
    refine Submodule.iSup_induction _ (motive := fun y : A' => ρ g ((y : V) : H) ∈ V.topologicalClosure) hy
      (fun μ z hz => ?_) (by simp) (fun a b ha hb => by
        simpa only [Submodule.coe_add, map_add] using add_mem ha hb)
    by_cases hz0 : z = 0
    · simp [hz0]
    have hreal : (starRingEnd ℂ) μ = μ :=
      hT.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector ⟨hz, hz0⟩)
    obtain ⟨c, rfl⟩ : ∃ c : ℝ, (c : ℂ) = μ := ⟨μ.re, (Complex.conj_eq_iff_real.1 hreal).choose_spec ▸ by simp⟩
    let W : Submodule ℂ V := (Module.End.eigenspace T (c : ℂ)).map A'.subtype
    have hWf : FiniteDimensional ℂ W := inferInstance
    have hWc : ∀ v ∈ W, ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) v = (c : ℂ) • v := by
      rintro _ ⟨u, hu, rfl⟩
      have := Module.End.mem_eigenspace_iff.1 hu
      exact congrArg Subtype.val this
    have hWK : ∀ k ∈ ReciprocityTheory.ChartRestriction.DS.Kset ε, ∀ v ∈ W, ∃ w ∈ W, (w : H) = ρ k v := by
      rintro k hk _ ⟨u, hu, rfl⟩
      have hkV : ρ k ((u : V) : H) ∈ V := hV.kStable k hk _ (u : V).2
      have hkA : (⟨_, hkV⟩ : V) ∈ A' := vIso_kStable Λ k hk _ u.2
      refine ⟨⟨_, hkV⟩, ⟨⟨_, hkA⟩, ?_, rfl⟩, rfl⟩
      refine Module.End.mem_eigenspace_iff.2 (Subtype.ext (Subtype.ext ?_))
      have h1 := casimir_kequiv hU.1 hV hk (u : V) ⟨_, hkV⟩ rfl
      have h2 := Module.End.mem_eigenspace_iff.1 hu
      have h3 : ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) (u : V) = (c : ℂ) • (u : V) := congrArg Subtype.val h2
      rw [h3] at h1
      show ((C ⟨_, hkV⟩ : V) : H) = (c : ℂ) • ρ k ((u : V) : H)
      rw [hC, h1]
      exact (ρ k).map_smul _ _
    have hWst := ReciprocityTheory.ChartRestriction.DS.isKStableSub_of_kStable hU hD W hWf hWK
    have hz' := ReciprocityTheory.ChartRestriction.DS.closure_genSub_stable hU hD hWf hWst hWc g hg ((z : V) : H)
      (Submodule.le_topologicalClosure _ ⟨(z : V), (le_sInf fun _ hT' => hT'.1 :
        W ≤ ReciprocityTheory.ChartRestriction.DS.genSub (vE hU.1 hV) W) ⟨z, hz, rfl⟩, rfl⟩)
    exact Submodule.topologicalClosure_mono (Submodule.map_subtype_le _ _) hz'
  exact main ⟨⟨x, vIso_le Λ hx⟩, hx⟩
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem admissibleClosure_gKSubmodule : GlobalTheory.Published.AdmissibleClosure := by
  intro n ε H _ _ _ σ hU V hV hA
  refine ⟨fun g hg w hw => ?_, fun w hw hk => mem_of_mem_closure hU hV hA hw hk⟩
  have hgen : ∀ v ∈ V, σ g v ∈ V.topologicalClosure := by
    intro v hv
    refine Submodule.iSup_induction (vIso ε σ V) (motive := fun v => σ g v ∈ V.topologicalClosure)
      (le_iSup_vIso (isURepOn_Kset hU) (kType_exists hU) hV hv)
      (fun Λ y hy => rep_mem_closure_of_vIso hU hV hA Λ hg hy) (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  have hw' : w ∈ closure (V : Set H) := by rwa [← Submodule.topologicalClosure_coe]
  have := map_mem_closure (σ g).continuous hw' (t := (V.topologicalClosure : Set H)) hgen
  rwa [(Submodule.isClosed_topologicalClosure V).closure_eq] at this
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
section Two
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
theorem form_prop [Nontrivial H₁] (hU₁ : IsURepOn (UJset ε) σ₁) (hI₁ : IsIrredOn (UJset ε) σ₁)
    (hU₂ : IsURepOn (UJset ε) σ₂) (hI₂ : IsIrredOn (UJset ε) σ₂) (T : H₁ →ₗ[ℂ] H₂)
    (hTf : ∀ v, IsKFin ε σ₁ v → IsKFin ε σ₂ (T v))
    (hinj : ∀ v, IsKFin ε σ₁ v → T v = 0 → v = 0)
    (hK : ∀ k ∈ Kset ε, ∀ v, IsKFin ε σ₁ v → T (σ₁ k v) = σ₂ k (T v))
    (hL : ∀ X ∈ lieSet ε, ∀ v, IsKFin ε σ₁ v → T (dRep σ₁ X v) = dRep σ₂ X (T v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w, IsKFin ε σ₁ v → IsKFin ε σ₁ w → ⟪T v, T w⟫_ℂ = (c : ℂ) * ⟪v, w⟫_ℂ := by
  classical
  have hUK₁ := isURepOn_Kset hU₁
  have hUK₂ := isURepOn_Kset hU₂
  have hG₁ := isGKSub_kFinVec hU₁ hI₁
  have hG₂ := isGKSub_kFinVec hU₂ hI₂
  obtain ⟨Λ₀, hΛ₀⟩ := exists_kIso_ne_bot hU₁
  set A : Submodule ℂ H₁ := GlobalTheory.KFinDual.kIso ε σ₁ Λ₀ with hAdef
  haveI : FiniteDimensional ℂ A := finiteDimensional_kIso' hU₁ hI₁ Λ₀
  have hAK : ∀ x ∈ A, IsKFin ε σ₁ x := fun x hx => GlobalTheory.KFinDual.kIso_le Λ₀ hx
  haveI : Nontrivial A := Submodule.nontrivial_iff_ne_bot.2 hΛ₀
  let L : A →L[ℂ] H₂ := LinearMap.toContinuousLinearMap (T ∘ₗ A.subtype)
  have hL' : ∀ x : A, L x = T x := fun _ => rfl
  let P : A →L[ℂ] A := (ContinuousLinearMap.adjoint L) ∘L L
  have hP : ∀ x y : A, ⟪P x, y⟫_ℂ = ⟪L x, L y⟫_ℂ := fun x y =>
    ContinuousLinearMap.adjoint_inner_left L y (L x)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (P : Module.End ℂ A)
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have hPy : P y = μ • y := Module.End.mem_eigenspace_iff.1 hy.1
  have hy0 : (y : H₁) ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have hTy0 : T y ≠ 0 := fun h => hy0 (hinj _ (hAK _ y.2) h)
  have hnum : (starRingEnd ℂ) μ * ((‖(y : H₁)‖ : ℂ) ^ 2) = ((‖T y‖ : ℂ) ^ 2) := by
    have h1 := hP y y
    rw [hPy, inner_smul_left, hL', Submodule.coe_inner, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  set c : ℝ := ‖T y‖ ^ 2 / ‖(y : H₁)‖ ^ 2 with hc
  have hny : 0 < ‖(y : H₁)‖ := norm_pos_iff.2 hy0
  have hnT : 0 < ‖T y‖ := norm_pos_iff.2 hTy0
  have hcpos : 0 < c := by positivity
  have hμc : (starRingEnd ℂ) μ = (c : ℂ) := by
    have hne : ((‖(y : H₁)‖ : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hny.ne')
    rw [hc]
    push_cast
    rw [eq_div_iff hne]
    exact hnum
  have hkey : ∀ w, IsKFin ε σ₁ w → ⟪T y, T w⟫_ℂ = (c : ℂ) * ⟪(y : H₁), w⟫_ℂ := by
    intro w hw
    have hd := GlobalTheory.KFinDual.decomp n ε H₁ σ₁ hUK₁ (kType_exists hU₁) w hw
    refine Submodule.iSup_induction _ (motive := fun w => ⟪T y, T w⟫_ℂ = (c : ℂ) * ⟪(y : H₁), w⟫_ℂ) hd
      (fun Λ z hz => ?_) (by simp) (fun a b ha hb => by simp only [map_add, inner_add_right, ha, hb]; ring)
    by_cases hΛ : Λ = Λ₀
    · subst hΛ
      have h1 := hP y ⟨z, hz⟩
      rw [hPy, inner_smul_left, hμc, hL', hL', Submodule.coe_inner] at h1
      exact h1.symm
    · have hne : Λ₀ ≠ Λ := fun h => hΛ h.symm
      have h1 := GlobalTheory.KFinDual.kIso_orth hUK₁ hΛ (y : H₁) y.2 z hz
      have h2 := GlobalTheory.KFinDual.kIso_orth hUK₂ hΛ (T y)
        (GlobalTheory.KFinDual.map_kIso_le (ρ := σ₁) (π := σ₂) (T := T) hK Λ₀ (Submodule.mem_map_of_mem y.2)) (T z)
        (GlobalTheory.KFinDual.map_kIso_le (ρ := σ₁) (π := σ₂) (T := T) hK Λ (Submodule.mem_map_of_mem hz))
      rw [h1, h2, mul_zero]
  let R : Submodule ℂ H₁ :=
    { carrier := {x | IsKFin ε σ₁ x ∧ ∀ w, IsKFin ε σ₁ w → ⟪T x, T w⟫_ℂ = (c : ℂ) * ⟪x, w⟫_ℂ}
      add_mem' := fun {a b} ha hb => ⟨(kFinVec ε σ₁).add_mem ha.1 hb.1, fun w hw => by
        simp only [map_add, inner_add_left, ha.2 w hw, hb.2 w hw]; ring⟩
      zero_mem' := ⟨(kFinVec ε σ₁).zero_mem, fun w _ => by simp⟩
      smul_mem' := fun r a ha => ⟨(kFinVec ε σ₁).smul_mem r ha.1, fun w hw => by
        simp only [map_smul, inner_smul_left, ha.2 w hw]; ring⟩ }
  have hRle : R ≤ GlobalTheory.KFinVec.kFinSub ε σ₁ := fun x hx => hx.1
  have hRst : GlobalTheory.KFinVec.IsLieStable ε σ₁ R := by
    intro X hX x hx
    have hdx : IsKFin ε σ₁ (dRep σ₁ X x) := hG₁.lieStable X hX x hx.1
    refine ⟨hdx, fun w hw => ?_⟩
    have hdw : IsKFin ε σ₁ (dRep σ₁ X w) := hG₁.lieStable X hX w hw
    rw [hL X hX x hx.1, dRep_skew hU₂ hX (hG₂.smooth _ (hTf x hx.1)) (hG₂.smooth _ (hTf w hw)), ← hL X hX w hw,
      hx.2 _ hdw, dRep_skew hU₁ hX (hG₁.smooth _ hx.1) (hG₁.smooth _ hw)]
    ring
  have hyR : (y : H₁) ∈ R := ⟨hAK _ y.2, hkey⟩
  rcases GlobalTheory.GKPort.KFinLink.lieIrr_of hU₁ hI₁ R hRle hRst with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ hyR)) hy0
  · exact ⟨c, hcpos, fun v w hv _ => by
      have hvR : v ∈ R := h ▸ (hv : v ∈ GlobalTheory.KFinVec.kFinSub ε σ₁)
      exact hvR.2 w ‹_›⟩
end Two
end GlobalTheory.GKPort.Closure
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem infinitesimalEquivalence_unitaryGroupPQ : GlobalTheory.Published.InfinitesimalEquivalence := by
  intro n ε H₁ _ _ _ _ H₂ _ _ _ _ σ₁ σ₂ hU₁ hI₁ hU₂ hI₂ e he
  classical
  have hG₁ := isGKSub_kFinVec hU₁ hI₁
  have hG₂ := isGKSub_kFinVec hU₂ hI₂
  obtain ⟨T, hT⟩ := LinearMap.exists_extend ((kFinVec ε σ₂).subtype ∘ₗ e.toLinearMap)
  have hTe : ∀ v : kFinVec ε σ₁, T v = (e v : H₂) := fun v => LinearMap.congr_fun hT v
  have hTf : ∀ v, IsKFin ε σ₁ v → IsKFin ε σ₂ (T v) := fun v hv => by
    rw [hTe ⟨v, hv⟩]; exact (e ⟨v, hv⟩).2
  obtain ⟨c, hc, hB⟩ := form_prop hU₁ hI₁ hU₂ hI₂ T hTf
    (fun v hv h => by
      have h1 : e ⟨v, hv⟩ = 0 := Subtype.ext (by rw [← hTe ⟨v, hv⟩]; exact h)
      exact congrArg Subtype.val (e.map_eq_zero_iff.1 h1))
    (fun k hk v hv => by
      have hkv := isKStableOn_kFinVec ε σ₁ k hk v hv
      rw [hTe ⟨_, hkv⟩, hTe ⟨v, hv⟩]
      exact he.1 k hk ⟨v, hv⟩ ⟨_, hkv⟩ rfl)
    (fun X hX v hv => by
      have hxv := hG₁.lieStable X hX v hv
      rw [hTe ⟨_, hxv⟩, hTe ⟨v, hv⟩]
      exact he.2 X hX ⟨v, hv⟩ ⟨_, hxv⟩ rfl)
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  set r : ℝ := (√c)⁻¹ with hr
  have hrpos : 0 < r := inv_pos.2 hs
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrpos.ne'
  have hD : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}, IsURepOn (UJset ε) σ →
      DenseRange (kFinVec ε σ).subtype := fun hU => by
    have := GlobalTheory.HcPort.kfinDense_UJC hU
    refine this.mono ?_
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have d₁ := hD hU₁
  have d₂ : DenseRange ((r : ℂ) • (kFinVec ε σ₂).subtype) := (hD hU₂).mono (by
    rintro _ ⟨v, rfl⟩
    exact ⟨(r : ℂ)⁻¹ • v, by
      rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hr0, one_smul]⟩)
  have hn : ∀ v, ‖((r : ℂ) • (kFinVec ε σ₂).subtype) (e v)‖ = ‖(kFinVec ε σ₁).subtype v‖ := fun v => by
    have h2 : ‖(e v : H₂)‖ ^ 2 = c * ‖(v : H₁)‖ ^ 2 := by
      have h := congrArg Complex.re (hB v v v.2 v.2)
      rw [Complex.re_ofReal_mul, hTe v] at h
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact h
    have h3 : ‖(e v : H₂)‖ = √c * ‖(v : H₁)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (e v : H₂)), h2, Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]
    show ‖(r : ℂ) • (e v : H₂)‖ = ‖(v : H₁)‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, h3, hr, inv_mul_cancel_left₀ hs.ne']
  let U := e.extendOfIsometry (kFinVec ε σ₁).subtype ((r : ℂ) • (kFinVec ε σ₂).subtype) d₁ d₂ hn
  have hUe : ∀ v : kFinVec ε σ₁, U v = (r : ℂ) • (e v : H₂) := fun v =>
    LinearEquiv.extendOfIsometry_eq e _ _ d₁ d₂ hn v
  have hρ₁ := hU₁.1
  have hρ₂ := hU₂.1
  have hD₁ := isDerivedOn_vE hρ₁ hG₁
  have hD₂ := isDerivedOn_vE hρ₂ hG₂

  have hcomm : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (v : kFinVec ε σ₁),
      e (vAct hρ₁ hG₁ Y v) = vAct hρ₂ hG₂ Y (e v) := by
    have hX : ∀ X ∈ lieSet ε, ∀ v : kFinVec ε σ₁, e (vAct hρ₁ hG₁ X v) = vAct hρ₂ hG₂ X (e v) := fun X hX v =>
      Subtype.ext (by
        rw [vAct_of_mem hρ₂ hG₂ hX]
        exact he.2 X hX v _ (vAct_of_mem hρ₁ hG₁ hX v))
    intro Y v
    rw [vAct_decomp hρ₁ hG₁ Y, vAct_decomp hρ₂ hG₂ Y]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hX _ (cre_mem Y), hX _ (cim_mem Y)]

  obtain ⟨cs, hcs⟩ := GlobalTheory.HcPort.casimirActsByScalar_indefUnitary n ε H₁ σ₁ hU₁ hI₁
  have hsm := (CompanionTheory.D.gk.HC.K_finite_smooth_vectors n ε H₁ σ₁ hU₁ hI₁).1
  have hcas : ∀ v, ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ₁ hG₁) v = (cs : ℂ) • v := fun v => Subtype.ext (by
    have h1 := ReciprocityTheory.ChartRestriction.DS.casU_eq_casimir hD₁ v
    have h2 := ReciprocityTheory.ChartRestriction.DS.casU_eq_casimir (ReciprocityTheory.ChartRestriction.DS.isDerivedOn_smE hU₁) ⟨(v : H₁), hsm _ v.2⟩
    rw [hcs] at h2
    rw [← h1]
    exact h2)
  have main : ∀ g ∈ UJset ε, ∀ w : kFinVec ε σ₁, U (σ₁ g w) = σ₂ g (U w) := by
    intro g hg w
    obtain ⟨S, hSf, hwS, hSK⟩ := w.2
    let W : Submodule ℂ (kFinVec ε σ₁) := S.comap (kFinVec ε σ₁).subtype
    have hWf : FiniteDimensional ℂ W := by
      have e' := Submodule.equivMapOfInjective (kFinVec ε σ₁).subtype Subtype.val_injective W
      have : FiniteDimensional ℂ (W.map (kFinVec ε σ₁).subtype) :=
        Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
      exact LinearEquiv.finiteDimensional e'.symm
    have hWK : ReciprocityTheory.ChartRestriction.DS.IsKStableSub ε (vE hρ₁ hG₁) W :=
      ReciprocityTheory.ChartRestriction.DS.isKStableSub_of_kStable hU₁ hD₁ W hWf fun k hk v hv =>
        ⟨⟨_, isKStableOn_kFinVec ε σ₁ k hk v v.2⟩, hSK k hk v hv, rfl⟩
    have := GlobalTheory.HcPort.graphD hU₁ hU₂ hD₁ hD₂ (vE hρ₁ hG₁) LinearMap.id ((r : ℂ) • e.toLinearMap)
      (fun _ _ h => h) (fun _ _ _ => rfl)
      (fun a b v => by
        simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul, vE, hcomm])
      hcas U.toContinuousLinearEquiv.toContinuousLinearMap (fun v => hUe v) hWf hWK
      (show w ∈ W from hwS) hg
    simpa [hUe w] using this
  refine ⟨U, r, hrpos, fun g hg x => ?_, hUe⟩
  exact d₁.induction_on (p := fun x => U (σ₁ g x) = σ₂ g (U x)) x
    (isClosed_eq (U.continuous.comp (σ₁ g).continuous) ((σ₂ g).continuous.comp U.continuous))
    fun w => main g hg w
end GlobalTheory.GKPort.Closure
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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory
theorem solution : GlobalTheory.Published.GKGlobalisation := by
  exact ⟨GlobalTheory.GKPort.Closure.admissibleClosure_gKSubmodule, GlobalTheory.GKPort.Closure.infinitesimalEquivalence_unitaryGroupPQ⟩
