-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:52:31.634105+00:00
-- url     : https://prove2.me/submissions/8be1346c-6197-40a5-972c-61560ff6615f

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_aa.hex_c4.Thm_GlobalTheory_SplitChart_exists_chart
import Theorems.hex_02.hex_14.Thm_GlobalTheory_SplitFrame_exists_frame
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_bf.hex_c3.Thm_GlobalTheory_SplitHecke_Stab_mem_KsphC_iff_gInt
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_SplitHecke_intM_iff
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val
import Theorems.hex_6b.hex_5b.Thm_GlobalTheory_SplitHomLattice_mem_latO_iff_intM
import Theorems.hex_fe.hex_d5.Thm_GlobalTheory_SplitLinear_chart_inj
import Theorems.hex_4d.hex_29.Thm_GlobalTheory_SplitLinear_exists_section
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_SplitLinear_section_act
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_SplitLinear_suppAt_of
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_SplitOnto_exists_suppAt_rho_eq
import Theorems.hex_36.hex_10.Thm_GlobalTheory_SplitScalar_off_smul_mt_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
theorem coord_tgt {K : Type} [Field K] {a b : ℕ} (c : K) (B H g : Matrix (Fin b) (Fin b) K) (C : Matrix (Fin a) (Fin a) K)
    (m : Matrix (Fin a) (Fin b) K) (h : H * B = B * gᵀ) : H * (c • (B * mᵀ * C)) * (1 : Matrix (Fin a) (Fin a) K) = c • (B * (m * g)ᵀ * C) := by
  rw [Matrix.mul_one, Matrix.mul_smul, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]
end GlobalTheory.DownLift.SplitGen
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
theorem splitHalf_coordinate_source_matrix_identity {K : Type} [Field K] {a b : ℕ} (c : K) (B : Matrix (Fin b) (Fin b) K) (C G k : Matrix (Fin a) (Fin a) K)
    (m : Matrix (Fin a) (Fin b) K) (h : C * G = kᵀ * C) :
    (1 : Matrix (Fin b) (Fin b) K) * (c • (B * mᵀ * C)) * G = c • (B * (k * m)ᵀ * C) := by
  rw [Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc _ C, h, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
end GlobalTheory.DownLift.SplitGen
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitHecke GlobalTheory.SplitLinear
theorem solution (S T : HSp D) (he : IsSplitIdem D e) :
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (τ : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) →+ WO S T),
      (∀ m, IsHalf e (τ m)) ∧ (∀ x, IsHalf e x → ∃ m, τ m = x) ∧
      (∀ m, τ m ∈ lat0 S T ↔ ∃ z : Matrix (Fin S.rank) (Fin T.rank) (Ov D v), m = z.map (algebraMap (Ov D v) (Fv D.host.F v))) ∧
      (∀ k : GL (Fin S.rank) (Ov D v), ∃ g : GA D S, SuppAt e S g ∧ g ∈ KsphC S ∅ ∧
        ∀ m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v), actO S T g⁻¹ 1⁻¹ (τ m) =
          τ ((((k : Matrix (Fin S.rank) (Fin S.rank) (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)) :
            Matrix (Fin S.rank) (Fin S.rank) (Fv D.host.F v)) * m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v))))  ∧
      ∀ γ : GL (Fin T.rank) (Fv D.host.F v), ∃ h : GA D T, SuppAt e T h ∧
        ∀ m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v), actO S T 1⁻¹ h⁻¹ (τ m) =
          τ (m * (γ : Matrix (Fin T.rank) (Fin T.rank) (Fv D.host.F v)) :
            Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v)) := by
  obtain ⟨v, π, hπ⟩ := GlobalTheory.SplitChart.exists_chart e he
  obtain ⟨βS, hS⟩ := GlobalTheory.SplitFrame.exists_frame e v π he hπ S
  obtain ⟨βT, hT⟩ := GlobalTheory.SplitFrame.exists_frame e v π he hπ T
  obtain ⟨c, hc0, hc⟩ := GlobalTheory.SplitHomLattice.mem_latO_iff_intM e v π he hπ S T βS βT hS hT
  obtain ⟨σ, q1, q2⟩ := exists_section (S := S) (T := T) he.1 hπ
  let A : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) →+ Matrix (Fin T.rank) (Fin S.rank) (Fv D.host.F v) :=
    AddMonoidHom.mk' (fun m => c⁻¹ • (βT.1 * mᵀ * (βS⁻¹).1)) fun a b => by
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hA : ∀ m, A m = c⁻¹ • (βT.1 * mᵀ * (βS⁻¹).1) := fun _ => rfl
  have one : ∀ V : HSp D, (mt V 1).map π = 1 := fun V => by
    rw [GlobalTheory.AdelicLatMove.mt_one, Matrix.map_one _ π.map_zero π.map_one]
  refine ⟨v, σ.comp A, fun m => q2 _, fun x hx => ⟨(c • ((βT⁻¹).1 * Matrix.map x π * βS.1))ᵀ, ?_⟩, fun m => ?_,
    fun k => ?_, fun γ => ?_⟩
  · refine chart_inj hπ (q2 _) hx ?_
    rw [AddMonoidHom.comp_apply, q1, hA, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · have e1 : c • ((βT⁻¹).1 * A m * βS.1) = mᵀ := by
      rw [hA, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [AddMonoidHom.comp_apply, hc _ (q2 _), q1, e1]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := intM_iff.1 h.transpose
      exact ⟨z, hz.symm⟩
    · rintro ⟨z, rfl⟩
      exact (intM_iff.2 ⟨z, rfl⟩).transpose
  · let k' : GL (Fin S.rank) (Fv D.host.F v) :=
      ⟨((k : Matrix _ _ (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)))ᵀ,
        (((k⁻¹ : GL _ _) : Matrix _ _ (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)))ᵀ,
        by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.transpose_one]⟩
    obtain ⟨g, hg, hρ⟩ := GlobalTheory.SplitOnto.exists_suppAt_rho_eq e v π he hπ S βS k'
    refine ⟨g, hg, (GlobalTheory.SplitHecke.Stab.mem_KsphC_iff_gInt e v π he hπ S βS hS g hg).2 (by
      rw [hρ]
      exact ⟨(intM_iff.2 ⟨_, rfl⟩).transpose, (intM_iff.2 ⟨_, rfl⟩).transpose⟩), fun m => ?_⟩
    have e1 : (βS⁻¹).1 * (mt S g).map π = k'.1 * (βS⁻¹).1 := by
      rw [← hρ, rho_val, Matrix.mul_assoc _ βS.1, Units.mul_inv, Matrix.mul_one]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, section_act hπ q1 q2, inv_one, one]
    exact congrArg σ (splitHalf_coordinate_source_matrix_identity _ _ _ _ _ m e1)
  · let γ' : GL (Fin T.rank) (Fv D.host.F v) :=
      ⟨γ.1ᵀ, (γ⁻¹).1ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
    obtain ⟨h, hh, hρ⟩ := GlobalTheory.SplitOnto.exists_suppAt_rho_eq e v π he hπ T βT γ'
    refine ⟨h⁻¹, suppAt_of (GlobalTheory.SplitScalar.off_smul_mt_inv hh), fun m => ?_⟩
    have e1 : (mt T h).map π * βT.1 = βT.1 * γ'.1 := by
      rw [← hρ, rho_val, Matrix.mul_assoc (βT⁻¹).1, ← Matrix.mul_assoc βT.1, Units.mul_inv, Matrix.one_mul]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, section_act hπ q1 q2, inv_inv, one]
    exact congrArg σ (coord_tgt _ _ _ _ _ m e1)
