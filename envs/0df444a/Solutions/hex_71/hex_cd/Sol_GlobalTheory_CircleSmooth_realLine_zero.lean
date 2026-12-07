-- Prove2me | solution 1 for GlobalTheory.CircleSmooth.realLine_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:39:14.688487+00:00
-- url     : https://prove2.me/submissions/16314dae-6d8b-4ae0-a155-1cdaf6824207

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicDerivative
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixOneParameterGroupEqExpOfContinuous
import Definitions.hex_b4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdOfFnEqSingle
import Definitions.hex_b2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicBall
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_AdelicU_continuous_embArch
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_d7.hex_7b.Thm_GlobalTheory_Orb_isEmbedding_archMat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.CircleDop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem continuous_exp_smul {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    Continuous fun t : ℝ => NormedSpace.exp (t • Z) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
end GlobalTheory.CircleDop
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.CircleDop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem exp_smul_add {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • Z) = NormedSpace.exp (s • Z) * NormedSpace.exp (t • Z) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Z).smul_left s).smul_right t)
end GlobalTheory.CircleDop
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.CircleDop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem realLine_hom (h : IsCMExt F E σ) {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) :
    (∀ s t, γ (s + t) = γ s * γ t) ∧ Continuous γ := by
  obtain ⟨w, τ, Z, -, hy⟩ := hγ
  choose y hy1 hy2 using hy
  have inj : ∀ a b : GArch σ J w, GlobalTheory.Orb.archMat σ J τ a = GlobalTheory.Orb.archMat σ J τ b → a = b := fun a b e => by
    rw [GlobalTheory.Orb.archMat_eq_archEquiv J h, GlobalTheory.Orb.archMat_eq_archEquiv J h] at e
    exact (archEquiv J h τ).injective (Subtype.ext (Units.ext e))
  have hyadd : ∀ s t, y (s + t) = y s * y t := fun s t =>
    inj _ _ (by rw [map_mul, hy2, hy2, hy2, exp_smul_add])
  refine ⟨fun s t => by rw [hy1, hy1, hy1, hyadd, map_mul], ?_⟩
  have hyc : Continuous y := (GlobalTheory.Orb.isEmbedding_archMat _ h τ).continuous_iff.2 (by
    change Continuous fun t => fun i j => GlobalTheory.Orb.archMat σ J τ (y t) i j
    simp only [hy2]
    exact continuous_pi fun i => continuous_pi fun j => (continuous_exp_smul Z).matrix_elem i j)
  rw [show γ = fun t => embArch σ J w (y t) from funext hy1]
  exact (continuous_embArch σ J w).comp hyc
end GlobalTheory.CircleDop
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
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CircleSmooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
open GlobalTheory.Orb (archMat)
open GlobalTheory.UAut (IsSm)
theorem solution (h : IsCMExt F E σ) {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) : γ 0 = 1 := by
  have := (GlobalTheory.CircleDop.realLine_hom h hγ).1 0 0
  rw [add_zero] at this
  exact mul_eq_left.1 this.symm
