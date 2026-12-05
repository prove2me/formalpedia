-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.isOpenEmbedding_val_infiniteAdelicGL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:12.957904+00:00
-- url     : https://prove2.me/submissions/9463ce9e-1053-415d-a211-4c1a780ded9f

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_c9.hex_d7.Thm_GroundTheory_Automorphic_GJStandardL_isUnit_infiniteAdeleRing_iff
import Theorems.hex_67.hex_a9.Thm_GroundTheory_Automorphic_GJStandardL_ringInverse_eq_infInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K n)
theorem solution :
    IsOpenEmbedding (Units.val : AdelicGLn.InfiniteAdelicGL K n → Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) := by
  have hdet : Continuous fun A : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) ↦ A.det :=
    Continuous.matrix_det (continuous_id (X := Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)))
  refine ⟨Units.isEmbedding_val_mk' (f := fun A ↦ infInv A.det • A.adjugate) ?_ fun u ↦ ?_, ?_⟩
  · have h1 : ContinuousOn (fun A : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) ↦
        ((fun w ↦ (A.det w)⁻¹ : ∀ w : InfinitePlace K, w.Completion))) {A | IsUnit A} := by
      refine continuousOn_pi.2 fun w ↦ ?_
      exact ((continuous_apply (A := fun v : InfinitePlace K ↦ v.Completion) w).comp hdet).continuousOn.inv₀
        fun A hA ↦ isUnit_infiniteAdeleRing_iff.1 ((Matrix.isUnit_iff_isUnit_det A).1 hA) w
    have h2 : Continuous fun A : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) ↦ A.adjugate :=
      Continuous.matrix_adjugate (continuous_id (X := Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)))
    exact ContinuousOn.smul (M := InfiniteAdeleRing K) h1 h2.continuousOn
  · have hu : IsUnit (u : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
    show infInv (u : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).det •
      (u : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).adjugate = ↑u⁻¹
    rw [Matrix.coe_units_inv, Matrix.inv_def, ringInverse_eq_infInv hu]
  · have : Set.range (Units.val : AdelicGLn.InfiniteAdelicGL K n → Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) =
        ⋂ w : InfinitePlace K, (fun A : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) ↦ A.det w) ⁻¹' {0}ᶜ := by
      ext A
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, rfl⟩
        exact isUnit_infiniteAdeleRing_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit)
      · intro h
        exact ⟨((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_infiniteAdeleRing_iff.2 h)).unit, rfl⟩
    rw [this]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_compl_singleton.preimage ((continuous_apply w).comp hdet)
