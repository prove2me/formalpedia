-- Prove2me | solution 1 for GlobalTheory.SiegelTransposeInverse.keepsDiag_and_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:49:11.042195+00:00
-- url     : https://prove2.me/submissions/40e7ec46-beb4-4f79-b252-9c9bc11816ec

import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLEpsPairMem
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelParabolicConjInvTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SiegelTransposeInverse
open GlobalTheory.Doubling
theorem solution {A n ι : Type} [CommRing A] [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (e : n ⊕ n ≃ ι) (c : A →+* A) {G t : Matrix n n A} (hG : IsUnit G.det) {Y : Matrix ι ι A}
    (hY : ∀ u, Y *ᵥ pairVec e u u = pairVec e ((G⁻¹ * t.map c * G) *ᵥ u) ((G⁻¹ * t.map c * G) *ᵥ u)) :
    KeepsDiag e Y ∧ (leviMat e Y).det = c t.det := by
  set M := G⁻¹ * t.map c * G with hM
  have key : ∀ u : n → A,
      ((Y.submatrix e e).toBlocks₁₁ + (Y.submatrix e e).toBlocks₁₂) *ᵥ u = M *ᵥ u ∧
      ((Y.submatrix e e).toBlocks₂₁ + (Y.submatrix e e).toBlocks₂₂) *ᵥ u = M *ᵥ u := by
    intro u
    have h := hY u
    rw [mulVec_pairVec] at h
    refine ⟨?_, ?_⟩
    · funext i
      have := congrFun h (e (.inl i))
      simp only [pairVec_inl] at this
      rw [Matrix.add_mulVec]; exact this
    · funext i
      have := congrFun h (e (.inr i))
      simp only [pairVec_inr] at this
      rw [Matrix.add_mulVec]; exact this
  have hL : leviMat e Y = M := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [leviMat]; exact (key _).1
  have hR : (Y.submatrix e e).toBlocks₂₁ + (Y.submatrix e e).toBlocks₂₂ = M :=
    Matrix.ext_of_mulVec_single fun j => (key _).2
  refine ⟨?_, ?_⟩
  · show _ = _
    rw [hR, hL]
  · rw [hL, hM, Matrix.det_mul, Matrix.det_mul, RingHom.map_det]
    have h1 : (G⁻¹).det * G.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hG, Matrix.det_one]
    simp only [RingHom.mapMatrix_apply]
    calc (G⁻¹).det * (t.map c).det * G.det = ((G⁻¹).det * G.det) * (t.map c).det := by ring
      _ = _ := by rw [h1, one_mul]
