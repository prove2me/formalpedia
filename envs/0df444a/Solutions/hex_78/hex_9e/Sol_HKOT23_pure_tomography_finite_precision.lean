-- Prove2me | solution 1 for HKOT23.pure_tomography_finite_precision
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:19:17.498325+00:00
-- url     : https://prove2.me/submissions/48d35649-85d4-49e1-a376-59a03d80b146
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery

import Theorems.hex_97.hex_cd.Thm_HKOT23_finite_tomography_matrix_and_decoder
import Theorems.hex_d9.hex_1a.Thm_HKOT23_finite_precision_power_column_fidelity
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace
open HKOT23

/-- The finite-precision interface needed by KNdW26. Its classical bound is
poly(d,1/τ); the printed accuracy-independent classical bound in C.1 is a
separate formalization target. No proof of this declaration is asserted. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ m : ℕ, ∃ P : PureTomography b m,
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤
          C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤
          C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        ∀ u : EuclideanSpace ℂ (QAlgorithms.Qubits b), ‖u‖=1 →
          1-((2:ℝ)^b)⁻¹^100 ≤ P.success u τ := by


  classical
  obtain ⟨C,hC,k,hCkt⟩ := finite_tomography_matrix_and_decoder
  refine ⟨C,hC,k,?_⟩
  intro b hb τ hτ hτ'
  obtain ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hwidth,hengine⟩ := hCkt b hb τ hτ hτ'
  let d := 2^b
  let F : EuclideanSpace ℂ (Qubits b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
  obtain ⟨kpow,A,jmax,valid,hpow,hdecode,hmass⟩ := hengine
  refine ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hwidth,?_⟩
  intro u hu
  let Z := Qubits (P.seedBits+m*b+P.workspace)
  have hgood (z : Z)
      (hz : valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000) :
      ‖P.estimate z‖=1 ∧ 1-τ ≤ ‖inner ℂ u (P.estimate z)‖ := by
    obtain ⟨hself,hmax,hround⟩ := hdecode z hz.1
    have huF : ‖F u‖ = 1 := (F.norm_map u).trans hu
    have hd : 1 ≤ d := Nat.two_pow_pos b
    have h := finite_precision_power_column_fidelity hd (A z) hself (F u) huF τ hτ hτ'
      kpow hpow hz.2 (jmax z) hmax (F (P.rawEstimate z)) hround
    have he : F (P.estimate z) = NormedSpace.normalize (F (P.rawEstimate z)) := by
      unfold HKOT23.PureTomography.estimate NormedSpace.normalize
      rw [map_smul,F.norm_map]
      rfl
    rw [← he,F.norm_map,F.inner_map_map] at h
    exact h
  refine (hmass u hu).trans ?_
  unfold HKOT23.PureTomography.success HKOT23.PureTomography.probability
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _))
  apply Finset.sum_le_sum
  intro z _
  by_cases h : valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000
  · rw [if_pos h,if_pos (hgood z h)]
  · rw [if_neg h]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

