-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isArithVar_comap_rename_4c187fef48aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:47.747787+00:00
-- url     : https://prove2.me/submissions/3da2c9bb-f3c8-4b54-aad4-260ca31fa5f6

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
import Theorems.hex_0b.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isMultiHomog_unit_iff_c8751ca14b80

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {ι ι' : Unit → Type*} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
    (e : (Σ k, ι k) ≃ (Σ k, ι' k)) {P : Ideal (MRing ι)} {d : ℕ} (hP : IsArithVar P d) :
    IsArithVar (P.comap (rename e.symm : MRing ι' →ₐ[ℤ] MRing ι)) d := by
  obtain ⟨hne, ⟨hprime, ⟨S, hS, hPS⟩, hrel⟩, hhor, hdim⟩ := hP
  let E : MRing ι ≃+* MRing ι' := (renameEquiv ℤ e).toRingEquiv
  have hQ : P.comap (rename e.symm : MRing ι' →ₐ[ℤ] MRing ι) = P.map E := by
    rw [← Ideal.comap_symm]
    rfl
  refine ⟨hne, ⟨?_, ⟨E '' S, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · have := hprime
    exact Ideal.comap_isPrime _ _
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := hS g hg
    have ha' : a = fun _ ↦ a () := funext fun k ↦ by cases k; rfl
    rw [ha', isMultiHomog_unit_iff] at ha
    refine ⟨fun _ ↦ a (), ?_⟩
    rw [isMultiHomog_unit_iff]
    exact ha.rename_isHomogeneous
  · rw [hQ, hPS, Ideal.map_span]
  · intro k
    cases k
    obtain ⟨i, hi⟩ := hrel ()
    rcases hp : e ⟨(), i⟩ with ⟨⟨⟩, j⟩
    refine ⟨j, fun hj ↦ hi ?_⟩
    have hs : e.symm ⟨(), j⟩ = ⟨(), i⟩ := (Equiv.symm_apply_eq e).mpr hp.symm
    rw [Ideal.mem_comap, rename_X, hs] at hj
    exact hj
  · have h : Ideal.comap (C : ℤ →+* MRing ι') (P.comap (rename e.symm : MRing ι' →ₐ[ℤ] MRing ι)) =
        Ideal.comap (C : ℤ →+* MRing ι) P := by
      ext x
      simp only [Ideal.mem_comap, rename_C]
    unfold ReciprocityTheory.ChartRestriction.G.Geo.IsHorizontal
    rw [h]
    exact hhor
  · rw [← hdim]
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv P _ E hQ)).symm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
