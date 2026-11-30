-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_mem_secM_oneBlockPt_iff_e672775702c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:41.7133+00:00
-- url     : https://prove2.me/submissions/d9cc4093-c714-46d5-8145-4a0d4a2f4a71

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
import Theorems.hex_0b.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isMultiHomog_unit_iff_c8751ca14b80
import Theorems.hex_98.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_eval__oneBlockPt_7e9a598523fe
import Theorems.hex_de.hex_60.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_isHomogeneous_6bf20ce0fe16
import Theorems.hex_7d.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_oneBlockLin_monomial_9b780c1cee3c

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
variable {K : Type} [Field K] {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (i : ℕ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution [NumberField K] (N : ℕ) (hN : 1 ≤ N) (s : FractionRing (MvPolynomial (Fin i) K)) :
    s ∈ secM (oneBlockPt om i) (fun _ ↦ N) ↔
      ∃ F : MvPolynomial (Fin (i + 1)) (𝓞 K), F.IsHomogeneous N ∧
        s = eval₂ ((algebraMap K (FractionRing (MvPolynomial (Fin i) K))).comp
          (algebraMap (𝓞 K) K)) (affGen K i) F := by
  have hev : ∀ F : MvPolynomial (Fin (i + 1)) (𝓞 K),
      eval₂ ((algebraMap K (FractionRing (MvPolynomial (Fin i) K))).comp (algebraMap (𝓞 K) K))
        (affGen K i) F = affEval i F := fun _ ↦ rfl
  simp only [hev]
  rw [secM, Submodule.mem_toAddSubgroup]
  constructor
  · intro hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [isMultiHomog_unit_iff] at hg
      refine ⟨oneBlockLin om i g, oneBlockLin_isHomogeneous om i hg, ?_⟩
      exact eval₂_oneBlockPt om i g
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, (map_zero (affEval i)).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨F, hF, rfl⟩ := hx
      obtain ⟨G, hG, rfl⟩ := hy
      exact ⟨F + G, hF.add hG, (map_add (affEval i) F G).symm⟩
    | smul n x _ hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      refine ⟨n • F, ?_, (map_zsmul (affEval i) n F).symm⟩
      rw [zsmul_eq_mul, ← map_intCast (C : 𝓞 K →+* MvPolynomial (Fin (i + 1)) (𝓞 K)) n]
      simpa using hF.C_mul (n : 𝓞 K)
  · rintro ⟨F, hF, rfl⟩
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hdeg : α.degree = N := by
      have h := hF (mem_support_iff.mp hα)
      rw [← h, Finsupp.degree_eq_weight_one]
      rfl
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp at hdeg
      omega
    obtain ⟨g, hg, hgα⟩ := exists_oneBlockLin_monomial om i α hα0 (coeff α F)
    rw [hdeg] at hg
    refine Submodule.subset_span ⟨g, (isMultiHomog_unit_iff g N).mpr hg, ?_⟩
    rw [← hgα]
    exact eval₂_oneBlockPt om i g
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
