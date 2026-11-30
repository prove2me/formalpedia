-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_oneBlockLin_monomial_9b780c1cee3c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:43:55.592697+00:00
-- url     : https://prove2.me/submissions/9c9f8b8a-1773-4278-91f4-91350eafed6f

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
import Theorems.hex_ab.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_linForm_isHomogeneous_b09881792a02
import Theorems.hex_eb.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_linForm_fa00be0a6a1b
import Theorems.hex_4f.hex_55.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powForm_isHomogeneous_5195fecc87e8
import Theorems.hex_2c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_powForm_3c42d0baee9c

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
theorem _root_.solution (α : Fin (i + 1) →₀ ℕ) (hα : α ≠ 0) (c : 𝓞 K) :
    ∃ g, g.IsHomogeneous α.degree ∧ oneBlockLin om i g = monomial α c := by
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Finsupp.ext h)
  have hle : Finsupp.single j 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have hsplit : α = Finsupp.single j 1 + (α - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  refine ⟨linForm om i c j * powForm om i (α - Finsupp.single j 1), ?_, ?_⟩
  · have h := (linForm_isHomogeneous om i c j).mul (powForm_isHomogeneous om i (α - Finsupp.single j 1))
    convert h using 1
    conv_lhs => rw [hsplit]
    rw [map_add, Finsupp.degree_single]
  · rw [map_mul, oneBlockLin_linForm, oneBlockLin_powForm, C_mul_X_eq_monomial, monomial_mul, mul_one,
      ← hsplit]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
