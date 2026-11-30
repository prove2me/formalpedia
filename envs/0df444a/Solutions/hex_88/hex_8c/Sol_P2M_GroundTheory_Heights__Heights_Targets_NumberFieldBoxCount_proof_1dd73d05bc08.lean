-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_proof_1dd73d05bc08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:46:06.149582+00:00
-- url     : https://prove2.me/submissions/b03c883c-d3c2-4b6c-836a-1d718bd3178a

import Mathlib
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
import Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_1a.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNumberFieldBoxCount
import Theorems.hex_f5.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_inf_full_f2d0bb5e4af6
import Theorems.hex_42.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_fg_of_le_91fc7dd1e851
import Theorems.hex_42.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_card_eq_e3680e6d1a56
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_relIndex_latticeImage_f7466f34a664

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount
open scoped Classical
namespace GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount
theorem _root_.solution (h1 : LatticeImageZLattice.Statement) (h2 : CovolumeRelIndex.Statement)
    (h4 : EmbeddingSumPlaces.Statement) (h5 : MixedBoxCount.Statement) : NumberFieldBoxCount.Statement := by
  intro F _ _ B hB hBf
  obtain ⟨_, _⟩ := h1 F B hB hBf
  refine ⟨Module.finrank ℚ F * Real.log 2 + Real.log (ZLattice.covolume (latticeImage F B)) -
    Real.log (convexBodyLTFactor F : ℝ), ?_⟩
  intro L hL hLf ρ hρ hρc
  obtain ⟨_, _⟩ := h1 F L hL hLf
  obtain ⟨_, _⟩ := h1 F (L ⊓ B) (fg_of_le hL inf_le_left) (inf_full hLf hBf)
  have mono : ∀ {H K : AddSubgroup F}, H ≤ K → latticeImage F H ≤ latticeImage F K := by
    intro H K hHK
    refine (Submodule.toAddSubgroup_le _ _).1 ?_
    simp only [latticeImage, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact AddSubgroup.map_mono hHK
  have cL := h2 _ volume (latticeImage F (L ⊓ B)) (latticeImage F L) (mono inf_le_left)
  have cB := h2 _ volume (latticeImage F (L ⊓ B)) (latticeImage F B) (mono inf_le_right)
  rw [relIndex_latticeImage, AddSubgroup.inf_relIndex_left] at cL
  rw [relIndex_latticeImage, AddSubgroup.inf_relIndex_right] at cB
  have p0 := ZLattice.covolume_pos (latticeImage F (L ⊓ B)) volume
  have pL := ZLattice.covolume_pos (latticeImage F L) volume
  have pB := ZLattice.covolume_pos (latticeImage F B) volume
  have r1 : (0 : ℝ) < B.relIndex L := by
    by_contra hc; have hc' := not_lt.1 hc; nlinarith
  have r2 : (0 : ℝ) < L.relIndex B := by
    by_contra hc; have hc' := not_lt.1 hc; nlinarith
  have hgen : genIndex L B = ZLattice.covolume (latticeImage F B) / ZLattice.covolume (latticeImage F L) := by
    rw [genIndex, div_eq_div_iff r2.ne' pL.ne']
    linarith
  obtain ⟨-, hcount⟩ := h5 F (latticeImage F L) (fun w => ρ w.embedding) (fun w => hρ _)
  have hsum := h4 F (fun σ => Real.log (ρ σ)) (fun σ => by simp only [hρc])
  rw [card_eq ρ hρc L, hsum, hgen, Real.log_div pB.ne' pL.ne']
  linarith
end GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount
