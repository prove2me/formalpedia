-- Prove2me | solution 1 for UpperTheory.Cb.RestrictionCovers.nat_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:08:37.462595+00:00
-- url     : https://prove2.me/submissions/61fc1a53-af6e-4559-8b82-a02a136899b5

import Mathlib
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
import Definitions.hex_84.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CechLevelIsoSigmaIntersectionsOfCoprod
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UpperTheory UpperTheory.Cb UpperTheory.Cb.RestrictionCovers
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev
namespace UpperTheory.Cb.RestrictionCovers
theorem _root_.solution {Y X : Scheme.{0}} (g : Y ⟶ X) (O : X.Opens) {ι : Type} (V : ι → X.Opens)
    (hV : ∀ j, V j ≤ O) (n : ℕ)
    (hW : ∀ (j : Fin (n + 1) → ι) x, x ∈ (⨅ k, V (j k)) ↔ ∀ k, x ∈ V (j k))
    (hW' : ∀ (j : Fin (n + 1) → ι) x, x ∈ g ⁻¹ᵁ (⨅ k, V (j k)) ↔ ∀ k, x ∈ g ⁻¹ᵁ V (j k)) :
    Limits.Sigma.desc (cmp (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j)) _ hW') ≫
        wpMap (sqS g O V hV) n =
      Limits.Sigma.map (fun j : Fin (n + 1) → ι => g ∣_ (⨅ k, V (j k))) ≫
        Limits.Sigma.desc (cmp O V hV _ hW) := by
  apply Sigma.hom_ext
  intro j
  simp only [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
  apply WidePullback.hom_ext
  · intro k
    simp only [wpMap, sqS, Category.assoc, WidePullback.lift_π, Arrow.homMk_left]
    rw [← Category.assoc, cmp_π, cmp_π, Category.assoc, Sigma.ι_map, ← Category.assoc,
      ← Category.assoc]
    congr 1
    rw [← cancel_mono (V (j k)).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
  · simp only [wpMap, sqS, Category.assoc, WidePullback.lift_base, Arrow.homMk_right]
    rw [← Category.assoc, cmp_base, cmp_base, ← cancel_mono O.ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
end UpperTheory.Cb.RestrictionCovers
