-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_specAll_pivotMinor_c91c9c018f7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:51.564708+00:00
-- url     : https://prove2.me/submissions/1e7498df-7158-4576-ba88-fb35cefd6906

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Theorems.hex_ca.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivotMinor_map_aa046277a7e1
import Theorems.hex_7a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatPol_eq_1daa0f85e307
import Theorems.hex_6d.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_embed_algebraMap_f4b66c28c3e1
import Theorems.hex_d1.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagPivotAlgIndep_spec_pivotMinor_77a5abbbeb58


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) (a : Fin (n - 1)) (b : Fin n)
    (hab : (a : ℕ) ≤ b) :
    aeval (specAll F Ψ n) (pivotMinor (genMatPol F Ψ n τ) a b) =
      algebraMap (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n) (X (τ, Fin.castLE (Nat.sub_le n 1) a, b)) := by
  rw [genMatPol_eq, pivotMinor_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  have e : specAll F Ψ n ∘ (fun p : Fin n × Fin n => (τ, p)) = fun p => embed F Ψ n τ (FlagPivotAlgIndep.spec F n p) :=
    rfl
  rw [e, ← comp_aeval_apply, FlagPivotAlgIndep.spec_pivotMinor F n a b hab]
  rw [FlagPivotAlgIndep.genFrac, embed_algebraMap, rename_X]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
