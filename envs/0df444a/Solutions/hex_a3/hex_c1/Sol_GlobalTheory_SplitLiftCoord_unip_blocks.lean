-- Prove2me | solution 1 for GlobalTheory.SplitLiftCoord.unip_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:53:17.320958+00:00
-- url     : https://prove2.me/submissions/3e46b672-6259-4d92-b4e7-31831c27a014

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.SplitLiftCoord
open Matrix
open GlobalTheory.SmGL GlobalTheory.IndLineGL
variable {k : Type} [Field k]
namespace GlobalTheory.SplitLiftCoord
theorem _root_.solution {n m : ℕ} {e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n} {u : GL (Fin n) k}
    (hu : u ∈ unipRad k e) :
    u.val.submatrix ((threeBlockSumEquiv m).trans e) ((threeBlockSumEquiv m).trans e) =
      fromBlocks 1 (of fun i j => u.val ((threeBlockSumEquiv m).trans e (Sum.inl i)) ((threeBlockSumEquiv m).trans e (Sum.inr j))) 0
        (fromBlocks 1 (of fun i j => u.val ((threeBlockSumEquiv m).trans e (Sum.inr (Sum.inl i)))
          ((threeBlockSumEquiv m).trans e (Sum.inr (Sum.inr j)))) 0 1) := by
  obtain ⟨h1, h2⟩ := mem_unipRad.1 hu
  have h3 := mem_parab_iff.1 h1
  ext (i | i | i) (j | j | j) <;> rw [submatrix_apply]
  · exact h2 0 i j
  · rfl
  · rfl
  · exact h3 1 0 i j (by decide)
  · exact h2 1 i j
  · rfl
  · exact h3 2 0 i j (by decide)
  · exact h3 2 1 i j (by decide)
  · exact h2 2 i j
end GlobalTheory.SplitLiftCoord
