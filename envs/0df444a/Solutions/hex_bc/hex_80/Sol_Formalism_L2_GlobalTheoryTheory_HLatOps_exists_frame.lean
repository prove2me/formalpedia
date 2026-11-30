-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:35.349102+00:00
-- url     : https://prove2.me/submissions/2d025ddd-f711-4e45-9ca5-b99bbfe59d02

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
open scoped MatrixOrder
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    ∃ B : Matrix ι ι ℂ, IsUnit B.det ∧ B.conjTranspose * B = G := by
  have hex : ∃ B : Matrix ι ι ℂ, G = B.conjTranspose * B := by
    first
    | exact Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hG.posSemidef
    | (obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hG.posSemidef
       exact ⟨B, hB⟩)
    | (have h0 : (0 : Matrix ι ι ℂ) ≤ G := Matrix.nonneg_iff_posSemidef.2 hG.posSemidef
       refine ⟨CFC.sqrt G, ?_⟩
       have hs : (CFC.sqrt G).conjTranspose = CFC.sqrt G := (CFC.sqrt_nonneg G).isSelfAdjoint
       rw [hs]
       exact (CFC.sqrt_mul_sqrt_self G h0).symm)
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, ?_, hB.symm⟩
  have hdet : G.det ≠ 0 := by
    first
    | exact hG.det_pos.ne'
    | exact hG.det_ne_zero
    | exact (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit |>.ne_zero
  rw [isUnit_iff_ne_zero]
  intro h0
  apply hdet
  rw [hB, Matrix.det_mul, h0, mul_zero]
end Formalism.L2.GlobalTheoryTheory.HLatOps
