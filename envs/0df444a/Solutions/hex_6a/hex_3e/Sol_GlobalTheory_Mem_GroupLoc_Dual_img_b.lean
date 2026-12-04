-- Prove2me | solution 1 for GlobalTheory.Mem.GroupLoc.Dual.img_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:52.652708+00:00
-- url     : https://prove2.me/submissions/5ebdd866-9f49-4f74-813e-e58cfe565f6d

import Mathlib
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjIdempotentSubOneMemPlaceIdeal
import Definitions.hex_ab.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormMiddleSymmetricFrameNotOneAt
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianE0SymmetricFrame
import Definitions.hex_ed.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipotentDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_47.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_06.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianZ0SymmetricFrame
import Definitions.hex_4b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InModIffForallPlaceMemSpanModulo
import Definitions.hex_ea.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConj
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_Mem_GroupLoc_Dual_fl_e
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_Mem_GroupLoc_Dual_fl_b
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GroupLoc GlobalTheory.Mem.GroupLoc.Dual
open GlobalTheory.SeeConjRead (flagV)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ k n : ℕ}
namespace GlobalTheory.Mem.GroupLoc.Dual
theorem _root_.solution (hn : n = 2 * ρ + k + 1) (e f : Fin ρ → M) (b : Fin k → M) (z : M) {m : ℕ} (hm : m ≤ k) :
    Set.range e ∪ b '' {a | a.1 < m} = flagV ρ k n e f b z '' {j | j.1 < ρ + m} := by
  ext x
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
    · have := a.2
      exact ⟨⟨a.1, by omega⟩, show a.1 < ρ + m by omega, fl_e e f b z _ a rfl⟩
    · have ha' : a.1 < m := ha
      exact ⟨⟨ρ + a.1, by omega⟩, show ρ + a.1 < ρ + m by omega, fl_b e f b z _ a rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : j.1 < ρ + m := hj
    by_cases h : j.1 < ρ
    · exact Or.inl ⟨⟨j.1, h⟩, (fl_e e f b z _ _ rfl).symm⟩
    · exact Or.inr ⟨⟨j.1 - ρ, by omega⟩, show j.1 - ρ < m by omega,
        (fl_b e f b z _ _ (show j.1 = ρ + (j.1 - ρ) by omega)).symm⟩
end GlobalTheory.Mem.GroupLoc.Dual
