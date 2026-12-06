-- Prove2me | solution 1 for GlobalTheory.StabCnt.s_adapt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:00.886772+00:00
-- url     : https://prove2.me/submissions/0bb8c0df-9cd9-4707-8271-987e6b4baa66

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryOfFixingBothFrames
import Definitions.hex_83.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerDatumStableIffIdentificationsCompatibleStatement
import Definitions.hex_08.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerDatumStabiliserFromAdaptedPairStatement
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardStabilizerInnerDatumRowDoubleCoset
import Theorems.hex_58.hex_27.Thm_GlobalTheory_StabCnt_adapt_inv
import Theorems.hex_5f.hex_8d.Thm_GlobalTheory_StabCnt_adapt_mapLF
import Theorems.hex_5e.hex_6d.Thm_GlobalTheory_StabCnt_adapt_mul
import Theorems.hex_b6.hex_d1.Thm_GlobalTheory_StabCnt_adapt_nrat
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_StabCnt_nrat_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StabCnt
open Formalism.L2.SG.Pf
variable {D : D7} {T T' : D.host.E}
variable {F0 F : LFlag (VS D) D.R.rS T} {F0' F' : LFlag (VS D) D.R.rS T'} {γ g : GV D}
theorem solution (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hg : Adapt g F0 F) (hg' : Adapt g (mapLF γ F0') F')
    {b₁ b₂ n n' : GV D} (hb1 : Adapt b₁ F0 F0) (hb2 : Adapt b₂ F0' F0') (hn : n ∈ NRat F0) (hn' : n' ∈ NRat F0')
    (he : b₁ * γ * b₂⁻¹ = n * γ * n') :
    Adapt (g * n⁻¹ * b₁ * g⁻¹) F F ∧ Adapt (g * n⁻¹ * b₁ * g⁻¹) F' F' ∧
      g * n⁻¹ * b₁ * g⁻¹ = (g * γ) * (n' * b₂) * (g * γ)⁻¹ := by
  have e1 : n⁻¹ * b₁ = γ * n' * b₂ * γ⁻¹ := by
    calc n⁻¹ * b₁ = n⁻¹ * (b₁ * γ * b₂⁻¹) * b₂ * γ⁻¹ := by group
      _ = n⁻¹ * (n * γ * n') * b₂ * γ⁻¹ := by rw [he]
      _ = γ * n' * b₂ * γ⁻¹ := by group
  have hseq : g * n⁻¹ * b₁ * g⁻¹ = (g * γ) * (n' * b₂) * (g * γ)⁻¹ := by
    calc g * n⁻¹ * b₁ * g⁻¹ = g * (n⁻¹ * b₁) * g⁻¹ := by group
      _ = g * (γ * n' * b₂ * γ⁻¹) * g⁻¹ := by rw [e1]
      _ = (g * γ) * (n' * b₂) * (g * γ)⁻¹ := by group
  have hG : Adapt (g * γ) F0' F' := adapt_mul (adapt_mapLF hγ) hg'
  refine ⟨adapt_mul (adapt_inv hg) (adapt_mul hb1 (adapt_mul (adapt_nrat (nrat_inv hn)) hg)), ?_, hseq⟩
  rw [hseq]
  exact adapt_mul (adapt_inv hG) (adapt_mul (adapt_mul hb2 (adapt_nrat hn')) hG)
