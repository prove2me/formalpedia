-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.iso_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:08:26.983617+00:00
-- url     : https://prove2.me/submissions/50b7e7c4-af2e-4700-aad9-b72d74f375fa

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
open GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {L : Type} [Field L] {c : L →+* L} {m : ℕ}
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {A N : Matrix ι ι L} (h : Iso c A A N) :
    Iso c (A.submatrix e e) (A.submatrix e e) (N.submatrix e e) := by
  unfold Iso at *
  change Nᵀ.submatrix e e * _ * (N.map c).submatrix e e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]
end PositivityTheory.ThKH.Iwas
