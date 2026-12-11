-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ActTr.term_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:00:41.780329+00:00
-- url     : https://prove2.me/submissions/cf0f60cd-dd48-4fd1-903c-7d1ccb6377a1

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ActTr
variable {Γ Γ' Y P : Type} [Group Γ] [Group Γ'] [Group Y] [Group P]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
namespace GlobalTheory.CompanionTheory.ActTr
theorem _root_.solution {f : Γ → ℂ} {G : Y → ℂ} {e : Γ →* Y} {z : Y} (x : Γ) (h : f x * G (z * e x) ≠ 0) : x ∈ tsupport f :=
  subset_tsupport _ (left_ne_zero_of_mul h)
end GlobalTheory.CompanionTheory.ActTr
