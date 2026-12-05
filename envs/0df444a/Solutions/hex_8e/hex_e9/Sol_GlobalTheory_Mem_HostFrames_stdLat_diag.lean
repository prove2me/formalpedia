-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.stdLat_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:31.765238+00:00
-- url     : https://prove2.me/submissions/9e8a9ed8-8b76-4c00-8d4d-85171cfdeb19

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Theorems.hex_11.hex_6d.Thm_GlobalTheory_Mem_HostFrames_stdLat_of_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : D7} (hd : DiagSpaces D.sp) :
    (∀ j, Formalism.IndefR.Seed.FrmC.StdLat (D.sp.Y j) ∧ Formalism.IndefR.Seed.FrmC.StdLat (D.sp.V j) ∧
      (1 ≤ j → j ≤ D.R.m → Formalism.IndefR.Seed.FrmC.StdLat (D.sp.W j))) ∧ Formalism.IndefR.Seed.FrmC.StdLat D.sp.X' := by
  obtain ⟨hs, -, hX, hY, hW, hV⟩ := hd
  exact ⟨fun j => ⟨stdLat_of_eq _ hs _ _ _ _ (hY j), stdLat_of_eq _ hs _ _ _ _ (hV j),
    fun a b => stdLat_of_eq _ hs _ _ _ _ (hW j a b)⟩, stdLat_of_eq _ hs _ _ _ _ hX⟩
