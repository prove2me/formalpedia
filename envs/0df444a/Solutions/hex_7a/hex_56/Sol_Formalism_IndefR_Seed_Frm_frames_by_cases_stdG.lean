-- Prove2me | solution 1 for Formalism.IndefR.Seed.Frm.frames_by_cases_stdG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:03.594478+00:00
-- url     : https://prove2.me/submissions/161bf513-f3f5-4003-8d1e-7c49ac20c07d

import Definitions.hex_48.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FrmCase
import Definitions.hex_03.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistGOfFramesExist
import Theorems.hex_43.hex_26.Thm_Formalism_IndefR_Seed_FrmP_isSDFrame_std
import Theorems.hex_4d.hex_e4.Thm_Formalism_IndefR_Seed_FrmP_sdFramesExist_of_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Seed.Frm
theorem _root_.solution (hY : ∀ j, FrmC.StdLat (D.sp.Y j)) (hX : FrmC.StdLat D.sp.X')
    (hV : ∀ j, FrmC.StdLat (D.sp.V j)) (hW : ∀ j, FrmC.StdLat (D.sp.W j)) (Pg : Finset (Pl D.host.E)) :
    ∃ (ΛY : ∀ j, Submodule (𝓞 D.host.E) (Fin (Yc D j).rank → D.host.E))
      (ΛW : ∀ i, Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E))
      (βY : ∀ j, GL (Fin (Yc D j).rank) (EAf D)) (βW : ∀ i, GL (Fin (Wc D i).rank) (EAf D)),
      SDFrames ΛY (FrmP.coordL D.sp.X') (fun i => FrmP.coordL (Vc D i)) ΛW βY 1 (fun _ => 1) βW ∧
        (FramesExistG D Pg → NormalClausesG Pg βY βW) := by
  classical
  have hXs : IsSDFrame D.sp.X' 1 (FrmP.coordL D.sp.X') 1 := FrmP.isSDFrame_std D.sp.X' hX 1
  have hVs : ∀ i, IsSDFrame (Vc D i) 1 (FrmP.coordL (Vc D i)) 1 := fun i => FrmP.isSDFrame_std (Vc D i) (hV _) 1
  by_cases hG : FramesExistG D Pg
  · obtain ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, ⟨h1, -, -, h4⟩, hN⟩ := hG
    exact ⟨ΛY, ΛW, βY, βW, ⟨h1, hXs, hVs, h4⟩, fun _ => hN⟩
  · obtain ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, ⟨h1, -, -, h4⟩⟩ := FrmP.sdFramesExist_of_std hY hX hV hW
    exact ⟨ΛY, ΛW, βY, βW, ⟨h1, hXs, hVs, h4⟩, fun h => absurd h hG⟩
end Formalism.IndefR.Seed.Frm
