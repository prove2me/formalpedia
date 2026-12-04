-- Prove2me | solution 1 for Formalism.L2.SG.MassDataConc.inVolumes_of_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:11:39.262644+00:00
-- url     : https://prove2.me/submissions/d986486e-1714-4acb-985f-787666380e63

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.MassDataConc
open Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Volumes Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.MassDataConc
theorem _root_.solution (hb : AdBridge.AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
    (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X)) (A : AnIn)
    (hV : InVolumesAt X hb hK FdN FdN' u u' X0 L A) (hH : HypX X hb FdN FdN' u u') (hC : MeasCompat X)
    (hdet : (gramE X.B.I.cm.sig X.B.I.J X0).det ≠ 0) :
    (bOf X hb hK FdN FdN' u u' X0 L A).InVolumes := by
  unfold MeasCompat at hC
  obtain ⟨ψ, hψ, -, hM⟩ := hC
  unfold MeasCompatψ at hM
  obtain ⟨hu, hB⟩ := hM
  obtain ⟨⟨hT1, νH, hO, hCm⟩, hN⟩ := hu u
  obtain ⟨⟨hT1', νH', hO', hCm'⟩, hN'⟩ := hu u'
  obtain ⟨hTB, νB, hOB, hCB⟩ := hB X0 hdet
  exact hV hH ψ hψ hT1 νH hO hCm hT1' νH' hO' hCm' hTB νB hdet hOB hCB hN hN'
end Formalism.L2.SG.MassDataConc
