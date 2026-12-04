-- Prove2me | solution 1 for Formalism.L2.SG.FamDefs.orbitFamilyIdentity_at_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:33:37.017586+00:00
-- url     : https://prove2.me/submissions/5d238888-c82f-425e-acd4-dc311186974b

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
variable {Y u u'}
namespace Formalism.L2.SG.FamDefs
theorem _root_.solution {Cl Nu : Type} {TS : Set (TauC Y u u')} {cls : TauC Y u u' → Cl} {nml : TauC Y u u' → Nu}
    {γ : PN.Pts D.host.E D.R.rS} {Fm : LocFam (zOf Y) Cl Nu} (hT : FamTie TS cls nml γ Fm)
    (h : ∃ v, OrbitFamilyIdentityAt Fm v) : OrbitFamilyIdentityAt Fm Fm.V0 := by

  obtain ⟨_, _, _, _, _, _, hV, _⟩ := hT
  rw [hV, dif_pos h]
  exact h.choose_spec
end Formalism.L2.SG.FamDefs
