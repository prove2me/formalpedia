-- Prove2me | solution 1 for GlobalTheory.Mem.Top.nonempty_objects_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:03.173115+00:00
-- url     : https://prove2.me/submissions/e3c23c01-75a2-4821-9637-1f3cd367eb0d

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
namespace GlobalTheory.Mem.Top
theorem _root_.solution (D : D7) : Nonempty (Obj2 D) ↔
    Nonempty (ThetaX D) ∧ Nonempty (ErrX D) ∧ Nonempty (NChoice D) ∧ Nonempty (ThData D) ∧
      Nonempty (LevelData D) ∧ Nonempty (DivX D) ∧ (∃ P : BaseLevelRowSide D, Nonempty (AmbForm D P.s)) ∧
      Nonempty (AmbForm D (RowSide.sharp D)) ∧
      Nonempty (letI := D.host.cmStar; GlobalTheoryTheory.GenusMassVolumes.GaugeFam D.host.F D.host.E D.sp.cm.sig) ∧
      ∃ (gatT : GatTies D) (cmp : LatCmp D) (tw : TwForms D) (Gy : G.LatInst D),
        Nonempty (∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
          haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
          LocalToGlobal₂ D gatT cmp tw u w h (Gy.Ch u w h)) :=
  ⟨fun ⟨O⟩ => ⟨⟨O.th⟩, ⟨O.errX⟩, ⟨O.nch⟩, ⟨O.xd⟩, ⟨O.lev⟩, ⟨O.X⟩, ⟨O.p0, ⟨O.amb0⟩⟩, ⟨O.amb⟩, ⟨O.gauge⟩,
      O.gatT, O.cmp, O.tw, O.Gy, ⟨O.ker⟩⟩,
    fun ⟨⟨th⟩, ⟨e⟩, ⟨n⟩, ⟨xd⟩, ⟨a⟩, ⟨b⟩, ⟨c, ⟨c0⟩⟩, ⟨d⟩, ⟨g⟩, gt, cm, tw, Gy, ⟨k⟩⟩ =>
      ⟨⟨gt, th, cm, tw, Gy, e, n, xd, a, b, c, k, d, c0, g⟩⟩⟩
end GlobalTheory.Mem.Top
