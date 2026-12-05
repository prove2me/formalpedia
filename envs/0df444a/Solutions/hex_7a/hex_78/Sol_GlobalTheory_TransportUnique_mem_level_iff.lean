-- Prove2me | solution 1 for GlobalTheory.TransportUnique.mem_level_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:42:14.056254+00:00
-- url     : https://prove2.me/submissions/567527a4-a678-49f9-996b-5a9e3e8d2f7a

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryTransportUniqueModStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.TransportUnique
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (W : HSp D) (L : Lat W) (k : GL (Fin W.rank) (EAf D)) :
    k ∈ Formalism.UG.levelAfL D.sp.cm.sig W.gram L ↔
      Formalism.UG.cT (cjA D) k.val * W.gram.map (inc D) * k.val = W.gram.map (inc D) ∧
        ∀ a, a ∈ hat L ↔ k.val *ᵥ a ∈ hat L := by
  exact Iff.rfl
