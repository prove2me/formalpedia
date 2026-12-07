-- Prove2me | solution 2 for Formalism.MainNotions.N.KHf.smulLL_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:08.259565+00:00
-- url     : https://prove2.me/submissions/994f7c04-2da0-42b2-a337-922592c7af49

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] (e : FractionRing O ≃+* LL)
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
theorem solution (c : LL) (v : TrV e V) : c • v = (e.symm c • (show V from v) : V) := by 
  rfl
