-- Prove2me | solution 1 for Formalism.L2.G.Pend.subst_linS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:21:55.260437+00:00
-- url     : https://prove2.me/submissions/1f0be157-fbe8-4bea-9c9e-5b833404b7e7

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
namespace Formalism.L2.G.Pend
theorem _root_.solution {K σ τ ι : Type*} [Field K] {a : σ → MvPowerSeries τ K} (ha : MvPowerSeries.HasSubst a)
    (t : Finset ι) (k : ι → K) (f : ι → MvPowerSeries σ K) :
    MvPowerSeries.subst a (∑ i ∈ t, MvPowerSeries.C (k i) * f i) =
      ∑ i ∈ t, MvPowerSeries.C (k i) * MvPowerSeries.subst a (f i) := by
  rw [← MvPowerSeries.coe_substAlgHom ha, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.subst_C]
end Formalism.L2.G.Pend
