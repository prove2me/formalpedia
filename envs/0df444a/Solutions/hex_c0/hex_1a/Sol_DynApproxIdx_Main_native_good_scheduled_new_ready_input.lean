-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_new_ready_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:19:27.553432+00:00
-- url     : https://prove2.me/submissions/1eff2740-0ae4-4ca7-9451-5205ddb18bd9

import Definitions.hex_a1.hex_ae.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyInput
import Theorems.hex_94.hex_c3.Thm_DynApproxIdx_Main_native_good_scheduled_new_ready_capacity

set_option maxHeartbeats 5000000

open DynApproxIdx.Main
open NativeGoodScheduledNewReadyInput NativeGoodScheduledNewReadyCapacity
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeRunBoundaries NativeNumericBatch OrderedNameTable NumericParsePass
open FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode
open DualPatchFringes SignatureArena NativeNumericFormation

theorem solution : NativeGoodScheduledNewReadyInput.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c words start root' L' g d lower
    hs hcount hp hraw hH hpower hscale htop hlower hold hpub hnext holdText hnewSize hedge hlarge
  have hcapacities := native_good_scheduled_new_ready_capacity b s power σ B top root H rawOld rawNew fallbackU
    e x y w side t L c words start root' L' g d lower
    hs hcount hp hraw hH hpower hscale htop hlower hold hpub hnext holdText hnewSize hedge hlarge
  intro j hj p he hy hU hphase hbank hmiddle hrows hframe hspan hLayout
  rcases hLayout with ⟨hR, hcontrol, hsource, hmid, hradix, htopLo, hlast, hsymbols, htree, hruns⟩
  have hgeom := hcapacities j hj p he hy hU hphase hbank hmiddle hrows hframe hspan
  have hsourceEq : p.right.source = p.newMiddle - 3*p.edges.lower.toList.length := by
    simp [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window, hmiddle]
  have hsize : (p.right.size p.edges) = (narrow p.edges.lower p.edges.upper p.after).length := rfl
  have hcap : (top+words j) +
      (wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2 +
        (narrow p.edges.lower p.edges.upper p.after).length)) *
        (narrow p.edges.lower p.edges.upper p.after).length < p.right.source ∧
      p.right.source + 9*(narrow p.edges.lower p.edges.upper p.after).length ≤ p.right.limit := by
    constructor
    · simpa [he, hy, hsize] using hgeom.2.1
    · simpa [hsize] using hgeom.2.2
  exact ⟨hR, hcontrol, hgeom.1, hsource, hmid, hradix, htopLo, ⟨hcap.1, hcap.2, hlast⟩,
    hsymbols, htree, hruns⟩


open DynApproxIdx.Main NativeGoodScheduledNewReadyInput NativeGoodScheduledNewReadyCapacity
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeRunBoundaries NativeNumericBatch OrderedNameTable NumericParsePass
open FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode
open DualPatchFringes SignatureArena NativeNumericFormation
