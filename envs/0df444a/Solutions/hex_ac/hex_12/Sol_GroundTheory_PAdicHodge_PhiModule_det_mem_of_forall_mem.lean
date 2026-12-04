-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.det_mem_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:47:36.178176+00:00
-- url     : https://prove2.me/submissions/81378901-988c-48e4-955b-e5dd46ef1b8e

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (S : Subring R) (A : Matrix ι ι R) (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let A' : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, h i j⟩
  have e : A = A'.map S.subtype := by ext i j; rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (A'.det).2
end GroundTheory.PAdicHodge.PhiModule
