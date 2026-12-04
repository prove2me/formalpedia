-- Prove2me | solution 1 for GlobalTheory.BlockCap.hasFDerivAt_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:22:40.776198+00:00
-- url     : https://prove2.me/submissions/5faeb36b-dd1a-4835-81d9-7bb492f2e1bf

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open scoped ContDiff Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.BlockCap
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {c N : ℕ} {n : Fin c → ℕ}
namespace GlobalTheory.BlockCap
theorem _root_.solution (e : (Σ j, Fin (n j)) ≃ Fin N) (i : Fin c) (x : Lie E (n i)) :
    HasFDerivAt (iota (E := E) e i) (blockCLM e i) x := by
  have : iota (E := E) e i = fun x => iota e i 0 + blockCLM e i x := funext (iota_eq e i)
  rw [this]
  exact (blockCLM e i).hasFDerivAt.const_add _
end GlobalTheory.BlockCap
