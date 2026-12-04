-- Prove2me | solution 1 for GlobalTheory.BlockCap.iota_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:22:45.03173+00:00
-- url     : https://prove2.me/submissions/6b61e91f-3028-407d-a5ff-18dbf6074c67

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
theorem _root_.solution (e : (Σ j, Fin (n j)) ≃ Fin N) (i : Fin c) : iota (E := E) e i (oneL E (n i)) = oneL E N := by
  have h := iota_val (E := E) e i 1
  rw [show Function.update (1 : Levi (Cinf E) fun j => Fin (n j)) i 1 = 1 from Function.update_eq_self i 1,
    map_one] at h
  exact h
end GlobalTheory.BlockCap
