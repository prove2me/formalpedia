-- Prove2me | solution 2 for GlobalTheory.T.exists_borelSphericalFunction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:13:43.344204+00:00
-- url     : https://prove2.me/submissions/01b762a6-cc00-4aeb-b76d-662d0911ec14

import Mathlib
import Definitions.hex_85.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalFunction
import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalFunctionStatement
import Theorems.hex_62.hex_0a.Thm_GlobalTheory_BorelSphExist_exists_isBorelSph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (γ : Fin N → ℂ), (∀ i, γ i ≠ 0) → ∃ ψ : GL (Fin N) k → ℂ, IsBorelSph k γ ψ := by
  first
  | exact (fun k Field k ValuativeRel k TopologicalSpace k IsNonarchimedeanLocalField k N γ => (fun hh1 => ((GlobalTheory.BorelSphExist.exists_isBorelSph k _ k _ k _ k _ k N γ) (fun i => (hh1 i)))))
  | (intros; exact (fun k Field k ValuativeRel k TopologicalSpace k IsNonarchimedeanLocalField k N γ => (fun hh1 => ((GlobalTheory.BorelSphExist.exists_isBorelSph k _ k _ k _ k _ k N γ) (fun i => (hh1 i))))))
  | (apply GlobalTheory.BorelSphExist.exists_isBorelSph <;> first | assumption | infer_instance)
