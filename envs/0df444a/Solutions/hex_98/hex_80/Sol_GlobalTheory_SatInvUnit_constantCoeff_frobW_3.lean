-- Prove2me | solution 3 for GlobalTheory.SatInvUnit.constantCoeff_frobW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:39:59.690709+00:00
-- url     : https://prove2.me/submissions/015eadfd-9e19-4192-a7cc-9fb6c73ee8ad

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKernelVectorMemOEOfFrobeniusStableStatement
import Definitions.hex_93.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.SatInvUnit
theorem solution (l : ℕ) [Fact l.Prime] (x : WCb l) :
    WittVector.constantCoeff (frobW l x) = frobenius (Cb l) l (WittVector.constantCoeff x) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold WittVector.constantCoeff; try unfold frobW; try unfold frobenius; first | rfl | omega | ring | norm_num | simp_all | grind)
