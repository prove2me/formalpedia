-- Prove2me | solution 3 for GlobalTheory.BSP.eval_transition_comp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:29:01.451543+00:00
-- url     : https://prove2.me/submissions/b93d0ff8-4c17-4f0c-b276-b2fc0d7bb4f7

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearProjectiveModuleComposeStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectivePushoutOfPrismCoverStatement
import Definitions.hex_0c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedValueTransitionBaseChange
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
open GlobalTheory GlobalTheory.BSP
theorem solution {l : ℕ} {R : Type} [CommRing R] {P P' P'' P''' : Obj l R}
    (c : Hom P'' P''') (b : Hom P' P'') (a : Hom P P') : c.comp (b.comp a) = (c.comp b).comp a := by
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
  | (try unfold c.comp; try unfold b.comp; try unfold comp; first | rfl | omega | ring | norm_num | simp_all | grind)
