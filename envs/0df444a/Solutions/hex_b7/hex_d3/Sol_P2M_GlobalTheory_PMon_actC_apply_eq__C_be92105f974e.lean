-- Prove2me | solution 1 for P2M_GlobalTheory_PMon_actC_apply_eq__C_be92105f974e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:56.419837+00:00
-- url     : https://prove2.me/submissions/fb820f04-19ab-4be5-91d4-11560eb87b1d

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsTwist
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_2f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentCyclotomicEigenvectorsWeights
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_14.hex_f3.Thm_GlobalTheory_Cyc_Model_extHom_coe
import Theorems.hex_f7.hex_cf.Thm_GlobalTheory_Cyc_Model_extHom_cont
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
namespace GlobalTheory.PMon
theorem _root_.solution {l : ℕ} [Fact l.Prime] (g : GQ l) (y : ℂ_[l]) :
    GlobalTheory.Cyc.Model.actC g y = Formalism.Per.σC g y := by
  change GlobalTheory.Cyc.Model.extHom g y = Formalism.Per.σC g y
  have hc : Continuous (Formalism.Per.σC g) :=
    (AddMonoidHomClass.isometry_of_norm (Formalism.Per.σC g) (GlobalTheory.RingBasics.norm_σC g)).continuous
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (GlobalTheory.Cyc.Model.extHom_cont g) hc
  | ih x => exact (GlobalTheory.Cyc.Model.extHom_coe g x).trans (GlobalTheory.RingBasics.σC_coe g x).symm
end GlobalTheory.PMon
