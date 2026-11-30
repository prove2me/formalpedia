-- Prove2me | solution 1 for GlobalTheory.CuspRep.Model.not_isRegAlg_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:57:53.480816+00:00
-- url     : https://prove2.me/submissions/a74b1a19-df1e-44f2-afcc-48af11cb1649

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Theorems.hex_73.hex_f0.Thm_GlobalTheory_CuspRep_Model_isRegAlg_absC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr.CharModel
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Model
theorem _root_.solution : ¬ (CG.ofChar (absC E (1 / 2))).IsRegAlg := by
  rw [isRegAlg_absC]
  rintro ⟨n, hn⟩
  have h : (1 : ℂ) = 2 * n := by rw [← hn]; norm_num
  have h' : (1 : ℤ) = 2 * n := by exact_mod_cast h
  omega
end GlobalTheory.CuspRep.Model
