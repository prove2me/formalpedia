-- Prove2me | solution 1 for GlobalTheory.SeeSaw.Model.nonempty_orthDec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:01:37.462485+00:00
-- url     : https://prove2.me/submissions/9fb2bc23-cbc4-47ff-83e6-f84d2b3464b5

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOMemFinSub
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Definitions.hex_dd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthDec
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSpacesIsometricOfRankSignature
import Definitions.hex_9f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TowerIsChain
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDatOfTower
import Theorems.hex_6c.hex_cb.Thm_GlobalTheory_SeeSaw_Model_exists_congr
import Theorems.hex_24.hex_c9.Thm_GlobalTheory_SeeSaw_Model_block_frame_conjugation_identity
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_03.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_block_frame_conjugation_identity
import Theorems.hex_0d.hex_32.Thm_Formalism_FourierDecayAlt_P_Mx5_block_frame_conjugation_identity
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_c7.hex_ad.Thm_GlobalTheory_Doubling_sigOK_hsum
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_c3.hex_b3.Thm_GlobalTheory_RationalIsometry_exists_congr
import Theorems.hex_ac.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_FD_FundamentalDomainTranslate_orth
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Model
variable {D : D7}
namespace GlobalTheory.SeeSaw.Model
theorem _root_.solution (V A B : HSp D) (hV : V.SigOK) (hA : A.SigOK) (hB : B.SigOK) (hr : A.rank + B.rank = V.rank)
    (hs : ∀ τ, A.sig τ + B.sig τ = V.sig τ) : Nonempty (OrthDec V A B) := by
  obtain ⟨M, hM⟩ := exists_congr (GlobalTheory.Doubling.hsum A B) V (GlobalTheory.Doubling.sigOK_hsum hA hB) hV hr hs
  let o := GlobalTheory.OrthSumExists.orthDecHsum D A B
  exact ⟨⟨M * o.iA, M * o.iB, by rw [block_frame_conjugation_identity, hM, o.isoA], by rw [block_frame_conjugation_identity, hM, o.isoB], by rw [block_frame_conjugation_identity, hM, o.orth], hr⟩⟩
end GlobalTheory.SeeSaw.Model
