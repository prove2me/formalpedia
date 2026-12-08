-- Prove2me | solution 1 for GlobalTheory.KJInf.ValPol.finiteDimensional_valC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:08:29.474642+00:00
-- url     : https://prove2.me/submissions/ba892b3c-fd1f-495d-b2e0-5c43c6545e36

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Theorems.hex_b8.hex_86.Thm_GlobalTheory_KJInf_ValPol_valC_eq_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_78.hex_0e.Thm_GlobalTheory_T_weylDeterminantTwistTensor_finiteDimensional_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.ValPol
variable {ι : Type} [Fintype ι] {a : ℕ}
namespace GlobalTheory.KJInf.ValPol
theorem _root_.solution (G : ι → Matrix (Fin a) (Fin a) ℂ) (lam : ι → DomWeight a) :
    FiniteDimensional ℂ (ValC G lam) := by
  haveI := (GlobalTheory.T.weylDeterminantTwistTensor_finiteDimensional_stable ι a lam (nOf lam)).1
  rw [valC_eq_map]
  infer_instance
end GlobalTheory.KJInf.ValPol
