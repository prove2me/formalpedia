-- Prove2me | solution 1 for GlobalTheory.KJInf.ValPol.valC_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:53.461802+00:00
-- url     : https://prove2.me/submissions/68e4bf83-b596-428c-be9d-8c8d0d4994f4

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Theorems.hex_28.hex_fc.Thm_GlobalTheory_KJInf_ValPol_fnOf_one_apply
import Theorems.hex_d3.hex_7f.Thm_GlobalTheory_KJInf_ValPol_mem_valC_iff
import Theorems.hex_a1.hex_74.Thm_GlobalTheory_KJInf_ValPol_nOf_eq
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
    ValC G lam = (Vn lam (nOf lam)).map (fnOf G (fun τ => -sOf lam τ) 1) := by
  ext Φ
  rw [mem_valC_iff G lam _ _ (nOf_eq lam)]
  constructor
  · rintro ⟨F, hF, hΦ⟩
    refine ⟨F, hF, funext fun y => ?_⟩
    rw [hΦ y, fnOf_one_apply, mul_comm]
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, fun y => by rw [fnOf_one_apply, mul_comm]⟩
end GlobalTheory.KJInf.ValPol
