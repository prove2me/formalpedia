-- Prove2me | solution 1 for GlobalTheory.LiftFrameMod.isUnit_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:03:08.482205+00:00
-- url     : https://prove2.me/submissions/f7442551-0812-4cea-a28f-437fe70e9734

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
import Theorems.hex_b7.hex_26.Thm_GlobalTheory_LiftFrameMod_det_one_sub_smul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftFrameMod
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.LiftFrameMod
theorem _root_.solution {e g : R} (he : e * e = e) (hu : ∀ a : R, IsUnit (1 - e * g * a))
    (M C X : Matrix (Fin n) (Fin n) R) (h : M * C = 1 - g • X) :
    IsUnit (e • M + (1 - e) • (1 : Matrix (Fin n) (Fin n) R)) := by
  have h1 : (e • M + (1 - e) • (1 : Matrix (Fin n) (Fin n) R)) * (e • C + (1 - e) • 1) = 1 - (e * g) • X := by
    rw [GlobalTheory.IdemSupport.mix_mul he, h, Matrix.one_mul, smul_sub, smul_smul, sub_add_eq_add_sub,
      GlobalTheory.IdemSupport.mix_self]
  obtain ⟨a, ha⟩ := det_one_sub_smul (e * g) X
  rw [Matrix.isUnit_iff_isUnit_det]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, ha] at h2
  exact isUnit_of_mul_isUnit_left (h2 ▸ hu a : IsUnit _)
end GlobalTheory.LiftFrameMod
