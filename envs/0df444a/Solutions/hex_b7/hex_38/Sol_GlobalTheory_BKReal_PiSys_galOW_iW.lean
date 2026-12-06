-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.galOW_iW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:57:26.196376+00:00
-- url     : https://prove2.me/submissions/cd9a9040-455d-4628-abb5-b2d35527ec02

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Theorems.hex_77.hex_8f.Thm_GlobalTheory_BKReal_glue_const
import Theorems.hex_c7.hex_9a.Thm_GlobalTheory_BKReal_galOW_inclO
import Theorems.hex_26.hex_f1.Thm_GlobalTheory_BKReal_inclO_idem
import Theorems.hex_e1.hex_35.Thm_GlobalTheory_BKReal_galOA_constA
import Theorems.hex_02.hex_05.Thm_GlobalTheory_BKReal_PiSys_galOA_iTot
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BKReal_PiSys_Kunr_le_field
import Theorems.hex_9b.hex_f9.Thm_GlobalTheory_BKReal_PiSys_field_le_fieldInf
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
open GlobalTheory.BKReal.PiSys
variable {e : ℕ} (ϖ : PiSys l e) (O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
variable {O}
variable [NeZero e]
variable (O)
variable [NormedAlgebra ℚ_[l] K]
variable {O}
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution {g : GQ l} (hg : g ∈ ϖ.GfieldInf a) (f : ZMod a → invE l e (A O K)) :
    galOW O g (ϖ.iW t K f) = ϖ.iW t K f := by
  refine map_glue (galOW O g).toRingHom 0 (fun τ => ?_) fun τ => ?_
  · rw [add_zero, ← inclO_idem]
    exact (galOW_inclO g _).trans (congrArg _ (galOA_constA t (fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x
        (ϖ.field_le_fieldInf a (ϖ.Kunr_le_field a hx))) _))
  · rw [sub_zero]
    refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (EIn l e (A O K)))
      (j := (galOW O g).toRingHom.comp (ϖ.iE O K).toRingHom) (k := (ϖ.iE O K).toRingHom)
      (RingHom.ext fun y => ?_)) (f τ)
    change galOW O g (ϖ.iE O K ⟨y, _⟩) = ϖ.iE O K ⟨y, _⟩
    rw [ϖ.iE_of_mem O K y.2, galOW_inclO, ← glue_const (constA t) (ϖ.iA O K)]
    exact congrArg _ (ϖ.galOA_iTot t K hg _)
end GlobalTheory.BKReal.PiSys
