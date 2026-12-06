-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.iTot_toAc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:49:48.915957+00:00
-- url     : https://prove2.me/submissions/0520f50d-eef1-497f-a8d7-33fc447ad3a8

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Theorems.hex_da.hex_61.Thm_GlobalTheory_BKReal_eq_sum_idem
import Theorems.hex_ba.hex_95.Thm_GlobalTheory_BKReal_constA_emb
import Theorems.hex_d0.hex_0c.Thm_GlobalTheory_BKReal_PiSys_iTot_u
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
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution (x : (Wq l a)⟦X⟧) : ϖ.iTot t K (toAc t K x) = 1 ⊗ₜ ϖ.ev a x := by
  have hX : ϖ.iTot t K (toAc t K X) = ϖ.teichR O :=
    (congrArg _ (funext fun τ => Subtype.ext ((congrArg (PowerSeries.map _) (PowerSeries.map_X _)).trans
      (PowerSeries.map_X _)))).trans (ϖ.iTot_u t K)
  refine RingHom.congr_fun (ringHom_ext_of_sep ((ϖ.iTot t K).toRingHom.comp (toAc t K))
    ((Algebra.TensorProduct.includeRight : Ainf l →ₐ[ℤ_[l]] OA l O).toRingHom.comp (ϖ.ev a)) (fun w => ?_) ?_
    fun y hy => ϖ.sep_teichR O y fun n => hX ▸ hy n) x
  · change ϖ.iTot t K (toAc t K (C w)) = 1 ⊗ₜ ϖ.ev a (C w)
    rw [ev_C, ← constA_emb, eq_sum_idem, iTot, glue_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [show toAc t K (C w) τ = equivA _ _ (PowerSeries.map (emb t τ).toRingHom (C w)) from rfl,
      iA_equivA, map_C]
    exact congrArg _ ((ϖ.evO O).commutes _)
  · change ϖ.iTot t K (toAc t K X) = 1 ⊗ₜ ϖ.ev a X
    rw [hX, ev_X, teichR]
end GlobalTheory.BKReal.PiSys
