-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.odAct_mul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:27.594303+00:00
-- url     : https://prove2.me/submissions/050269ba-a966-4d30-b1de-1f576678a4f9

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_c4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOne
import Theorems.hex_94.hex_1c.Thm_GlobalTheory_BKGal_JumpDR_tensorAct_mul
import Theorems.hex_a9.hex_0e.Thm_GlobalTheory_BKGal_JumpDR_tensorAct_one
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR
namespace GlobalTheory.BKGal.JumpDR
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (T : QLat LL) (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI) (act : OD l ↥(OL LL) →+ (T.V ⊗[ℚ_[l]] Pl.R.BdR →+ T.V ⊗[ℚ_[l]] Pl.R.BdR)), (∀ (o : ↥(OL LL)) (b : Per.BdRp l) (v : T.V) (c : Pl.R.BdR), act (o ⊗ₜ[ℤ_[l]] b) (v ⊗ₜ[ℚ_[l]] c) = ((o : ↥LL.1) • v) ⊗ₜ[ℚ_[l]] (GlobalTheory.BKGal.JumpDR.cD Td b * c)) → (∀ (d d' : OD l ↥(OL LL)) (w : T.V ⊗[ℚ_[l]] Pl.R.BdR), act (d * d') w = act d (act d' w)) ∧ ∀ w : T.V ⊗[ℚ_[l]] Pl.R.BdR, act 1 w = w :=
  fun _ _ LL T _ _ Td act h =>
    ⟨tensorAct_mul (fun (o : ↥(OL LL)) (v : T.V) => (o : ↥LL.1) • v) (cD Td) act
        (fun o o' v => mul_smul (o : ↥LL.1) (o' : ↥LL.1) v) h,
      tensorAct_one (fun (o : ↥(OL LL)) (v : T.V) => (o : ↥LL.1) • v) (cD Td) act
        (fun v => one_smul ↥LL.1 v) h⟩
end GlobalTheory.BKGal.JumpDR
