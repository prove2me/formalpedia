-- Prove2me | solution 1 for GlobalTheory.KummerMove.kummer_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:30.069589+00:00
-- url     : https://prove2.me/submissions/1f84512e-66d5-4200-87f2-be7e7d9bb670

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
import Theorems.hex_5b.hex_f7.Thm_GlobalTheory_KummerMove_ratio_pow
import Theorems.hex_80.hex_d6.Thm_GlobalTheory_BKReal_PiSys_IsExponent_coeff_kummer
import Theorems.hex_27.hex_c5.Thm_GlobalTheory_BKReal_PiSys_coeff_kummer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]
namespace GlobalTheory.KummerMove
theorem _root_.solution (ϖ : PiSys l e) (g : GQ l) (h0 : g (ϖ.seq 0) = ϖ.seq 0)
    (hroot : ∀ (n : ℕ) (y : Om l), y ^ l ^ n = 1 → g y = y) (k : ℕ) :
    ϖ.kummer (g ^ k) = ϖ.kummer g ^ k :=
  Perfection.ext fun n => by
    have h1 := PiSys.coeff_kummer ϖ (g ^ k) n
    rw [ratio_pow ϖ g h0 hroot, map_pow, ← PiSys.coeff_kummer, ← map_pow] at h1
    exact h1
end GlobalTheory.KummerMove
