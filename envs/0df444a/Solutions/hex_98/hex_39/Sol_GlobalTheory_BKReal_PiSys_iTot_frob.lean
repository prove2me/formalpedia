-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.iTot_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:40.298779+00:00
-- url     : https://prove2.me/submissions/87e4fbfd-c2d3-4ff4-914c-d76f3dcb554e

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Theorems.hex_86.hex_8b.Thm_GlobalTheory_BKReal_frobOA_idem
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_BKReal_PiSys_iA_frob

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
theorem _root_.solution (f : ZMod a → A O K) : ϖ.iTot t K (frobAc l f) = frobOA l O (ϖ.iTot t K f) :=
  (map_glue (frobOA l O).toRingHom 1 (frobOA_idem t) fun τ => (ϖ.iA_frob O K (f (τ - 1))).symm).symm
end GlobalTheory.BKReal.PiSys
