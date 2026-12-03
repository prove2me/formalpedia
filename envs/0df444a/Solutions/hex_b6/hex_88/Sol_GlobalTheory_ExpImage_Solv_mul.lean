-- Prove2me | solution 1 for GlobalTheory.ExpImage.Solv.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:59:37.33531+00:00
-- url     : https://prove2.me/submissions/91879b7c-e243-4249-808a-b3ddd3dec58e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
variable {AI} {K : FinExt l}
variable {s : ℕ} {g : GQ l} {U : ℤ_[l]}
namespace GlobalTheory.ExpImage
namespace Solv
theorem _root_.solution {q w : Ainf l} (h : Solv AI K s g U q) (hg : AI.actW g w = w)
    (hw : ∀ h ∈ Hinf K, AI.actW h w = w) : Solv AI K s g U (w * q) := by
  obtain ⟨p, r, rfl, h1, h2⟩ := h
  refine ⟨fun k => w * p k, fun k => w * r k, rfl, fun k h hh => ?_, fun k => ?_⟩
  · rw [map_mul, h1 k h hh, hw h hh]
  · have a := h2 k
    unfold Step at a ⊢
    rw [map_mul, hg]
    linear_combination w * a
end Solv
end GlobalTheory.ExpImage
