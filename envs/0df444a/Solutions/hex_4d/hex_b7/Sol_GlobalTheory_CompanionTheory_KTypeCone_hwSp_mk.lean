-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.hwSp_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:34:24.325122+00:00
-- url     : https://prove2.me/submissions/5cbf2342-28d1-40c3-b8a2-b74d60c0c829

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_93.hex_70.Thm_GlobalTheory_CompanionTheory_KTypeCone_y_ext
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_KTypeCone_kF_sumF
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
    {ν : Fin n → ℝ} {x : V} {w : W} (hx : x ∈ hwSp E1 E2 ν) (hw : w ∈ hwSp F1 F2 ν) :
    (WithLp.toLp 2 (x, w) : 𝐘) ∈ hwSp (sumF E1 F1) (sumF E2 F2) ν := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · rw [kF_sumF]
    exact y_ext (hx.1 a) (hw.1 a)
  · rw [kF_sumF]
    exact y_ext (hx.2 a b hab he) (hw.2 a b hab he)
end GlobalTheory.CompanionTheory.KTypeCone
