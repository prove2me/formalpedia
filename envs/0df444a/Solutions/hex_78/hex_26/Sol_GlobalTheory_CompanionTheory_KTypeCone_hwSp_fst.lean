-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.hwSp_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:33:52.386366+00:00
-- url     : https://prove2.me/submissions/133f244b-2dce-4b11-98e4-cd4bceef18a7

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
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
    {ν : Fin n → ℝ} {y : 𝐘} (h : y ∈ hwSp (sumF E1 F1) (sumF E2 F2) ν) : y.ofLp.1 ∈ hwSp E1 E2 ν := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · have h' := h.1 a
    rw [kF_sumF] at h'
    exact congrArg (fun z : 𝐘 => z.ofLp.1) h'
  · have h' := h.2 a b hab he
    rw [kF_sumF] at h'
    exact congrArg (fun z : 𝐘 => z.ofLp.1) h'
end GlobalTheory.CompanionTheory.KTypeCone
