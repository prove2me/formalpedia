-- Prove2me | solution 1 for GlobalTheory.T.log_green_difference_determinant_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:31:24.675341+00:00
-- url     : https://prove2.me/submissions/df246bc5-8d9a-4fb9-9f5d-e78edec42478

import Mathlib
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_a3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLeStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_a7.hex_83.Thm_GlobalTheory_LgDiff_abs_lgOf_detSym_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HTBoundSt → ∀ {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
    {s : FinalTheorems S κ} (fl : s.Flag) (k : s.Comp) (τ : D.host.E →+* ℂ) (T : Finset ℕ)
    (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (ε : Ext v) (y : AlgPt (fl.C k).Y),
    |lgOf (fl.C k) (detSym S.Dw (ArIn.ind T) none τ) v ε y -
        lgOf (fl.C k) (detSym S.Dw (fun _ => false) none τ) v ε y| ≤
      if resP v ∈ T then |Real.log (ε.w (resP v)) / Real.log (resP v)| *
        (N * (Real.log (resP v) / ((resP v : ℝ) - 1) + vDiff D.host.E (resP v) * Real.log (resP v))) else 0 := by
  first | exact @GlobalTheory.LgDiff.abs_lgOf_detSym_sub_le | exact GlobalTheory.LgDiff.abs_lgOf_detSym_sub_le | (intros; apply GlobalTheory.LgDiff.abs_lgOf_detSym_sub_le <;> assumption)
end _root_.GlobalTheory.T
