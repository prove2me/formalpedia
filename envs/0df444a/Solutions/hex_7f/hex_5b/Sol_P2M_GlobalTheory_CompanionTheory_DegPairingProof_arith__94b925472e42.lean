-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__94b925472e42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:00.651316+00:00
-- url     : https://prove2.me/submissions/17535ff2-5357-4a42-8105-e2d46899fa3d

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_DegPairingProof_arith_big
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (n b K S₁ S₂ D₁ D₂ : ℝ) (hn : 0 ≤ n) (hb0 : 0 ≤ b) (hb : b ≤ n) (hK : 0 ≤ K) (h₁ : 0 ≤ S₁)
    (h₂ : 0 ≤ S₂) (key : 2 * (D₁ - D₂) ≤ b * (K + S₂)) : D₁ ≤ D₂ + n * (K + 1) * (1 + (S₁ + S₂)) := by
  have a := arith_big n K (S₁ + S₂) hn hK (add_nonneg h₁ h₂)
  have c : b * (K + S₂) ≤ n * (K + (S₁ + S₂)) :=
    mul_le_mul hb (by linarith) (add_nonneg hK h₂) hn
  have e : 0 ≤ n * (K + (S₁ + S₂)) := mul_nonneg hn (by linarith)
  linarith
end GlobalTheory.CompanionTheory.DegPairingProof
