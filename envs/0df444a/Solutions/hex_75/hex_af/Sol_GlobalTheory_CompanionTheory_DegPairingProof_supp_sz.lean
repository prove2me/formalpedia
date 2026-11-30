-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.supp_sz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:49:03.465978+00:00
-- url     : https://prove2.me/submissions/d395dc07-c3be-44c6-95e0-f4ee0ba5d840

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_09.hex_4f.Thm_GlobalTheory_CompanionTheory_DegPairingProof_sz_nonneg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
theorem _root_.solution (hSz : SzFin) (g : Matrix (Fin n) (Fin n) (Ad E)) :
    (Function.support fun w : HeightOneSpectrum (𝓞 E) =>
      Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (g p.1 p.2)‖)).Finite := by
  refine (hSz E (Fin n) (Fin n) g).subset fun w hw => ?_
  by_contra hle
  refine hw ?_
  have h1 : sz (g.map (cW w)) ≤ 1 := not_lt.1 hle
  have h0 : 0 ≤ sz (g.map (cW w)) := sz_nonneg _
  have hz : Real.posLog (sz (g.map (cW w))) = 0 :=
    (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg h0]; exact h1)
  exact hz
end GlobalTheory.CompanionTheory.DegPairingProof
