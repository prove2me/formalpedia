-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.logAbs_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:12:05.832883+00:00
-- url     : https://prove2.me/submissions/9f6920df-25ed-4dd8-8a0a-b051d202cac6

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
theorem _root_.solution (hC : ConjPlaces) (u : Ad E) : logAbs (conjAd E u) = logAbs u := by
  obtain ⟨h1, -, π, ψ, h3, h4⟩ := hC E
  unfold logAbs
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [h1, RCLike.norm_conj]
  · have : ∀ w, Real.log ‖cW w (conjAd E u)‖ = Real.log ‖cW (π w) u‖ := fun w => by rw [h4, h3]
    simp_rw [this]
    exact finsum_comp_equiv π (f := fun w => Real.log ‖cW w u‖)
end GlobalTheory.CompanionTheory.DegPairingProof
