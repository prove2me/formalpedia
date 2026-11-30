-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.GlTranspose.trE_transpose_eq_phiSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:22.731774+00:00
-- url     : https://prove2.me/submissions/c2d220f5-c155-4d4b-81a8-9799aa468f1b

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrETransposeEqPhiSeq
import Theorems.hex_12.hex_7c.Thm_GlobalTheory_CompanionTheory_WaveMult_GlTranspose_bco_self
import Theorems.hex_6f.hex_e3.Thm_GlobalTheory_CompanionTheory_WaveMult_GlTranspose_phiSeq_eq
import Theorems.hex_df.hex_be.Thm_GlobalTheory_CompanionTheory_WaveMult_GlTranspose_trE_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.GlTranspose
variable {n : ℕ} {A : Type} [Ring A]
namespace GlobalTheory.CompanionTheory.WaveMult.GlTranspose
theorem _root_.solution (n : ℕ) {A : Type} [Ring A] [Algebra ℂ A]
    (e : Fin n → Fin n → A)
    (he : ∀ a b c d, e a b * e c d - e c d * e a b =
      (if b = c then e a d else 0) - (if a = d then e c b else 0)) (m : ℕ) :
    trE (fun a b => e b a) m = phiSeq (n : A) (trE e) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := trE_eq_sum e he m
    rw [sum_range_succ, bco_self, one_mul] at h
    have hs : ∑ j ∈ range m, bco (n : A) (trE e) m j * phiSeq (n : A) (trE e) j =
        ∑ j ∈ range m, bco (n : A) (trE e) m j * trE (fun a b => e b a) j :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
    rw [phiSeq_eq, hs, h, add_sub_cancel_left]
end GlobalTheory.CompanionTheory.WaveMult.GlTranspose
