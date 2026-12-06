-- Prove2me | solution 1 for GlobalTheory.PtEx.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:57.180607+00:00
-- url     : https://prove2.me/submissions/6b4faa1b-abe5-4b27-bb14-e9472a7ce6ee

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_1b.hex_ff.Thm_GlobalTheory_PtEx_exists_blocks
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
theorem solution {K : Type} [Zero K] {n : ℕ} (w : Equiv.Perm (Fin n)) (d : Fin n → K) (hd : ∀ a, d a ≠ 0)
    (hC : ∀ a b, a < b → (w a : ℕ) = w b + 1 → (b : ℕ) = a + 1 ∧ d a = d b) :
    ∃ p : Formalism.MainNotions.S.Point K n, Formalism.MainNotions.S.ptMat p = Matrix.of fun a b => if a = w b then d b else 0 := by
  obtain ⟨bs, h1, h2⟩ := exists_blocks n (fun a => if h : a < n then (w ⟨a, h⟩ : ℕ) else 0)
    (fun a => if h : a < n then d ⟨a, h⟩ else 0) (fun a ha => by simpa [ha] using hd _)
    (fun a ha => by simp [ha])
    (fun a ha b hb e => by
      simp only [ha, hb, dif_pos] at e
      simpa using w.injective (Fin.ext e))
    (fun v hv => ⟨w.symm ⟨v, hv⟩, (w.symm _).2, by simp⟩)
    (fun a b hab hb e => by
      have ha : a < n := hab.trans hb
      simp only [ha, hb, dif_pos] at e ⊢
      exact hC ⟨a, ha⟩ ⟨b, hb⟩ hab e)
  refine ⟨⟨bs, h1⟩, Matrix.ext fun a b => (h2 a a.2 b b.2).trans ?_⟩
  simp [Fin.ext_iff]
