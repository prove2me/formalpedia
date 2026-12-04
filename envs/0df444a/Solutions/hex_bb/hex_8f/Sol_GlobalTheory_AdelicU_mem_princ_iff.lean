-- Prove2me | solution 1 for GlobalTheory.AdelicU.mem_princ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:47:18.246176+00:00
-- url     : https://prove2.me/submissions/bc62ebbb-c802-4e14-ae78-d2dd0df5797b

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
variable {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
namespace GlobalTheory.AdelicU
theorem _root_.solution {x : GL (Fin n) (Fv F v)} :
    x ∈ princ (v.adicCompletionIntegers F).subtype (IsLocalRing.maximalIdeal _) ↔
      x ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring ∧ ∀ i j, Valued.v ((x.1 - 1) i j) < 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, bc_residue_eq_one_iff.1 hy⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨y, rfl⟩ : ∃ y : GL (Fin n) (v.adicCompletionIntegers F), bc (v.adicCompletionIntegers F).subtype y = x := hx
    have h1 := (bc_residue_eq_one_iff (y := y)).2 hy
    exact ⟨y, Subgroup.mem_comap.2 (Subgroup.mem_bot.2 h1), rfl⟩
end GlobalTheory.AdelicU
