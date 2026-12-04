-- Prove2me | solution 1 for GlobalTheory.Mem.ChiIdeal.frac_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:39:40.918484+00:00
-- url     : https://prove2.me/submissions/5c5d6e41-232c-4b5c-b607-c0361f76ab2b

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiIdeal
open GlobalTheory.Mem.Chr.DetOrd
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.ChiIdeal
theorem _root_.solution {A B : Submodule (𝓞 L) L} (h : A * B = 1) :
    IsFractional (𝓞 L)⁰ A ∧ ∃ k : Lˣ, (k : L) ∈ A := by
  refine ⟨FractionalIdeal.isFractional_of_fg (Submodule.fg_of_isUnit (IsUnit.of_mul_eq_one B h)), ?_⟩
  have hA : A ≠ ⊥ := by
    rintro rfl
    rw [Submodule.bot_mul] at h
    have : (1 : L) ∈ (⊥ : Submodule (𝓞 L) L) := h ▸ Submodule.one_le.1 le_rfl
    exact one_ne_zero ((Submodule.mem_bot _).1 this)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff A).1 hA
  exact ⟨Units.mk0 x hx0, hx⟩
end GlobalTheory.Mem.ChiIdeal
