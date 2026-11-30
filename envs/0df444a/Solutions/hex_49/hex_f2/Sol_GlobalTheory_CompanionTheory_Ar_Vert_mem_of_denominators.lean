-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Vert.mem_of_denominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:42.09593+00:00
-- url     : https://prove2.me/submissions/6488c32a-564a-4520-8200-c64692dd8d9c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Vert
theorem _root_.solution (A : Subring Ω) (t : Ω)
    (H : ∀ M : Ideal A, M.IsMaximal → ∃ b : A, b ∉ M ∧ (b : Ω) * t ∈ A) : t ∈ A := by
  let D : Ideal A :=
    { carrier := {b | (b : Ω) * t ∈ A}
      add_mem' := by
        intro a b ha hb
        have := A.add_mem ha hb
        simpa [add_mul] using this
      zero_mem' := by simpa using A.zero_mem
      smul_mem' := by
        intro c b hb
        have := A.mul_mem c.2 hb
        simpa [mul_assoc] using this }
  by_contra ht
  have hD : D ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ D := h ▸ Submodule.mem_top
    have h2 : ((1 : A) : Ω) * t ∈ A := h1
    exact ht (by simpa using h2)
  obtain ⟨M, hM, hDM⟩ := Ideal.exists_le_maximal D hD
  obtain ⟨b, hb, hbt⟩ := H M hM
  exact hb (hDM hbt)
end GlobalTheory.CompanionTheory.Ar.Vert
