-- Prove2me | solution 1 for Formalism.L2.Col.localization_linear_extension_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:26.346991+00:00
-- url     : https://prove2.me/submissions/c39e5e62-208c-4c98-835b-b50d3b27a9cc

import Mathlib
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_47.hex_2e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_NeighbourConstruct
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (N : Submodule (𝓞 E) (Sp E n)) (P : HeightOneSpectrum (𝓞 E))
    (f0 : N →ₗ[𝓞 E] (𝓞 E ⧸ P.asIdeal)) (x : Sp E n) (hx : x ∈ localization₂ P.asIdeal N) :
    ∃ c : 𝓞 E ⧸ P.asIdeal, ∀ (s : 𝓞 E) (_ : s ∉ P.asIdeal) (h : s • x ∈ N),
      Ideal.Quotient.mk P.asIdeal s * c = f0 ⟨s • x, h⟩ := by
  obtain ⟨s0, hs0, h0⟩ := (mem_locP _ _ _).1 hx
  have := P.isMaximal
  obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv (mk_ne_zero hs0)
  refine ⟨b * f0 ⟨s0 • x, h0⟩, fun s _ h => ?_⟩
  have e1 : Ideal.Quotient.mk P.asIdeal s * f0 ⟨s0 • x, h0⟩ = Ideal.Quotient.mk P.asIdeal s0 * f0 ⟨s • x, h⟩ := by
    have a1 : f0 (s • ⟨s0 • x, h0⟩) = s • f0 ⟨s0 • x, h0⟩ := map_smul _ _ _
    have a2 : f0 (s0 • ⟨s • x, h⟩) = s0 • f0 ⟨s • x, h⟩ := map_smul _ _ _
    have a3 : (s • (⟨s0 • x, h0⟩ : N)) = s0 • ⟨s • x, h⟩ := Subtype.ext (smul_comm _ _ _)
    rw [a3, a2] at a1
    rw [Algebra.smul_def, Algebra.smul_def] at a1
    exact a1.symm
  calc _ = b * (Ideal.Quotient.mk P.asIdeal s * f0 ⟨s0 • x, h0⟩) := by ring
    _ = (Ideal.Quotient.mk P.asIdeal s0 * b) * f0 ⟨s • x, h⟩ := by rw [e1]; ring
    _ = _ := by rw [hb, one_mul]
end Formalism.L2.Col
