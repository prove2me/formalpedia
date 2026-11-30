-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeSectionAlgebra.denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:20.594521+00:00
-- url     : https://prove2.me/submissions/f591336e-51a0-4839-8c0a-f8b0c255d126

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeSectionAlgebra
namespace PositivityTheory.Xgn.LatticeSectionAlgebra
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) (Q : Type)
    (reg : Q → Subring Ω)
    (h3 : ∀ P : Ideal R, P.IsPrime → ∃ q, ∀ s : R, s ∉ P ↔ ((s : Ω) ≠ 0 ∧ (s : Ω)⁻¹ ∈ reg q))
    (h4 : ∀ q, ∀ a ∈ reg q, ∃ s ∈ R, s ≠ 0 ∧ s⁻¹ ∈ reg q ∧ s * a ∈ R)
    (g : Ω) (hg : g ∈ R) (a : Ω) (ha : ∀ q, g ≠ 0 → g⁻¹ ∈ reg q → a ∈ reg q) :
    ∃ n : ℕ, g ^ n * a ∈ R := by
  let I : Ideal R :=
    { carrier := {s | (s : Ω) * a ∈ R}
      add_mem' := by
        intro x y hx hy
        have := R.add_mem hx hy
        simpa [add_mul] using this
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        have := R.mul_mem c.2 hx
        simpa [mul_assoc] using this }
  have hI : ∀ s : R, s ∈ I ↔ (s : Ω) * a ∈ R := fun s => Iff.rfl
  have hrad : (⟨g, hg⟩ : R) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hIP, hP⟩
    by_contra hgP
    obtain ⟨q, hq⟩ := h3 P hP
    obtain ⟨h0, hu⟩ := (hq _).1 hgP
    obtain ⟨s, hsR, hs0, hsu, hsa⟩ := h4 q a (ha q h0 hu)
    exact (hq ⟨s, hsR⟩).2 ⟨hs0, hsu⟩ (hIP ((hI ⟨s, hsR⟩).2 hsa))
  obtain ⟨n, hn⟩ := hrad
  refine ⟨n, ?_⟩
  have := (hI _).1 hn
  simpa using this
end PositivityTheory.Xgn.LatticeSectionAlgebra
