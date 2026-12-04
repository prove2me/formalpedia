-- Prove2me | solution 1 for Formalism.L2.Col.NlamG_of_seenBarC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:54:43.245041+00:00
-- url     : https://prove2.me/submissions/c99c07cb-466f-44b1-a606-77cd28915e6d

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Theorems.hex_56.hex_64.Thm_Formalism_L2_Col_TUmC_of_seenBarC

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (h : seenBarC Pr u w) :
    NlamG W Ch u w = MramL W Ch u := by
  ext φ
  show (φ : MfV W Ch u) ∈ scaledRamifiedLattice W Ch u w ↔ (φ : MfV W Ch u) ∈ MfL W Ch u
  unfold scaledRamifiedLattice
  rw [TUmC_of_seenBarC W Ch hPr u w h]
  constructor
  · rintro ⟨ψ, hψ, e⟩
    have e' : ψ = (φ : MfV W Ch u) := e
    rw [← e']
    exact hψ.1
  · intro hφ
    exact ⟨φ, ⟨hφ, φ.2⟩, rfl⟩
end Formalism.L2.Col
