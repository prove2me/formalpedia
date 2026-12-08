-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.wspan_le_OpCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:45:08.691292+00:00
-- url     : https://prove2.me/submissions/e91b1d69-0e75-4448-b0ac-24b930e88f5a

import Definitions.hex_8e.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (TT : Finset (Fin n')) (c : ℕ) (M : Submodule R (MvPolynomial (Fin n' × Fin k) R))
    (l : List (Fin n' × (Fin k × Fin k))) (h1 : ∀ z ∈ l, z.1 ∈ TT) (h2 : ∀ s, (l.filter fun z => z.1 = s).length ≤ c)
    {h : MvPolynomial (Fin n' × Fin k) R} (hh : h ∈ M) : WSpan l h ≤ OpCl TT c M := by
  rw [WSpan, Submodule.span_le]
  rintro y ⟨l', hl', rfl⟩
  refine Submodule.subset_span ⟨h, hh, l', ?_, ?_, rfl⟩
  · intro z hz
    have hz' : z.1 ∈ l.map Prod.fst := hl' ▸ List.mem_map_of_mem hz
    obtain ⟨z', hz'', e⟩ := List.mem_map.1 hz'
    exact e ▸ h1 z' hz''
  · intro s
    have e : ∀ L : List (Fin n' × (Fin k × Fin k)), (L.filter fun z => decide (z.1 = s)).length =
        ((L.map Prod.fst).filter fun t => decide (t = s)).length := by
      intro L
      rw [List.filter_map, List.length_map]
      rfl
    rw [e, hl', ← e]
    exact h2 s
end Formalism.MainNotions.TestSideCounting
