-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeSectionAlgebra.coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:16.596136+00:00
-- url     : https://prove2.me/submissions/c9bf83cf-df73-4309-b599-f8cd4e90a0d5

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra
import Theorems.hex_38.hex_b9.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_span_top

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
theorem _root_.solution {Ω : Type} [Field Ω] {r : ℕ} (f : Fin r → (Fin r → Ω))
    (hf : LinearIndependent Ω f) (e : Fin r → Ω) : ∃ a : Fin r → Ω, e = ∑ i, a i • f i := by
  have : e ∈ Submodule.span Ω (Set.range f) := by rw [span_top f hf]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 this
  exact ⟨a, ha.symm⟩
end PositivityTheory.Xgn.LatticeSectionAlgebra
