-- Prove2me | solution 1 for GlobalTheory.T.isGenFam_algebraicIndependent_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:52.279483+00:00
-- url     : https://prove2.me/submissions/45983175-5818-44db-ba47-fcbd7ae53397

import Mathlib
import Definitions.hex_62.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamAlgebraicIndependentFinrank
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_09.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamAlgebraicIndependentFinrankStatement
import Theorems.hex_d9.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_genFam_degree_over_subfield


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F₀ Ω G : Type) [Field F₀] [Field Ω] [Field G] [Algebra F₀ Ω] [Algebra Ω G] [Algebra F₀ G] [IsScalarTower F₀ Ω G] (S : Type) [Finite S] (r : S → ℕ) (u : ∀ s, Matrix (Fin (r s)) (Fin (r s)) G) (d : ℕ), 0 < d → Module.finrank F₀ Ω = d → IsGenFam Ω G u → AlgebraicIndependent F₀ (fun q : Σ σ, {lk : Fin (r σ) × Fin (r σ) // lk.2 < lk.1} => u q.1 q.2.1.1 q.2.1.2) ∧ Module.finrank (IntermediateField.adjoin F₀ (Set.range fun q : Σ σ, Fin (r σ) × Fin (r σ) => u q.1 q.2.1 q.2.2)) G = d := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.genFam_degree_over_subfield | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.genFam_degree_over_subfield | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.genFam_degree_over_subfield <;> assumption)
end _root_.GlobalTheory.T
