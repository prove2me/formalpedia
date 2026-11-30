-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.rep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:23:31.121295+00:00
-- url     : https://prove2.me/submissions/0294bdd7-b3ee-4de6-8b50-f5a6fbe083e2

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution {P Γ : Subgroup G} (q : Cos P Γ) : rep q ∈ Γ := (Quotient.out q).2
end GlobalTheory.CompanionTheory.EisCore
