-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.ht_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:33:10.171135+00:00
-- url     : https://prove2.me/submissions/4dcc244d-4dd2-4ca9-a67c-7ed29a125fb1

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
import Theorems.hex_a6.hex_43.Thm_GlobalTheory_CompanionTheory_EisCore_rep_mem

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
theorem _root_.solution {Γ K : Subgroup G} {l : G → ℝ} (hl : IsHt Γ K ⊤ l) {P : Subgroup G} (q : Cos P Γ) (g : G) :
    l (rep q * g) = l g := by
  rw [hl.left _ (Subgroup.mem_top _), hl.rat _ (rep_mem q) (Subgroup.mem_top _), zero_add]
end GlobalTheory.CompanionTheory.EisCore
