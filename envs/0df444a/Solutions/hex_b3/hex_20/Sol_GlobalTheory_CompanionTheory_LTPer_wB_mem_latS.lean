-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.wB_mem_latS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:30.256926+00:00
-- url     : https://prove2.me/submissions/03345d04-ba46-4a0d-bef4-72c60d4481d6

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_67.hex_80.Def_GroundTheory_PAdicHodge_BdRLattice
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer
namespace GlobalTheory.CompanionTheory.LTPer
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K' : IntermediateField ℚ_[l] (Om l)) (a : Wl l) :
    wB l a ∈ latS K' :=
  Subring.subset_closure (Or.inl ⟨a, rfl⟩)
end GlobalTheory.CompanionTheory.LTPer
