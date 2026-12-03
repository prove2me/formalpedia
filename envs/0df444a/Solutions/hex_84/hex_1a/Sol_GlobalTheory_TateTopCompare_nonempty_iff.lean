-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:16.935534+00:00
-- url     : https://prove2.me/submissions/6b30275f-1e35-4418-9c8f-88df846ca6b1

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
variable {O O' G M M' : Type} [CommRing O] [CommRing O'] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O' M'] [TopologicalSpace M']
  [DiscreteTopology M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul O' M']
  {σ : O →+* O'} {σ' : O' →+* O} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (π : Representation O G M) (ρ : Representation O' G M') (e : M ≃ₛₗ[σ] M')
variable (he : ∀ g x, e (π g x) = ρ g (e x))
include he

theorem solution :
    Nonempty (ReciprocityTheory.Def.H2 π ⊤ ≃ₗ[O] M) ↔ H2IsoCoefficients ρ := by
  haveI : RingHomCompTriple σ' σ (RingHom.id O') := ⟨RingHomInvPair.comp_eq₂⟩
  haveI : RingHomCompTriple σ σ' (RingHom.id O) := ⟨RingHomInvPair.comp_eq⟩
  let E : ReciprocityTheory.Def.H2 π ⊤ ≃ₛₗ[σ] ReciprocityTheory.Gal.H2 ρ :=
    h2EquivOfOrderTwo π ρ e he
  constructor
  · rintro ⟨a⟩
    exact ⟨E.symm.trans (a.trans e)⟩
  · rintro ⟨b⟩
    exact ⟨E.trans (b.trans e.symm)⟩
