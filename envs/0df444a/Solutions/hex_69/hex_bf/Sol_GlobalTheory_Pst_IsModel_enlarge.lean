-- Prove2me | solution 1 for GlobalTheory.Pst.IsModel.enlarge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:53.557122+00:00
-- url     : https://prove2.me/submissions/342a7cd4-66d8-4147-b300-d32022d85c61

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
variable {Bw} {r : ↥Gw →* GL (Fin m) (Om l)}
namespace GlobalTheory.Pst
namespace IsModel
theorem _root_.solution {L₁ L₂ : FinExt l} (h : L₁.1 ≤ L₂.1) {r₁ : ↥Gw →* GL (Fin m) ↥L₁.1}
    (h₁ : IsModel Bw r L₁ r₁) : IsModel Bw r L₂ (mapRep (IntermediateField.inclusion h).toRingHom r₁) :=
  ⟨h₁.1.trans h, by rw [← h₁.2]; ext g i j; rfl⟩
end IsModel
end GlobalTheory.Pst
