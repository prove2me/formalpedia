-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.isCompact_IwU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:02.469269+00:00
-- url     : https://prove2.me/submissions/a7b9b9f2-0b96-470c-9cca-e53e1b89d646

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_40.hex_f7.Thm_GlobalTheory_CompanionTheory_IwUnit_isClosed_GU
import Theorems.hex_f7.hex_90.Thm_GlobalTheory_CompanionTheory_IwGLV_isCompact_IwGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) :
    IsCompact ((IwU σ n : Subgroup (GU σ n)) : Set (GU σ n)) := by
  rw [Subtype.isCompact_iff]
  have : ((↑) '' ((IwU σ n : Subgroup (GU σ n)) : Set (GU σ n)) : Set (GL (Fin n) L)) =
      ((IwGL L n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) ∩
        ((GU σ n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Subgroup.mem_subgroupOf.1 hx, x.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g, h2⟩, Subgroup.mem_subgroupOf.2 h1, rfl⟩
  rw [this]
  exact (isCompact_IwGL h).inter_right (isClosed_GU h.2.1)
end GlobalTheory.CompanionTheory.IwUnit
