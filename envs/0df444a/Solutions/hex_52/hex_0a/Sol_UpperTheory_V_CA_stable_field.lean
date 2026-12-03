-- Prove2me | solution 1 for UpperTheory.V.CA.stable_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:06:55.848283+00:00
-- url     : https://prove2.me/submissions/782822ad-1b63-47be-8dea-9859c0869762

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_7b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GroupDetExistsSemisimpleRepresentation
import Definitions.hex_b7.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_IrrOpenDet
import Definitions.hex_08.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_StableField
import Theorems.hex_d9.hex_73.Thm_UpperTheory_V_AlgebraTools_Det_irrOpenDet
import Theorems.hex_63.hex_78.Thm_UpperTheory_V_CA_groupDet_exists_semisimple_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ {n : ℕ} {A G κ κ' : Type} [CommRing A] [Group G] [Field κ] [IsAlgClosed κ] [Field κ'] [IsAlgClosed κ'] (D : GDet n A G) (f : A →+* κ) (f' : A →+* κ'), RingHom.ker f = RingHom.ker f' → (∃ ρ : G →* Matrix (Fin n) (Fin n) κ, UpperTheory.V.U3.MatIrr ⊤ ρ ∧ D.map f = GDet.ofRep ρ) → ∃ ρ : G →* Matrix (Fin n) (Fin n) κ', UpperTheory.V.U3.MatIrr ⊤ ρ ∧ D.map f' = GDet.ofRep ρ := by
  intro n A G κ κ' _ _ _ _ _ _ D f f' hker ⟨ρ, hρ, hD⟩
  obtain ⟨U, -, hU⟩ := UpperTheory.V.AlgebraTools.Det.irrOpenDet D ⊤
  let p : PrimeSpectrum A := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  have hp : p ∈ U := (hU κ f ρ p rfl hD).2 hρ
  obtain ⟨ρ', -, hρ', -⟩ := UpperTheory.V.CA.groupDet_exists_semisimple_representation (D.map f')
  exact ⟨ρ', (hU κ' f' ρ' p hker hρ'.symm).1 hp, hρ'.symm⟩
end UpperTheory.V.CA
