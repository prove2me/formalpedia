-- Prove2me | solution 1 for UpperTheory.V.AlgRepEndIrreducible.algIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:54:06.033686+00:00
-- url     : https://prove2.me/submissions/fbaa72f8-177d-4fdf-8dc0-2eceb3c3421a

import Definitions.hex_c8.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIsoLie
import Definitions.hex_93.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_PairAlg
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_27.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIso
import Theorems.hex_cb.hex_83.Thm_UpperTheory_V_AlgRepEndIrreducible_algIsoLie
import Theorems.hex_c7.hex_9c.Thm_UpperTheory_V_AlgRepEndIrreducible_pairAlg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
namespace UpperTheory.V.AlgRepEndIrreducible
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ Ξ' : AlgRep E a) (m : (E →+* ℂ) → Multiset ℂ),
      (∀ τ, UpperTheory.V.Af.AlgInfChar Ξ τ (m τ)) → (∀ τ, UpperTheory.V.Af.AlgInfChar Ξ' τ (m τ)) → ∃ T, IsAlgIso Ξ Ξ' T := by
  intro E _ _ _ a Ξ Ξ' m h h'
  obtain ⟨T, hT⟩ := algIsoLie E a Ξ Ξ' m h h'
  obtain ⟨h1, h2⟩ := pairAlg E a Ξ Ξ' (pairSub T) (fun τ i j v => hT τ i j v)
  exact ⟨T, fun y v => h2 y v, fun X v => h1 X v⟩
end UpperTheory.V.AlgRepEndIrreducible
