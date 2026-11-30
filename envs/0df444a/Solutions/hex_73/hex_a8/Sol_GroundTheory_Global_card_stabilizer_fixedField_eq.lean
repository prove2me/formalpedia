-- Prove2me | solution 1 for GroundTheory.Global.card_stabilizer_fixedField_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:47.206+00:00
-- url     : https://prove2.me/submissions/6ac880fe-53d9-4021-9b3d-bffcf7975fef

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange SemiLocal IntermediateField
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
omit [NumberField K] [NumberField L] [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (H : Subgroup Gal(L/K)) (w : HeightOneSpectrum (𝓞 L))
    (hD : MulAction.stabilizer Gal(L/K) w.asIdeal ≤ H) [FiniteDimensional K L] :
    Nat.card (MulAction.stabilizer Gal(L/fixedField H) w.asIdeal) =
      Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun σ ↦ ⟨(σ : Gal(L/fixedField H)).restrictScalars K, σ.2⟩) ⟨?_, ?_⟩)
  · intro σ τ h
    exact Subtype.ext (AlgEquiv.restrictScalars_injective K (congrArg Subtype.val h))
  · rintro ⟨τ, hτ⟩
    have hτH : τ ∈ fixingSubgroup (fixedField H) := (fixingSubgroup_fixedField H).symm ▸ hD hτ
    exact ⟨⟨fixingSubgroupEquiv (fixedField H) ⟨τ, hτH⟩, hτ⟩, Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)⟩
end GroundTheory.Global
