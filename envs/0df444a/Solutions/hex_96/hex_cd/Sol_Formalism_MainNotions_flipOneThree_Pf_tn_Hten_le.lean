-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tn_Hten_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:46.104057+00:00
-- url     : https://prove2.me/submissions/3babc35a-a9c9-4ff8-be52-2b9a02c59918

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_e0.hex_6a.Thm_Formalism_MainNotions_G_LatticeSystems_la_nablaLTw_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (hDom : IsDominant lam0) (Λ : Fin n' → Submodule O (Fin (m + 1) → Kf))
    (hΛ : ∀ s, IsLattice O (Λ s)) (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
    (hP : P ∈ Hten O lam0 Λ) : P ∈ Vsp Kf lam0 := by
  have key : ∀ s, ∀ F ∈ H0 O m (lamAt lam0 s) (Λ s),
      F ∈ (if Antitone (lamAt lam0 s) then dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s)) else ⊥) := by
    intro s F hF
    unfold H0 at hF
    split_ifs at hF ⊢ with ha
    · obtain ⟨g, hg, hΛg⟩ := hΛ s
      have hF' := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hF g) ⟨hg, hΛg⟩
      exact Formalism.MainNotions.G.LatticeSystems.la_nablaLTw_le m _ g hg F hF'
    · exact hF
  have hle : Hten O lam0 Λ ≤ (Vsp Kf lam0).restrictScalars O := by
    unfold Hten Vsp tensorLat
    rw [Submodule.span_le]
    rintro Q ⟨F, hF, rfl⟩
    exact Submodule.subset_span ⟨F, fun s => key s (F s) (hF s), rfl⟩
  exact hle hP
end Formalism.MainNotions.flipOneThree.Pf
