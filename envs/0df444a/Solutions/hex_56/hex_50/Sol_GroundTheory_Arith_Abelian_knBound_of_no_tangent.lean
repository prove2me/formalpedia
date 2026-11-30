-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_of_no_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:15:05.149397+00:00
-- url     : https://prove2.me/submissions/11a6690f-8693-4552-b257-c4a5a8db60de

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Theorems.hex_23.hex_4a.Thm_GroundTheory_Arith_Abelian_knBound_two
import Theorems.hex_f2.hex_f0.Thm_GroundTheory_Arith_Abelian_triple_origin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ∣ W.a₆)
    (hno : ∀ s : 𝒪, ¬π ∣ s ^ 2 + W.a₁ * s - W.a₂) : KNBound K W 2 := by
  refine knBound_two K W fun P Q R hP hQ hR hs => ?_
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, -, -, -, -, -, -, dx₁, -, dx₂, -, dx₃, -, -, -, -, v1, -,
    -⟩ := triple_origin K W hπ h3 h4 h6 hP hQ hR hs
  apply hno ℓ
  rw [← v1]
  exact dvd_add (dvd_add dx₁ dx₂) dx₃
end GroundTheory.Arith.Abelian
