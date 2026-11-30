-- Prove2me | solution 1 for ALCS.free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:22.665948+00:00
-- url     : https://prove2.me/submissions/7150d9a5-d9d0-43c3-8a29-fb0662914e9f

module
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
namespace ALCS
theorem _root_.solution (τ t : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (u w : Lp U p muPlus)
    (hw : ⇑w =ᵐ[muPlus] concat τ ⇑u ⇑(0 : Lp U p muPlus)) :
    S.Φ (τ + t) w = S.T t (S.Φ τ u) := by
  have h := S.composition τ t hτ ht u 0 w hw
  simpa using h
end ALCS
