-- Prove2me | solution 1 for GlobalTheory.T.hodge_generated_sum_specialization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:25:26.772675+00:00
-- url     : https://prove2.me/submissions/2367e7e1-da7e-4509-aa5a-8f2684f12c18

import Mathlib
import Definitions.hex_ea.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGeneratedSumSpecialization
import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_38.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGeneratedSumSpecializationStatement
import Theorems.hex_88.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_FrameLat_frame_mem_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (a b : CMType H ⊕ CMType H) (N : ℕ) (bb : Fin N → ↥(𝔐.Vgen a ⊔ 𝔐.Vgen b)) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (h : genPt 𝔐.ξ ⤳ centre z), (Lat.comap (fun p => 𝔐.V a p ⊔ 𝔐.V b p) (𝔐.Vgen a ⊔ 𝔐.Vgen b).subtype).IsFrameAt bb ⟨centre z, h⟩ → ∀ k, ((bb k : ↥(𝔐.Vgen a ⊔ 𝔐.Vgen b)) : 𝔐.Li) ∈ 𝔐.M.lat ⟨centre z, h⟩ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HodgeMetric.FrameLat.frame_mem_lat | exact GlobalTheory.CompanionTheory.Ar.HodgeMetric.FrameLat.frame_mem_lat | (intros; apply GlobalTheory.CompanionTheory.Ar.HodgeMetric.FrameLat.frame_mem_lat <;> assumption)
end _root_.GlobalTheory.T
