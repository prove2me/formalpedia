-- Prove2me | solution 1 for GlobalTheory.T.hodge_lattice_span_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:42.104131+00:00
-- url     : https://prove2.me/submissions/aa28a644-2d86-41f1-b606-171d0da8f55a

import Mathlib
import Definitions.hex_3e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeSpanIndependent
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_11.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeSpanIndependentStatement
import Theorems.hex_3a.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeLat_quot_det_bundle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [CharZero Ω] (E : Type) [Field E] [NumberField E] (V : Type) [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V] (L : Lat ξ V) (ρ : 𝓞 E →+* Module.End Ω V) (bar : 𝓞 E ≃+* 𝓞 E) (r : ℕ) (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω) (u : Fin r → V × Module.Dual Ω V), (∀ (p : Cpt ξ) (a : 𝓞 E), σ (a : E) ∈ regAt ξ p) → LinearIndependent Ω u → Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ → (𝓗.quot σ).IsVB r (HT.eigSp 𝓗.ρH σ) ∧ (detLat (𝓗.quot σ) u).IsVB 1 ⊤ ∧ ∀ (p : Cpt ξ) (A : Matrix (Fin r) (Fin r) Ω), (𝓗.quot σ).IsFrameAt (fun i => ∑ j, A i j • u j) p → (detLat (𝓗.quot σ) u).IsGenAt p A.det := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.quot_det_bundle | exact GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.quot_det_bundle | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.quot_det_bundle <;> assumption)
end _root_.GlobalTheory.T
