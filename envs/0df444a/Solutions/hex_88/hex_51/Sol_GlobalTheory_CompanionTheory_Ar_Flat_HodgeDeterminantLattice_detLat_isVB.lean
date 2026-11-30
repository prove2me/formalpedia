-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.detLat_isVB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:22.675128+00:00
-- url     : https://prove2.me/submissions/8b4d5e13-b92c-427b-b0b2-279fe8e9cc11

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
theorem _root_.solution {L : Lat ξ F} {W : Submodule Ω F} (hL : L.IsVB r W) {u : Fin r → F}
    (hu : LinearIndependent Ω u) (hsp : Submodule.span Ω (Set.range u) = W) : (detLat L u).IsVB 1 ⊤ := by
  intro p _
  obtain ⟨U, hU, b, hb, h⟩ := hL p trivial
  have h1 : ∀ i, b i ∈ Submodule.span Ω (Set.range u) := fun i => by
    rw [hsp, ← hb]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (h1 i)
  have h2 : ∀ q : Cpt ξ, q.1 ∈ U → (detLat L u).IsGenAt q (Matrix.of A).det := fun q hq =>
    detLat_of_frame hu (by simpa only [Matrix.of_apply, hA] using h q trivial hq)
  refine ⟨U, hU, fun _ => (Matrix.of A).det, ?_, fun q _ hq => ⟨?_, ?_⟩⟩
  · rw [Set.range_const, eq_top_iff]
    exact fun y _ => Submodule.mem_span_singleton.2 ⟨y / (Matrix.of A).det, div_mul_cancel₀ _ (h2 p hU).1⟩
  · rw [linearIndependent_unique_iff]
    exact (h2 q hq).1
  · rw [Set.range_const]
    exact (h2 q hq).2
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
