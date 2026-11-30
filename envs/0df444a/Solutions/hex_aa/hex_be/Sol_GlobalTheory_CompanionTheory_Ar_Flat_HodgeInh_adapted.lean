-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:57:10.256002+00:00
-- url     : https://prove2.me/submissions/6085b4f2-f87b-4ecb-acad-b9245c28442e

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_mem_eigSp_actH
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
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
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution (σ' : E →+* Ω) (hω : ω - bar ω ≠ 0) (h : ∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) :
    IsAdapted (actH σ bar) σ (p := 1) (q := 0) (fun _ => 1) Fin.elim0 (fun _ => (1, 0)) ∧
    IsAdapted (actH σ bar) σ' (p := 0) (q := 1) Fin.elim0 (fun _ => 1) (fun _ => (0, LinearMap.id)) ∧
    ¬ ∃ u, IsAdapted (actH σ bar) σ (p := 0) (q := 1) Fin.elim0 (fun _ => 1) u := by
  refine ⟨⟨fun _ => (mem_eigSp_actH σ bar ω hω _).2 rfl, fun _ => rfl, fun j => j.elim0⟩,
    ⟨fun _ => HT.LatBasic.mem_eigSp.2 fun a => by simp [actH_apply, chi, h], fun i => i.elim0,
      fun j => ⟨rfl, fun j' => by simp [Subsingleton.elim j j']⟩⟩, ?_⟩
  rintro ⟨u, h1, -, h3⟩
  have := (h3 0).2 0
  rw [(mem_eigSp_actH σ bar ω hω _).1 (h1 _)] at this
  simp at this
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
