-- Prove2me | solution 1 for GlobalTheory.CompRed.mem_sSup_irrRep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:48.990607+00:00
-- url     : https://prove2.me/submissions/ce3498ee-66a2-47ab-a5ce-244381433fb3

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_ab.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruence
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPeterssonStatement
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Theorems.hex_8b.hex_4a.Thm_GlobalTheory_CompRed_rt_mem_AFall
import Theorems.hex_de.hex_2f.Thm_GlobalTheory_IsotOrth_orbit_finite
import Theorems.hex_c0.hex_e2.Thm_GlobalTheory_SpanIsot_mem_sSup_irr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompRed
open GlobalTheory.CoefDuty
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (B : (GAf L n → a.W) →ₗ⋆[ℂ] (GAf L n → a.W) →ₗ[ℂ] ℂ), GlobalTheory.CoefDuty.IsPetersson a B → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g})) → ∀ x ∈ NG.AFall L n a.ρ, x ∈ sSup {S | NG.IsIrrRep a.ρ S} := by
  intro L _ _ _ n a B hB hfin x hx
  classical
  have hG : GlobalTheory.TypeOrthogonality.Good a.ρ B := hB
  set C := NG.AFall L n a.ρ with hCdef
  let ρ := rtHom L n a.W
  have hρ : ∀ h f, ρ h f = NG.rt L n h f := fun _ _ => rfl
  have h1 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z := by
    intro x _ y _ z _ c; simp
  have h2 : ∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x) := fun x hx y hy => (hG x hx y hy).1
  have h3 : ∀ x ∈ C, x ≠ 0 → 0 < (B x x).re := fun x hx h => (hG x hx x hx).2.1 h
  have h4 : ∀ h, ∀ x ∈ C, ρ h x ∈ C := fun h x hx => rt_mem_AFall h hx
  obtain ⟨N, hN, hxN⟩ := hx.2
  let core := GlobalTheory.IsotOrth.coreOf C (fun x y => B x y) h1 h2 h3
  letI : NormedAddCommGroup C := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  let ρC := GlobalTheory.IsotOrth.rhoC ρ C h4
  have hρC : ∀ g (c : C), ((ρC g c : C) : GAf L n → a.W) = NG.rt L n g c := fun g c => rfl
  have hunit : ∀ g (x y : C), inner ℂ (ρC g x) (ρC g y) = inner ℂ x y :=
    fun g x y => (hG x x.2 y y.2).2.2 g
  let F : Submodule ℂ C :=
    { carrier := {v | ∀ k ∈ GlobalTheory.IsotOrth.congSub L n N, ρC k v = v}
      zero_mem' := fun k _ => map_zero _
      add_mem' := fun ha hb k hk => by rw [map_add, ha k hk, hb k hk]
      smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk] }
  haveI := hfin N hN
  let ι : F →ₗ[ℂ] ↥(Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}) :=
    (C.subtype.comp F.subtype).codRestrict _ (fun w => Submodule.subset_span ⟨w.1.2, fun κ hκ g => by
      have := congrArg Subtype.val (w.2 κ hκ)
      exact congrFun this g⟩)
  have hι : Function.Injective ι := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  haveI : FiniteDimensional ℂ F := FiniteDimensional.of_injective ι hι
  have hF : ∀ v, v ∈ F ↔ ∀ k ∈ GlobalTheory.IsotOrth.congSub L n N, ρC k v = v := fun v => Iff.rfl
  have horb : ∀ y : C, ((fun k => ρC k y) '' (GlobalTheory.IsotOrth.congSub L n N : Set (GAf L n))).Finite := by
    intro y
    obtain ⟨N', hN', hy⟩ := y.2.2
    refine (GlobalTheory.IsotOrth.orbit_finite ρC hN' y (fun κ hκ => Subtype.ext (funext fun g => hy κ hκ g))).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk.1, rfl⟩
  have hmem := GlobalTheory.SpanIsot.mem_sSup_irr ρC hunit _ F hF horb ⟨x, hx⟩
    (fun κ hκ => Subtype.ext (funext fun g => hxN κ hκ g))
  have hle : sSup {W | GlobalTheory.SpanIsot.IrrSub ρC W} ≤ (sSup {S | NG.IsIrrRep a.ρ S}).comap C.subtype := by
    refine sSup_le fun W hW => ?_
    rw [← Submodule.map_le_iff_le_comap]
    obtain ⟨hW0, hWs, hWi⟩ := hW
    refine le_sSup ⟨⟨Submodule.map_subtype_le _ _, ?_⟩, ?_, ?_⟩
    · rintro h _ ⟨w, hw, rfl⟩
      exact ⟨ρC h w, hWs h w hw, rfl⟩
    · intro h
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      have : ((w : C) : GAf L n → a.W) ∈ W.map C.subtype := ⟨w, hw, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hw0 (Subtype.ext this)
    · intro W' hW' hW'W
      have hs : GlobalTheory.SpanIsot.Stab ρC (W'.comap C.subtype) := fun g c hc => by
        show ((ρC g c : C) : GAf L n → a.W) ∈ W'
        rw [hρC]
        exact hW'.stable g _ hc
      have hle' : W'.comap C.subtype ≤ W := by
        intro c hc
        obtain ⟨w, hw, e⟩ := hW'W hc
        have : w = c := Subtype.ext e
        rw [← this]
        exact hw
      rcases hWi _ hle' hs with h | h
      · left
        rw [eq_bot_iff]
        intro a ha
        obtain ⟨w, _, rfl⟩ := hW'W ha
        have : w ∈ W'.comap C.subtype := ha
        rw [h, Submodule.mem_bot] at this
        rw [Submodule.mem_bot, this]
        rfl
      · right
        refine le_antisymm hW'W ?_
        rintro _ ⟨w, hw, rfl⟩
        have : w ∈ W'.comap C.subtype := by rw [h]; exact hw
        exact this
  exact hle hmem
