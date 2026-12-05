-- Prove2me | solution 1 for WeilConjectures.Etale.HL.topologicalKrullDim_fiber_elemFib_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:39:18.226159+00:00
-- url     : https://prove2.me/submissions/02eea89b-71a1-4982-8397-3b62940449ca

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib
import Theorems.hex_5d.hex_a5.Thm_WeilConjectures_Etale_RfShriek_eq_of_specializes_of_isIntegralHom
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HL.topologicalKrullDim_fiber_elemFib_le_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Polynomial
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

namespace WeilConjectures.Etale.HL.FiberDim

attribute [local instance] specializationOrder

theorem krullDim_fiber_polynomial_le_one {B : Type} [CommRing B] (p : PrimeSpectrum B) :
    Order.krullDim (PrimeSpectrum.comap (algebraMap B B[X]) ⁻¹' {p}) ≤ 1 := by
  rw [Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber B B[X] p),
    ← ringKrullDim, ← ringKrullDim_eq_of_ringEquiv
      (polyEquivTensor B (p.asIdeal.ResidueField)).toRingEquiv]
  have : Ring.KrullDimLE 1 (p.asIdeal.ResidueField)[X] := inferInstance
  exact_mod_cast Ring.krullDimLE_iff.1 this

theorem no_chain_of_chart {B : Type} [CommRing B] (s : Spec (CommRingCat.of B))
    (c : Spec (CommRingCat.of B[X]) ⟶ P1 B) [IsOpenImmersion c]
    (hc : c ≫ P1.π B = Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])))
    {z₀ z₁ z₂ : P1 B} (h₁₀ : z₁ ⤳ z₀) (h₂₁ : z₂ ⤳ z₁) (n₁₀ : z₁ ≠ z₀) (n₂₁ : z₂ ≠ z₁)
    (hs₀ : P1.π B z₀ = s) (hs₁ : P1.π B z₁ = s) (hs₂ : P1.π B z₂ = s)
    (hr : z₀ ∈ Set.range c) : False := by
  have ho : IsOpen (Set.range c) := c.isOpenEmbedding.isOpen_range
  have hr₁ : z₁ ∈ Set.range c := h₁₀.mem_open ho hr
  have hr₂ : z₂ ∈ Set.range c := h₂₁.mem_open ho hr₁
  obtain ⟨u₀, rfl⟩ := hr
  obtain ⟨u₁, rfl⟩ := hr₁
  obtain ⟨u₂, rfl⟩ := hr₂
  have hi := c.isOpenEmbedding.isInducing
  have k₁₀ : @LE.le (PrimeSpectrum B[X]) _ u₁ u₀ := (PrimeSpectrum.le_iff_specializes _ _).2 (hi.specializes_iff.1 h₁₀)
  have k₂₁ : @LE.le (PrimeSpectrum B[X]) _ u₂ u₁ := (PrimeSpectrum.le_iff_specializes _ _).2 (hi.specializes_iff.1 h₂₁)
  have m₁₀ : u₁ ≠ u₀ := fun h ↦ n₁₀ (by rw [h])
  have m₂₁ : u₂ ≠ u₁ := fun h ↦ n₂₁ (by rw [h])
  have hover : ∀ u : Spec (CommRingCat.of B[X]), P1.π B (c u) = s →
      u ∈ PrimeSpectrum.comap (algebraMap B B[X]) ⁻¹' {s} := by
    intro u hu
    rw [← Scheme.Hom.comp_apply, hc, Spec.map_apply] at hu
    exact hu
  let v : ∀ u : Spec (CommRingCat.of B[X]), P1.π B (c u) = s →
      ↥(PrimeSpectrum.comap (algebraMap B B[X]) ⁻¹' {s}) := fun u hu ↦ ⟨u, hover u hu⟩
  have hdim := krullDim_fiber_polynomial_le_one (B := B) s
  rw [Order.krullDim_le_one_iff] at hdim
  rcases hdim (v u₁ hs₁) with hmin | hmax
  · have : v u₂ hs₂ ≤ v u₁ hs₁ := k₂₁
    exact m₂₁ (congrArg Subtype.val (le_antisymm this (hmin this)))
  · have : v u₁ hs₁ ≤ v u₀ hs₀ := k₁₀
    exact m₁₀ (congrArg Subtype.val (le_antisymm this (hmax this)))

end WeilConjectures.Etale.HL.FiberDim

attribute [local instance] specializationOrder

open WeilConjectures.Etale.HL.FiberDim in
open WeilConjectures WeilConjectures.Etale WeilConjectures.Etale.HL in

/-- Fibres of an elementary fibration have dimension at most one -/
theorem _root_.solution {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e]
    (s : Spec (CommRingCat.of B)) :
    topologicalKrullDim ↥((e ≫ D.f).base ⁻¹' {s}) ≤ 1 := by
  set g := e ≫ D.f with hg
  have key : topologicalKrullDim (g.fiber s) ≤ 1 := by
    unfold topologicalKrullDim
    rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := g.fiber s)),
      Order.krullDim_le_one_iff]
    intro x
    by_contra hx
    simp only [not_or, not_isMin_iff, not_isMax_iff] at hx
    obtain ⟨⟨a, hax⟩, ⟨b, hxb⟩⟩ := hx

    let ψ : g.fiber s → P1 B := fun y ↦ D.π (e (g.fiberι s y))
    have hψc : Continuous ψ :=
      D.π.continuous.comp (e.continuous.comp (g.fiberι s).continuous)
    have hfib : ∀ y, P1.π B (ψ y) = s := by
      intro y
      have h1 : g (g.fiberι s y) = s := by
        have : g.fiberι s y ∈ Set.range (g.fiberι s) := ⟨y, rfl⟩
        rw [Scheme.Hom.range_fiberι] at this
        exact this
      have h1' : (e ≫ D.f) (g.fiberι s y) = s := h1
      rw [Scheme.Hom.comp_apply, ← D.fac, Scheme.Hom.comp_apply] at h1'
      exact h1'
    have hinj : ∀ {y₁ y₂ : g.fiber s}, y₁ ⤳ y₂ → ψ y₁ = ψ y₂ → y₁ = y₂ := by
      intro y₁ y₂ h heq
      have h' : e (g.fiberι s y₁) ⤳ e (g.fiberι s y₂) :=
        (h.map (g.fiberι s).continuous).map e.continuous
      have h2 := WeilConjectures.Etale.RfShriek.eq_of_specializes_of_isIntegralHom D.π h' heq
      exact (g.fiberι s).isEmbedding.injective (e.isOpenEmbedding.injective h2)
    have hxa : x ⤳ a := hax.le
    have hbx : b ⤳ x := hxb.le
    have nxa : ψ x ≠ ψ a := fun h ↦ hax.ne (hinj hxa h).symm
    have nbx : ψ b ≠ ψ x := fun h ↦ hxb.ne (hinj hbx h).symm
    rcases P1.mem_range B (ψ a) with hU | hV
    · exact no_chain_of_chart s (P1.ιU B) (P1.ιU_π B) (hxa.map hψc) (hbx.map hψc) nxa nbx
        (hfib a) (hfib x) (hfib b) hU
    · exact no_chain_of_chart s (P1.ιV B) (P1.ιV_π B) (hxa.map hψc) (hbx.map hψc) nxa nbx
        (hfib a) (hfib x) (hfib b) hV
  have hh := IsHomeomorph.topologicalKrullDim_eq _ (g.fiberHomeo s).isHomeomorph
  rw [hh] at key
  exact key

end
