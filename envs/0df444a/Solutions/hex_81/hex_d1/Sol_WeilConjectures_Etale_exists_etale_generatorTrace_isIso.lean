-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_generatorTrace_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:58:38.878325+00:00
-- url     : https://prove2.me/submissions/cb4fa08b-2af1-4aa9-832c-842a1a0ff6ad

import Mathlib
import Theorems.hex_e3.hex_a0.Thm_WeilConjectures_Etale_chartDatum_cover
import Theorems.hex_bc.hex_0e.Thm_WeilConjectures_Etale_exists_chart_traceIso
import Theorems.hex_27.hex_2a.Thm_WeilConjectures_Etale_exists_etalePoint_of_etale_algClosed
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model
import Theorems.hex_2c.hex_12.Thm_WeilConjectures_Etale_exists_locallyProjective_model_of_finite
import Theorems.hex_c2.hex_9a.Thm_WeilConjectures_Etale_generatorTrace_isIso_of_fibre
import Theorems.hex_19.hex_56.Thm_WeilConjectures_Etale_relativeChartAt_fibre_isIso

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_generatorTrace_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Around a closed point there is an étale neighbourhood on which the trace is an isomorphism -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (x : V) (hx : IsClosed ({x} : Set V)) :
    ∃ (W : Scheme.{0}) (b : W ⟶ V) (_ : Etale b) (y : W), b y = x ∧ ∀ ν, IsIso (tr (b ≫ a) ν) := by

  obtain ⟨W, ι, hιo, ⟨D⟩, hxW⟩ := chartDatum_cover K d j p (a.base x)
  haveI := hιo
  haveI := D.flat; haveI := D.lofp; haveI := D.lqf; haveI := D.fin; haveI := D.noeth
  let i₁ := pullback.fst a ι
  let a' := pullback.snd a ι
  obtain ⟨w, hw⟩ := hxW
  obtain ⟨x', hx'₁, -⟩ := Scheme.Pullback.exists_preimage_pullback x w hw.symm
  have hx' : IsClosed ({x'} : Set ↥(pullback a ι)) := by
    have : ({x'} : Set ↥(pullback a ι)) = i₁.base ⁻¹' {x} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ hx'₁, fun h ↦ i₁.isOpenEmbedding.injective (h.trans hx'₁.symm)⟩
    rw [this]
    exact hx.preimage i₁.base.hom.continuous
  haveI : SmoothOfRelativeDimension d (ι ≫ j ≫ p) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (ι ≫ j ≫ p))
  haveI : SmoothOfRelativeDimension d (a' ≫ ι ≫ j ≫ p) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (a' ≫ ι ≫ j ≫ p))

  obtain ⟨B, _, _, _, U₀, _, _, toX, _, toS, _, xB, u, _, _, hu, y, hy, hfac, hS, hall⟩ :=
    exists_chart_traceIso (𝟙 (Spec (.of K))) d hd (a' ≫ ι ≫ j ≫ p) x' hx'
  have hS' : toS = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by simpa using hS

  have hBet : Etale (Spec.map (CommRingCat.ofHom (algebraMap K B))) := hS' ▸ inferInstance
  obtain ⟨φ, hφet, pt, hpt⟩ := exists_etalePoint_of_etale_algClosed hBet (xB.base y)

  haveI : SmoothOfRelativeDimension d xB := by
    have := relativePolynomial_smooth B d
    rw [← hu]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
      (u ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B)))))
  haveI : SmoothOfRelativeDimension d (toX ≫ a' ≫ ι ≫ j ≫ p) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (toX ≫ a' ≫ ι ≫ j ≫ p))
  haveI : Smooth (toX ≫ a' ≫ ι ≫ j ≫ p) := SmoothOfRelativeDimension.smooth d _
  haveI : IsReduced U₀ := isReduced_of_smooth_of_field (toX ≫ a' ≫ ι ≫ j ≫ p)
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨aB, haB, haBp⟩ := exists_finite_locallyProjective_model K
    (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B))) u
  haveI : IsFinite aB.p := haB
  let C := relativePolynomialModel K B d
  have hC : LocallyProjective K C.p := relativePolynomialModel_locallyProjective K B d
  obtain ⟨c₀, hc₀⟩ := exists_locallyProjective_model_of_finite K
    (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))) (u ≫ C.j) C.p hC
  let c : Model xB := { P := c₀.P, j := c₀.j, p := c₀.p, fac := by rw [c₀.fac, Category.assoc, C.fac, hu] }
  have hc : LocallyProjective K c.p := hc₀

  obtain ⟨Xs, vX, us, fs, aus, Cs, cs, vPc, _, _, _, _, _, _, haus, hCs, hcs, hus, hJc, hPc, hiso⟩ :=
    relativeChartAt_fibre_isIso ℓ hℓ φ d u hu aB haBp C hC c hc (hall ℓ hℓ aB haBp C hC c hc)
  have hpb : IsPullback vX fs xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    have h := hJc.paste_vert hPc
    rwa [cs.fac, c.fac] at h
  haveI : Etale vX := MorphismProperty.of_isPullback hpb.flip hφet
  obtain ⟨ys, hys₁, -⟩ := Scheme.Pullback.exists_preimage_pullback y pt hpt.symm
  let ys' := hpb.isoPullback.inv.base ys
  have hys : vX.base ys' = y := by
    rw [← hys₁, ← IsPullback.isoPullback_inv_fst hpb]
    exact (Scheme.Hom.comp_apply _ _ _).symm

  let g : Xs ⟶ W := vX ≫ toX ≫ a'
  let b : Xs ⟶ V := vX ≫ toX ≫ i₁
  have hba : b ≫ a = g ≫ ι := by
    simp only [b, g, Category.assoc]
    rw [pullback.condition]
  have hfs : fs = g ≫ ι ≫ j ≫ p := by
    have h1 : fs ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) =
        fs := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : φ.toRingHom.comp (algebraMap K B) = RingHom.id K := by ext k; exact φ.commutes k
      rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    rw [← h1, ← Category.assoc fs, ← hpb.w, Category.assoc, ← hS', ← hfac]
    simp only [g, Category.assoc]
  haveI : IsAffine Xs := IsAffine.of_isIso hpb.isoPullback.hom
  refine ⟨Xs, b, inferInstance, ys', ?_, fun ν ↦ ?_⟩
  · change i₁ (toX (vX ys')) = x
    rw [hys, hy, hx'₁]
  · haveI : LocallyQuasiFinite g := WeilConjectures.Etale.locallyQuasiFinite_of_etale g
    have hg := generatorTrace_isIso_of_fibre ℓ hℓ d hd j p hp tr htrans hchart ι D g us aus haus Cs hCs cs hcs hus hiso hfs ν
    have key : ∀ (e₁ e₂ : Xs ⟶ U) [Etale e₁] [Etale e₂], e₁ = e₂ → IsIso (tr e₂ ν) → IsIso (tr e₁ ν) := by
      rintro e₁ e₂ _ _ rfl h
      exact h
    exact key _ _ hba hg

end WeilConjectures.Etale
end

end
