-- Prove2me | solution 1 for AlgebraicGeometry.smooth_affine_chart_with_star
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:45:43.844925+00:00
-- url     : https://prove2.me/submissions/a45bcb25-7cde-4870-820f-f9994c506194

import Mathlib
import Definitions.hex_33.hex_84.Def_AlgebraicGeometry_Scheme_Hom_SmoothLocalEtaleAffineCharts
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.smooth_affine_chart_with_star`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace SmoothDimensionBounds

open TensorProduct IsLocalRing TopologicalSpace Topology

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem spanFinrank_maximalIdeal_le_finrank_kaehler
    (L P : Type u) [dimensionInst1 : CommRing L] [dimensionInst2 : CommRing P] [dimensionInst3 : Algebra L P] [dimensionInst4 : IsLocalRing P] [dimensionInst5 : IsNoetherianRing P]
    [dimensionInst6 : Algebra.FormallySmooth L P] [dimensionInst7 : Module.Free P Ω[P⁄L]] [dimensionInst8 : Module.Finite P Ω[P⁄L]]
    [dimensionInst9 : Algebra.FormallySmooth L (ResidueField P)] :
    (maximalIdeal P).spanFinrank ≤ Module.finrank P Ω[P⁄L] := by
  have hker : RingHom.ker (algebraMap P (ResidueField P)) = maximalIdeal P := ker_residue
  have hfg : (RingHom.ker (algebraMap P (ResidueField P))).FG :=
    (isNoetherianRing_iff_ideal_fg P).mp ‹_› _
  have hbot : maximalIdeal (ResidueField P) ≤
      RingHom.ker (algebraMap (ResidueField P) (ResidueField P)) := by
    rw [maximalIdeal_eq_bot]
    exact bot_le

  have hinj : Function.Injective (KaehlerDifferential.cotangentComplexBaseChange L
      (ResidueField P) P (ResidueField P)) :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange (R := L)
      (S := ResidueField P) P (ResidueField P) residue_surjective hfg hbot).mp ‹_›
  haveI dimensionInst41 : Module.Free (ResidueField P)
      (ResidueField P ⊗[P] (RingHom.ker (algebraMap P (ResidueField P)))) :=
    Module.Free.of_divisionRing _ _
  have h1 : Module.finrank (ResidueField P)
        (ResidueField P ⊗[P] (RingHom.ker (algebraMap P (ResidueField P)))) ≤
      Module.finrank (ResidueField P) (ResidueField P ⊗[P] Ω[P⁄L]) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : Module.finrank (ResidueField P) (ResidueField P ⊗[P] Ω[P⁄L]) =
      Module.finrank P Ω[P⁄L] := by
    let b := Module.Free.chooseBasis P Ω[P⁄L]
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (ResidueField P) b),
      Module.finrank_eq_card_basis b]

  have h3 : (maximalIdeal P).spanFinrank = Module.finrank (ResidueField P)
        (ResidueField P ⊗[P] (RingHom.ker (algebraMap P (ResidueField P)))) := by
    rw [Module.finrank_eq_spanFinrank_of_free,
      TensorProduct.spanFinrank_top_eq_of_residueField _ hfg, hker]
  rw [h3, ← h2]
  exact h1

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ringKrullDim_le_finrank_kaehler
    (L P : Type u) [dimensionInst10 : CommRing L] [dimensionInst11 : CommRing P] [dimensionInst12 : Algebra L P] [dimensionInst13 : IsLocalRing P] [dimensionInst14 : IsNoetherianRing P]
    [dimensionInst15 : Algebra.FormallySmooth L P] [dimensionInst16 : Module.Free P Ω[P⁄L]] [dimensionInst17 : Module.Finite P Ω[P⁄L]]
    [dimensionInst18 : Algebra.FormallySmooth L (ResidueField P)] :
    ringKrullDim P ≤ Module.finrank P Ω[P⁄L] :=
  (ringKrullDim_le_spanFinrank_maximalIdeal P).trans
    (by exact_mod_cast spanFinrank_maximalIdeal_le_finrank_kaehler L P)

section PerfectBase

variable {L : Type u} [dimensionInst19 : Field L] {B : Type u} [dimensionInst20 : CommRing B] [dimensionInst21 : Algebra L B]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ringKrullDim_localization_le [dimensionInst22 : PerfectField L] (n : ℕ)
    [dimensionInst23 : Algebra.IsStandardSmoothOfRelativeDimension n L B] (m : Ideal B) [dimensionPrime : m.IsPrime] :
    ringKrullDim (Localization.AtPrime m) ≤ n := by
  classical

  haveI dimensionInst42 : Algebra.IsStandardSmooth L B :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  haveI dimensionInst43 : Algebra.FiniteType L B := inferInstance
  haveI dimensionInst44 : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing L B
  haveI dimensionInst45 : Nontrivial B := ⟨⟨0, 1, fun h => Ideal.IsPrime.ne_top' (I := m)
    (Ideal.eq_top_of_isUnit_mem _ m.zero_mem (by rw [h]; exact isUnit_one))⟩⟩
  haveI dimensionInst46 : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ ‹_›

  haveI dimensionInst47 : Algebra.FormallySmooth B (Localization.AtPrime m) := .of_isLocalization m.primeCompl
  haveI dimensionInst48 : Algebra.FormallySmooth L (Localization.AtPrime m) := .comp L B _

  let b := Module.Free.chooseBasis B Ω[B⁄L]
  let bm : Module.Basis _ (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] :=
    b.ofIsLocalizedModule (Localization.AtPrime m) m.primeCompl
      (KaehlerDifferential.map L L B (Localization.AtPrime m))
  haveI dimensionInst49 : Module.Free (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] := .of_basis bm
  haveI dimensionInst50 : Module.Finite (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] := .of_basis bm
  have hrank : Module.finrank (Localization.AtPrime m) Ω[Localization.AtPrime m⁄L] = n := by
    have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := L)
      (S := B) n
    rw [Module.Free.rank_eq_card_chooseBasisIndex, Cardinal.mk_fintype] at h
    rw [Module.finrank_eq_card_basis bm]
    exact_mod_cast h

  haveI dimensionInst51 : Algebra.EssFiniteType L (ResidueField (Localization.AtPrime m)) :=
    .comp L (Localization.AtPrime m) _
  haveI dimensionInst52 : Algebra.FormallySmooth L (ResidueField (Localization.AtPrime m)) :=
    Algebra.FormallySmooth.of_perfectField
  rw [← hrank]
  exact ringKrullDim_le_finrank_kaehler L _

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ringKrullDim_le_of_perfectField [dimensionInst24 : PerfectField L] (n : ℕ)
    [dimensionInst25 : Algebra.IsStandardSmoothOfRelativeDimension n L B] : ringKrullDim B ≤ n := by
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro m hm
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact ringKrullDim_localization_le (L := L) n m

end PerfectBase

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ringKrullDim_le_of_faithfullyFlat (R S : Type u) [dimensionInst26 : CommRing R] [dimensionInst27 : CommRing S] [dimensionInst28 : Algebra R S]
    [dimensionInst29 : Module.FaithfullyFlat R S] : ringKrullDim R ≤ ringKrullDim S := by
  change (⨆ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞)) ≤ _
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hPo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) l.last.asIdeal
  obtain ⟨L', hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown (S := S) l P
  calc ((l.length : WithBot ℕ∞)) = L'.length := by rw [hlen]
    _ ≤ Order.krullDim (PrimeSpectrum S) := Order.LTSeries.length_le_krullDim L'

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ringKrullDim_le_of_isStandardSmoothOfRelativeDimension
    {K : Type u} [dimensionInst30 : Field K] {B : Type u} [dimensionInst31 : CommRing B] [dimensionInst32 : Algebra K B] (n : ℕ)
    [dimensionInst33 : Algebra.IsStandardSmoothOfRelativeDimension n K B] : ringKrullDim B ≤ n := by
  let L := AlgebraicClosure K
  have h1 : ringKrullDim (L ⊗[K] B) ≤ n := ringKrullDim_le_of_perfectField (L := L) n
  have h2 : ringKrullDim B ≤ ringKrullDim (B ⊗[K] L) := ringKrullDim_le_of_faithfullyFlat B _
  have h3 : ringKrullDim (B ⊗[K] L) = ringKrullDim (L ⊗[K] B) :=
    ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm K B L).toRingEquiv
  exact h2.trans (h3 ▸ h1)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem ringKrullDim_le_of_ringHom {R S : Type u} [dimensionInst34 : CommRing R] [dimensionInst35 : CommRing S] (hR : IsField R)
    (φ : R →+* S) (n : ℕ) (hφ : φ.IsStandardSmoothOfRelativeDimension n) :
    ringKrullDim S ≤ n := by
  letI dimensionInst57 := hR.toField
  letI dimensionInst58 := φ.toAlgebra
  haveI dimensionInst53 : Algebra.IsStandardSmoothOfRelativeDimension n R S := hφ
  exact ringKrullDim_le_of_isStandardSmoothOfRelativeDimension (K := R) n

section Sober

attribute [local instance] specializationOrder

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem topologicalKrullDim_le_of_forall_exists_isOpenEmbedding {X : Type u} [dimensionInst36 : TopologicalSpace X]
    [dimensionInst37 : QuasiSober X] [dimensionInst38 : T0Space X] (n : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (U : Type u) (_ : TopologicalSpace U) (g : U → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim U ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨U, _, g, hg, ⟨y, rfl⟩, hU⟩ := h x
  haveI dimensionInst54 : QuasiSober U := hg.quasiSober
  haveI dimensionInst55 : T0Space U := hg.isEmbedding.t0Space
  rw [hg.coheight_eq (x := y)]
  calc (↑(Order.coheight y) : WithBot ℕ∞) ≤ Order.krullDim U := Order.coheight_le_krullDim _
    _ = topologicalKrullDim U :=
        (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U))).symm
    _ ≤ n := hU

end Sober

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem topologicalKrullDim_le {K : Type u} [dimensionInst39 : Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [dimensionInst40 : SmoothOfRelativeDimension n f] :
    topologicalKrullDim X ≤ n := by
  refine topologicalKrullDim_le_of_forall_exists_isOpenEmbedding (X := X) n fun x => ?_
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  refine ⟨↥V, inferInstance, Subtype.val, V.2.isOpenEmbedding_subtypeVal, ⟨⟨x, hxV⟩, rfl⟩, ?_⟩

  have hU' : U = ⊤ := by
    haveI dimensionInst56 : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hx : f.base x ∈ U := e hxV
    rwa [Subsingleton.elim y (f.base x)]
  subst hU'
  have hK : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv

  have hring : ringKrullDim Γ(X, V) ≤ n := ringKrullDim_le_of_ringHom hK _ n hf
  have hSpec : topologicalKrullDim (Spec Γ(X, V)) ≤ n := by
    change topologicalKrullDim (PrimeSpectrum Γ(X, V)) ≤ n
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph] at hSpec
  exact hSpec

end SmoothDimensionBounds

private theorem smooth_affine_topologicalDim_le
    {K : Type u} [hK : Field K] {W : Scheme.{u}} [hAffine : IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d g] : topologicalKrullDim W ≤ d := by
  exact SmoothDimensionBounds.topologicalKrullDim_le g d

private theorem smooth_affine_satisfies_star
    {K : Type u} [hK : Field K] {W : Scheme.{u}} [hAffine : IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d g] : g.traceStarCondition d := by
  have hdim := smooth_affine_topologicalDim_le g d
  letI hTopIso : IsIso ((⊤ : W.Opens).ι) := by
    change IsIso W.topIso.hom
    infer_instance
  letI hSmoothTop : SmoothOfRelativeDimension d ((⊤ : W.Opens).ι ≫ g) := by
    have h : SmoothOfRelativeDimension (0 + d) ((⊤ : W.Opens).ι ≫ g) := inferInstance
    simpa only [zero_add] using h
  letI hSmoothTopPlain : Smooth ((⊤ : W.Opens).ι ≫ g) := hSmoothTop.smooth
  letI hLfpTop : LocallyOfFinitePresentation ((⊤ : W.Opens).ι ≫ g) := inferInstance
  refine ⟨⊤, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro y
    exact (topologicalKrullDim_subspace_le W {x : W | g x = y ∧ x ∈ (⊤ : W.Opens)}).trans hdim
  · intro y ⟨x, hx, hnot⟩
    exact False.elim (hnot (by simp))

open AlgebraicGeometry in

/-- A smooth scheme of dimension $d$ is locally étale over $\mathbb A^d$ and satisfies $(*)_d$ -/
theorem _root_.solution
    {K : Type u} [hK : Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d f] (x : X) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V)
      (a : Spec Γ(X, V) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) K))),
      x ∈ V ∧ Etale a ∧
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) =
        hV.fromSpec ≫ f ∧
      (hV.fromSpec ≫ f).traceStarCondition d := by
  obtain ⟨U, hU, V, hV, hx, e, hst⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  have hUtop : U = ⊤ :=
    eq_top_iff.2 fun y _ => (Subsingleton.elim (f x) y) ▸ e hx
  subst hUtop
  obtain ⟨g, hgC, hg⟩ := RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hst
  let r := (Scheme.ΓSpecIso (CommRingCat.of K)).symm
  let μ := MvPolynomial.mapEquiv (σ := Fin d) r.commRingCatIsoToRingEquiv
  let a := g.comp μ.toRingHom
  have ha : a.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective μ.bijective) hg
  have hbase : hU.fromSpec = Spec.map r.hom := by
    apply (cancel_mono ((Spec (CommRingCat.of K)).toSpecΓ)).mp
    rw [hU.fromSpec_toSpecΓ]
    change _ = Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ _
    rw [SpecMap_ΓSpecIso_inv_toSpecΓ]
    simp
  have hchart : Etale (Spec.map (CommRingCat.ofHom a)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ha
  have hring :
      CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)) ≫ CommRingCat.ofHom a =
        r.hom ≫ f.appLE ⊤ V e := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    change g (μ (algebraMap K (MvPolynomial (Fin d) K) z)) = (f.appLE ⊤ V e).hom (r.hom z)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    exact congrArg (fun h : _ →+* _ => h (r.hom z)) hgC
  have hcomm : Spec.map (CommRingCat.ofHom a) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = hV.fromSpec ≫ f := by
    rw [← Spec.map_comp, hring, Spec.map_comp, ← hbase, IsAffineOpen.SpecMap_appLE_fromSpec]
  letI hOpenSmooth : SmoothOfRelativeDimension 0 hV.fromSpec := inferInstance
  letI hLocalSmooth : SmoothOfRelativeDimension d (hV.fromSpec ≫ f) := by
    have h : SmoothOfRelativeDimension (0 + d) (hV.fromSpec ≫ f) := inferInstance
    simpa only [zero_add] using h
  exact ⟨V, hV, Spec.map (CommRingCat.ofHom a), hx, hchart, hcomm,
    smooth_affine_satisfies_star (hV.fromSpec ≫ f) d⟩
end

end
