-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P05.calculus_from_continuous_metric
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:50:36.65935+00:00
-- url     : https://prove2.me/submissions/7287268d-eae3-47b8-9100-3342fddbb6d8

import Theorems.hex_73.hex_8b.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_multiplication_calculus
import Theorems.hex_0d.hex_59.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_unitary_transport
import Theorems.hex_d2.hex_38.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_first_properties
import Theorems.hex_b3.hex_bc.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_coincidence_properties

noncomputable section

set_option linter.unusedSectionVars false

open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace InnerProduct CompactlySupported
local notation "symbolIndicator" => QAlgorithms.Papers.Independent.Claimed50.P05.indicator
local notation "Sym" => QAlgorithms.Papers.Independent.Claimed50.P05.Symbol
open QAlgorithms.Papers.Independent.Claimed50.P05

namespace ContinuousMetricProof

variable {k X H : Type*} [RCLike k] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => inner k x y

variable (L : C(X, k) → H →L[k] H) (hL : ContinuousHom L)
include hL

private lemma adjoint_eq (f : C(X, k)) : L (star f) = (L f)† := by
  ext1 y
  apply ext_inner_left k
  intro x
  have hy : (y, L (star f) y) ∈ boundedGraph (L (star f)) := rfl
  rw [hL.2.2.2.2 f] at hy
  exact (hy x (L f x) rfl).trans (ContinuousLinearMap.adjoint_inner_right (L f) x y).symm

private def orbitMap (x : H) : C(X, k) →ₗ[k] H where
  toFun f := L f x
  map_add' f g := congrArg (fun T : H →L[k] H => T x) (hL.2.2.2.1 f g).1
  map_smul' c f := congrArg (fun T : H →L[k] H => T x) (hL.2.2.1 c f)

private def rmkFunctional (x : H) : (X →C_c ℝ) →ₚ[ℝ] ℝ := by
  let e := ContinuousMap.realToRCLikeStarAlgHom X k
  have hpos : ∀ f : X →C_c ℝ, 0 ≤ f → 0 ≤ RCLike.re ⟪x, L (e f.toContinuousMap) x⟫ := by
    intro f hf
    let g : C(X, k) := ⟨fun z => (Real.sqrt (f z) : k),
      RCLike.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
    have hf' : e f.toContinuousMap = star g * g := by
      ext z
      have hz : 0 ≤ f z := CompactlySupportedContinuousMap.le_def.mp hf z
      change (f z : k) = star (Real.sqrt (f z) : k) * (Real.sqrt (f z) : k)
      rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← sq,
        Real.sq_sqrt hz]
    rw [hf', (hL.2.2.2.1 _ _).2, adjoint_eq L hL]
    rw [← ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right]
    positivity
  refine PositiveLinearMap.mk₀
    { toFun := fun f => RCLike.re ⟪x, L (e f.toContinuousMap) x⟫
      map_add' := ?_
      map_smul' := ?_ } hpos
  · intro f g
    change RCLike.re ⟪x, L (e (f.toContinuousMap + g.toContinuousMap)) x⟫ = _
    rw [map_add, (hL.2.2.2.1 _ _).1]
    simp [inner_add_right]
  · intro c f
    change RCLike.re ⟪x, L (e (c • f.toContinuousMap)) x⟫ = _
    rw [map_smul]
    have hsmul : c • e f.toContinuousMap = (c : k) • e f.toContinuousMap := by
      ext z
      exact RCLike.real_smul_eq_coe_mul c _
    rw [hsmul, hL.2.2.1]
    simp [inner_smul_right]

private def spectralMeasure (x : H) := RealRMK.rieszMeasure (rmkFunctional L hL x)

local notation "μ[" x "]" => spectralMeasure L hL x

private instance spectralMeasureFinite (x : H) : IsFiniteMeasure (μ[x]) := by
  unfold spectralMeasure
  infer_instance

private instance spectralMeasureRegular (x : H) : (μ[x]).Regular := by
  unfold spectralMeasure
  infer_instance

private def toL2 (x : H) := ContinuousMap.toLp (E := k) 2 (μ[x]) k

private lemma toL2_dense (x : H) : DenseRange (toL2 L hL x) :=
  ContinuousMap.toLp_denseRange k _ k (by simp)

private lemma norm_orbit (x : H) (f : C(X, k)) : ‖L f x‖ = ‖toL2 L hL x f‖ := by
  let g : X →C_c ℝ := ⟨⟨fun z => ‖f z‖ ^ 2, by fun_prop⟩,
    HasCompactSupport.of_compactSpace _⟩
  have hg : g.toContinuousMap.realToRCLike k = star f * f := by
    ext z
    change ((‖f z‖ ^ 2 : ℝ) : k) = star (f z) * f z
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have hmass : (∫ z, ‖f z‖ ^ 2 ∂μ[x]) = ‖L f x‖ ^ 2 := by
    have heq := RealRMK.integral_rieszMeasure (rmkFunctional L hL x) g
    change (∫ z, ‖f z‖ ^ 2 ∂μ[x]) =
      RCLike.re ⟪x, L (g.toContinuousMap.realToRCLike k) x⟫ at heq
    rw [hg, (hL.2.2.2.1 _ _).2, adjoint_eq L hL,
      ← ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right] at heq
    exact heq
  have hnorm : ‖toL2 L hL x f‖ ^ 2 = (∫ z, ‖f z‖ ^ 2 ∂μ[x]) := by
    rw [norm_sq_eq_re_inner (𝕜 := k), L2.inner_def]
    have ha : (toL2 L hL x f : X → k) =ᵐ[μ[x]] f := ContinuousMap.coeFn_toLp _ f
    rw [integral_congr_ae (ha.mono fun z hz => by rw [hz]),
      show (fun z => ⟪f z, f z⟫) = fun z => ((‖f z‖ ^ 2 : ℝ) : k) by
        funext z; rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow],
      integral_ofReal, RCLike.ofReal_re]
  nlinarith [norm_nonneg (L f x), norm_nonneg (toL2 L hL x f)]

private def orbitExtension (x : H) : Lp k 2 (μ[x]) →L[k] H :=
  (orbitMap L hL x).extendOfNorm (toL2 L hL x).toLinearMap

private lemma orbitExtension_toL2 (x : H) (f : C(X, k)) :
    orbitExtension L hL x (toL2 L hL x f) = L f x :=
  LinearMap.extendOfNorm_eq (toL2_dense L hL x)
    ⟨1, fun f => by simp only [one_mul]; exact le_of_eq (norm_orbit L hL x f)⟩ f

private lemma orbitExtension_norm (x : H) (v : Lp k 2 (μ[x])) :
    ‖orbitExtension L hL x v‖ = ‖v‖ := by
  have heq := (toL2_dense L hL x).equalizer
    (g := fun v => ‖orbitExtension L hL x v‖) (h := fun v => ‖v‖)
    (by fun_prop) (by fun_prop) (funext fun f => by
      change ‖orbitExtension L hL x (toL2 L hL x f)‖ = _
      rw [orbitExtension_toL2, norm_orbit L hL x f]
      rfl)
  exact congrFun heq v

private def orbitIsometry (x : H) : Lp k 2 (μ[x]) →ₗᵢ[k] H where
  toLinearMap := (orbitExtension L hL x).toLinearMap
  norm_map' := orbitExtension_norm L hL x


private lemma orbitIsometry_toL2 (x : H) (f : C(X, k)) :
    orbitIsometry L hL x (toL2 L hL x f) = L f x :=
  orbitExtension_toL2 L hL x f

private def cyclicSpace (x : H) : Submodule k H :=
  LinearMap.range (orbitIsometry L hL x).toLinearMap

private lemma mem_cyclicSpace (x : H) : x ∈ cyclicSpace L hL x :=
  ⟨toL2 L hL x 1, by
    change orbitIsometry L hL x (toL2 L hL x 1) = x
    rw [orbitIsometry_toL2, hL.2.1]; rfl⟩

private lemma isClosed_cyclicSpace (x : H) : IsClosed (cyclicSpace L hL x : Set H) :=
  (orbitIsometry L hL x).isometry.isClosedEmbedding.isClosed_range

private lemma cyclicSpace_closure (x : H) :
    (cyclicSpace L hL x : Set H) = closure (Set.range fun f => L f x) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have h := (toL2_dense L hL x) v
    have hi := closure_subset_preimage_closure_image (orbitIsometry L hL x).continuous h
    change orbitIsometry L hL x v ∈ closure ((orbitIsometry L hL x) '' Set.range (toL2 L hL x)) at hi
    have hset : (orbitIsometry L hL x) '' Set.range (toL2 L hL x) =
        Set.range (fun f => L f x) := by
      ext y
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
        exact ⟨f, (orbitIsometry_toL2 L hL x f).symm⟩
      · rintro ⟨f, rfl⟩
        exact ⟨toL2 L hL x f, ⟨f, rfl⟩, orbitIsometry_toL2 L hL x f⟩
    rw [hset] at hi
    exact hi
  · apply closure_minimal _ (isClosed_cyclicSpace L hL x)
    rintro _ ⟨f, rfl⟩
    exact ⟨toL2 L hL x f, orbitIsometry_toL2 L hL x f⟩

private lemma preserves_orthogonal (S : Submodule k H)
    (hs : ∀ f x, x ∈ S → L f x ∈ S) : ∀ f x, x ∈ Sᗮ → L f x ∈ Sᗮ := by
  intro f x hx
  apply (S.mem_orthogonal _).mpr
  intro y hy
  rw [← ContinuousLinearMap.adjoint_adjoint (L f), ContinuousLinearMap.adjoint_inner_right,
    ← adjoint_eq L hL]
  exact Submodule.inner_right_of_mem_orthogonal (hs _ _ hy) hx

private lemma preserves_cyclicSpace (x : H) (f : C(X, k)) (y : H)
    (hy : y ∈ cyclicSpace L hL x) : L f y ∈ cyclicSpace L hL x := by
  have hmap : MapsTo (L f) (Set.range fun g => L g x) (cyclicSpace L hL x : Set H) := by
    rintro _ ⟨g, rfl⟩
    refine ⟨toL2 L hL x (f * g), ?_⟩
    change orbitIsometry L hL x (toL2 L hL x (f * g)) = _
    rw [orbitIsometry_toL2, (hL.2.2.2.1 f g).2]
    rfl
  change y ∈ (cyclicSpace L hL x : Set H) at hy
  rw [cyclicSpace_closure L hL x] at hy
  have ht := hmap.closure (L f).continuous hy
  rw [(isClosed_cyclicSpace L hL x).closure_eq] at ht
  exact ht

/-- Maximality of an orthogonal family forces the cyclic subspaces to span densely. -/
private lemma orthogonal_cover : ∃ U : Set H,
    U.Pairwise (fun x y => cyclicSpace L hL y ≤ (cyclicSpace L hL x)ᗮ) ∧
    ⊤ ≤ (⨆ i : U, cyclicSpace L hL i.val).topologicalClosure := by
  classical
  let eligible : Set (Set H) := {U | U.Pairwise
    (fun x y => cyclicSpace L hL y ≤ (cyclicSpace L hL x)ᗮ)}
  obtain ⟨U, hU⟩ := zorn_subset eligible (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    change (⋃₀ c).Pairwise _
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa⟩ := Set.mem_sUnion.mp hx
    obtain ⟨b, hb, hyb⟩ := Set.mem_sUnion.mp hy
    have pa := hc ha
    have pb := hc hb
    by_cases hab : a = b
    · subst b; exact pa hxa hyb hxy
    rcases hchain ha hb hab with hab | hba
    · exact pb (hab hxa) hyb hxy
    · exact pa hxa (hba hyb) hxy)
  refine ⟨U, hU.prop, ?_⟩
  let S := ⨆ i : U, cyclicSpace L hL i.val
  change ⊤ ≤ S.topologicalClosure
  have hSbot : Sᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hx0
    have hnot : x ∉ U := by
      intro hxU
      have hxs : x ∈ S := le_iSup (fun i : U => cyclicSpace L hL i.val) ⟨x, hxU⟩
        (mem_cyclicSpace L hL x)
      exact hx0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxs hx))
    have hperp (i : U) : cyclicSpace L hL x ≤ (cyclicSpace L hL i.val)ᗮ := by
      have hix : x ∈ (cyclicSpace L hL i.val)ᗮ :=
        Submodule.orthogonal_le (le_iSup (fun i : U => cyclicSpace L hL i.val) i) hx
      intro y hy
      change y ∈ ((cyclicSpace L hL i.val)ᗮ : Set H)
      refine closure_minimal (s := Set.range fun f => L f x) ?_
        (cyclicSpace L hL i.val).isClosed_orthogonal ?_
      · rintro _ ⟨f, rfl⟩
        exact preserves_orthogonal L hL _ (preserves_cyclicSpace L hL i.val) f x hix
      · rw [← cyclicSpace_closure L hL x]
        exact hy
    have hnew : insert x U ∈ eligible := by
      change (insert x U).Pairwise _
      intro a ha b hb hab
      have ha' := Set.mem_insert_iff.mp ha
      rcases ha' with rfl | haU
      · have hb' := (Set.mem_insert_iff.mp hb).resolve_left (Ne.symm hab)
        exact (Submodule.le_orthogonal_orthogonal _).trans
          (Submodule.orthogonal_le (hperp ⟨b, hb'⟩))
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact hperp ⟨a, haU⟩
      · exact hU.prop haU hb hab
    have heq := hU.eq_of_subset hnew (Set.subset_insert x U)
    exact hnot (heq ▸ Set.mem_insert x U)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hSbot, Submodule.bot_orthogonal_eq_top]

private lemma continuous_multiplication (x : H) (f : C(X, k)) :
    ∃ T : Lp k 2 (μ[x]) →L[k] Lp k 2 (μ[x]),
      multiplication (μ[x]) (continuousSymbol f) = boundedGraph T ∧
      ∀ v, orbitIsometry L hL x (T v) = L f (orbitIsometry L hL x v) := by
  have hb : BoundedSymbol (continuousSymbol f) := ⟨‖f‖, f.norm_coe_le_norm⟩
  obtain ⟨T, hT⟩ := (multiplication_calculus (k := k) (μ[x])).2.2.1 _ hb |>.1
  refine ⟨T, hT, fun v => ?_⟩
  have heq := (toL2_dense L hL x).equalizer
    (g := fun v => orbitIsometry L hL x (T v))
    (h := fun v => L f (orbitIsometry L hL x v)) (by fun_prop) (by fun_prop) ?_
  · exact congrFun heq v
  funext g
  change orbitIsometry L hL x (T (toL2 L hL x g)) = L f (orbitIsometry L hL x (toL2 L hL x g))
  have hmul : T (toL2 L hL x g) = toL2 L hL x (f * g) := by
    have hm : (toL2 L hL x g, T (toL2 L hL x g)) ∈ boundedGraph T := rfl
    rw [← hT] at hm
    apply Lp.ext
    have hg : (toL2 L hL x g : X → k) =ᵐ[μ[x]] g := ContinuousMap.coeFn_toLp _ g
    have hfg : (toL2 L hL x (f * g) : X → k) =ᵐ[μ[x]] (f * g : C(X, k)) :=
      ContinuousMap.coeFn_toLp _ _
    filter_upwards [hm, hg, hfg] with z hz hz' hz''
    rw [hz, hz', hz'']
    rfl
  rw [hmul, orbitIsometry_toL2, orbitIsometry_toL2, (hL.2.2.2.1 f g).2]
  rfl


omit hL in
private lemma value_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace k E]
    (T : E →L[k] E) (v : E) : value (boundedGraph T) v = T v := by
  classical
  have hex : ∃ w, (v, w) ∈ boundedGraph T := ⟨T v, rfl⟩
  rw [value, dif_pos hex]
  exact Classical.choose_spec hex

omit hL

section HilbertSum

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace k (G i)] [∀ i, CompleteSpace (G i)]

private def sumGraph (F : ∀ i, Sym X k → Relation (G i)) (f : Sym X k) :
    Relation (lp G 2) := {p | ∀ i, (p.1 i, p.2 i) ∈ F i f}

/-- A uniformly bounded family acts by a bounded operator on the Hilbert sum. -/
private def diagonalMap (T : ∀ i, G i →L[k] G i) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T i‖ ≤ C) : lp G 2 →L[k] lp G 2 := by
  let D (v : lp G 2) : lp G 2 := ⟨fun i => T i (v i),
    ((lp.memℓp v).norm.const_smul C).mono (fun i =>
      ((T i).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _)))⟩
  refine LinearMap.mkContinuous
    { toFun := D
      map_add' := fun v w => lp.ext (funext fun i => (T i).map_add (v i) (w i))
      map_smul' := fun c v => lp.ext (funext fun i => (T i).map_smul c (v i)) }
    C (fun v => ?_)
  change ‖D v‖ ≤ C * ‖v‖
  have hn : ‖(C : k) • v‖ = C * ‖v‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hC]
  rw [← hn]
  apply lp.norm_mono (y := (C : k) • v) (by simp)
  intro i
  change ‖T i (v i)‖ ≤ ‖(C : k) • v i‖
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hC]
  exact ((T i).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))

private lemma sumGraph_bounded (F : ∀ i, Sym X k → Relation (G i))
    (hF : ∀ i, Calculus (F i)) {f : Sym X k} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖f.val x‖ ≤ C) : ∃ T : lp G 2 →L[k] lp G 2,
    sumGraph F f = boundedGraph T ∧ ∀ i, ∃ Ti : G i →L[k] G i,
      F i f = boundedGraph Ti ∧ ‖Ti‖ ≤ C ∧ ∀ v : lp G 2, T v i = Ti (v i) := by
  have hC' : symbolNorm f ≤ C := Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hf x) hC
  have hex (i : ι) : NormBound (k := k) (F i f) (symbolNorm f) :=
    (calculus_first_properties _ (hF i)).2.2.2.2.1 f ⟨C, hf⟩
  choose T hEq hBound using hex
  let D := diagonalMap T C hC (fun i => (hBound i).trans hC')
  refine ⟨D, ?_, fun i => ⟨T i, hEq i, (hBound i).trans hC', fun _ => rfl⟩⟩
  ext ⟨x, y⟩
  change (∀ i, (x i, y i) ∈ F i f) ↔ y = D x
  simp only [hEq]
  exact ⟨fun h => lp.ext (funext h), fun h i => congrArg (fun w : lp G 2 => w i) h⟩

private lemma bound_star {f : Sym X k} {C : ℝ} (hf : ∀ x, ‖f.val x‖ ≤ C) :
    ∀ x, ‖(starSymbol f).val x‖ ≤ C := fun x => by simpa [starSymbol] using hf x

/-- The coordinatewise graphs satisfy the calculus axioms on the Hilbert sum. -/
private lemma sumGraph_calculus (F : ∀ i, Sym X k → Relation (G i))
    (hF : ∀ i, Calculus (F i)) : Calculus (sumGraph F) := by
  classical
  have functional (f) (i : ι) := (hF i).1 f |>.2.2.2.2.2
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f
    refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show sumGraph F f = (⋂ i : ι, (fun p : lp G 2 × lp G 2 => (p.1 i, p.2 i)) ⁻¹' F i f) by
          ext p
          change (∀ i, (p.1 i, p.2 i) ∈ F i f) ↔ _
          simp only [Set.mem_iInter, Set.mem_preimage]]
      refine isClosed_iInter fun i => ((hF i).1 f).2.1.preimage ?_
      exact ((lp.evalCLM k G 2 i).continuous.comp continuous_fst).prodMk
        ((lp.evalCLM k G 2 i).continuous.comp continuous_snd)
    · exact fun i => ((hF i).1 f).2.2.1
    · intro x y a b hx ha i
      exact ((hF i).1 f).2.2.2.1 _ _ _ _ (hx i) (ha i)
    · intro c x y hx i
      exact ((hF i).1 f).2.2.2.2.1 c _ _ (hx i)
    · intro x y z hy hz
      exact lp.ext (funext fun i => functional f i _ _ _ (hy i) (hz i))
  · ext ⟨x, y⟩
    change (∀ i, (x i, y i) ∈ F i (constant 1)) ↔ y = x
    simp only [fun i => (hF i).2.1.1]
    exact ⟨fun h => lp.ext (funext h), fun h i => congrArg (fun w : lp G 2 => w i) h⟩
  · rintro f g ⟨x, y⟩ ⟨a, b, ha, hb, rfl⟩ i
    exact (hF i).2.1.2.1 f g ⟨a i, b i, ha i, hb i, rfl⟩
  · rintro c f ⟨x, y⟩ ⟨w, hw, rfl⟩ i
    exact (hF i).2.1.2.2.1 c f ⟨w i, hw i, rfl⟩
  · rintro f g ⟨x, y⟩ ⟨w, hw, hy⟩ i
    exact (hF i).2.1.2.2.2.1 f g ⟨w i, hw i, hy i⟩
  · intro f g
    ext x
    constructor
    · rintro ⟨z, w, hw, hz⟩
      exact ⟨⟨w, hw⟩, ⟨z, fun i => (hF i).2.1.2.2.2.1 f g ⟨w i, hw i, hz i⟩⟩⟩
    · rintro ⟨⟨w, hw⟩, ⟨z, hz⟩⟩
      refine ⟨z, w, hw, fun i => ?_⟩
      have hi : x i ∈ graphDomain (mul (F i f) (F i g)) := by
        rw [(hF i).2.1.2.2.2.2 f g]
        exact ⟨⟨w i, hw i⟩, ⟨z i, hz i⟩⟩
      rcases hi with ⟨b, a, ha, hb⟩
      have haw := functional g i _ _ _ ha (hw i)
      have hbz := functional (times f g) i _ _ _
        ((hF i).2.1.2.2.2.1 f g ⟨a, ha, hb⟩) (hz i)
      rwa [← haw, ← hbz]
  · rintro f ⟨C, hC⟩
    let B := max C 0
    have hB : 0 ≤ B := le_max_right _ _
    have hf : ∀ x, ‖f.val x‖ ≤ B := fun x => (hC x).trans (le_max_left _ _)
    obtain ⟨T, hT, hTi⟩ := sumGraph_bounded F hF hB hf
    obtain ⟨S, hS, hSi⟩ := sumGraph_bounded F hF hB (bound_star hf)
    refine ⟨⟨T, hT⟩, ?_⟩
    have hadj (x y : lp G 2) : ⟪x, S y⟫ = ⟪T x, y⟫ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      congr 1
      funext i
      obtain ⟨Ti, hTi, _, heq⟩ := hTi i
      obtain ⟨Si, hSi, _, heq'⟩ := hSi i
      rw [heq, heq']
      have hy : (y i, Si (y i)) ∈ F i (starSymbol f) := hSi.symm ▸ (show
        (y i, Si (y i)) ∈ boundedGraph Si from rfl)
      rw [← ((hF i).2.2.1 f ⟨B, hf⟩).2, hTi] at hy
      exact hy (x i) (Ti (x i)) rfl
    rw [hS, hT]
    ext ⟨y, z⟩
    constructor
    · intro hh
      apply ext_inner_left k
      intro x
      exact (hh x (T x) rfl).trans (hadj x y).symm
    · intro hh
      change z = S y at hh
      rintro x w hw
      change w = T x at hw
      rw [hh, hw, hadj]
  · rintro fn f ⟨hpoint, C, hC⟩
    let B := max C 0
    have hB : 0 ≤ B := le_max_right _ _
    have hbn (n : ℕ) (x : X) : ‖(fn n).val x‖ ≤ B := (hC n x).trans (le_max_left _ _)
    have hbf (x : X) : ‖f.val x‖ ≤ B := le_of_tendsto' (hpoint x).norm (fun n => hbn n x)
    choose T hT hTi using fun n => sumGraph_bounded F hF hB (hbn n)
    obtain ⟨S, hS, hSi⟩ := sumGraph_bounded F hF hB hbf
    refine ⟨fun n => ⟨T n, hT n⟩, ⟨S, hS⟩, fun x y => ?_⟩
    simp only [hT, hS, value_bounded, lp.inner_eq_tsum]
    apply tendsto_tsum_of_dominated_convergence (bound := fun i => B * (‖x i‖ * ‖y i‖))
    · exact (lp.summable_mul (by norm_num [Real.holderConjugate_iff]) x y).mul_left B
    · intro i
      choose A hA hAn hEq using fun n => hTi n i
      obtain ⟨D, hD, _, hEq'⟩ := hSi i
      simp only [hEq, hEq']
      have hh := (hF i).2.2.2 fn f ⟨hpoint, C, hC⟩ |>.2.2 (x i) (y i)
      simpa only [hA, hD, value_bounded] using hh
    · exact Eventually.of_forall fun n i => by
        obtain ⟨A, _, hA, hEq⟩ := hTi n i
        rw [hEq]
        calc
          ‖⟪x i, A (y i)⟫‖ ≤ ‖x i‖ * ‖A (y i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖x i‖ * (B * ‖y i‖) := mul_le_mul_of_nonneg_left
            ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)
          _ = B * (‖x i‖ * ‖y i‖) := by ring

end HilbertSum

include hL


private lemma extension_exists : ∃ F : Sym X k → Relation H,
    Calculus F ∧ ExtendsContinuous F L := by
  classical
  obtain ⟨U, hU, htotal⟩ := orthogonal_cover L hL
  let G (i : U) : Type _ := ↥(Lp k 2 (μ[i.val]))
  let V (i : U) : G i →ₗᵢ[k] H := orbitIsometry L hL i.val
  have hortho : OrthogonalFamily k G V := by
    intro i j hij v w
    have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    exact Submodule.inner_right_of_mem_orthogonal (K := cyclicSpace L hL i.val)
      ⟨v, rfl⟩ (hU i.property j.property hne ⟨w, rfl⟩)
  have hsum : IsHilbertSum k G V := IsHilbertSum.mk hortho htotal
  let W := hsum.linearIsometryEquiv.symm
  let F (i : U) := multiplication (k := k) (μ[i.val])
  have hF (i : U) : Calculus (F i) := multiplication_calculus _
  refine ⟨fun f => unitaryGraphTransport W (sumGraph F f),
    calculus_unitary_transport _ (sumGraph_calculus F hF) W, fun f => ?_⟩
  obtain ⟨T, hT, hTi⟩ := sumGraph_bounded F hF (f := continuousSymbol f) (norm_nonneg f) f.norm_coe_le_norm
  have hf (i : U) (v : G i) (S : G i →L[k] G i)
      (hS : F i (continuousSymbol f) = boundedGraph S) : V i (S v) = L f (V i v) := by
    obtain ⟨A, hA, hcomm⟩ := continuous_multiplication L hL i.val f
    have hSv : (v, S v) ∈ boundedGraph A := by rw [← hA, show multiplication _ _ = _ from hS]; rfl
    change S v = A v at hSv
    rw [hSv]
    exact hcomm v
  have hinter (v : lp G 2) : W (T v) = L f (W v) := by
    have ht := (hsum.hasSum_linearIsometryEquiv_symm v).mapL (L f)
    have hv := hsum.hasSum_linearIsometryEquiv_symm (T v)
    apply hv.unique
    refine ht.congr_fun ?_
    intro i
    obtain ⟨A, hA, _, hcoord⟩ := hTi i
    change V i (T v i) = L f (V i (v i))
    rw [hcoord]
    exact hf i _ A hA
  change unitaryGraphTransport W (sumGraph F (continuousSymbol f)) = boundedGraph (L f)
  rw [hT]
  ext ⟨x, y⟩
  change W.symm y = T (W.symm x) ↔ y = L f x
  rw [← W.injective.eq_iff, W.apply_symm_apply, hinter, W.apply_symm_apply]

omit hL in
private lemma continuous_agreement (F G : Sym X k → Relation H)
    (hF : Calculus F) (hG : Calculus G)
    (hcont : ∀ f : C(X, k), F (continuousSymbol f) = G (continuousSymbol f)) : F = G := by
  classical
  let E : Set (Sym X k) := {f | F f = G f}
  have hE : EightProperties E := calculus_coincidence_properties F G hF hG
  have hindClosed (s : Set X) (hs : IsClosed s) : symbolIndicator s hs.measurableSet ∈ E := by
    let fn (n : ℕ) : C(X, k) := ⟨fun x => ((hs.apprSeq n x : ℝ) : k),
      RCLike.continuous_ofReal.comp (NNReal.continuous_coe.comp (hs.apprSeq n).continuous)⟩
    apply hE.2.2.2.1 (fun n => continuousSymbol (fn n))
    · exact fun n => hcont (fn n)
    · intro x
      have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hs)) x
      have h' := ((RCLike.continuous_ofReal (K := k)).comp NNReal.continuous_coe).tendsto _ |>.comp ht
      change Tendsto (fun n => ((hs.apprSeq n x : ℝ) : k)) atTop
        (𝓝 (s.indicator (fun _ => (1 : k)) x))
      by_cases hx : x ∈ s <;> simpa [Function.comp_def, hx] using h'
  have hind (s : Set X) (hs : MeasurableSet s) : symbolIndicator s hs ∈ E := by
    have hm : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {s : Set X | IsClosed s} :=
      (BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed
    let P (s : Set X) := ∀ h : MeasurableSet s, symbolIndicator s h ∈ E
    suffices hp : P s by exact hp hs
    have hs' : MeasurableSet[MeasurableSpace.generateFrom {s : Set X | IsClosed s}] s := hm ▸ hs
    refine MeasurableSpace.generateFrom_induction _ (fun s _ => P s) ?_ ?_ ?_ ?_ s hs'
    · exact fun s hs _ _ => hindClosed s hs
    · exact fun _ => hindClosed ∅ isClosed_empty
    · intro s _ ih hs
      exact hE.2.2.2.2.2.2.1.2.1 s hs.of_compl (ih hs.of_compl)
    · intro s hs ih _
      have hs'' (i : ℕ) : MeasurableSet (s i) := hm.symm ▸ hs i
      exact hE.2.2.2.2.2.2.1.2.2 s hs'' (fun i => ih i (hs'' i))
  have hsimp (s : SimpleFunc X k) : (⟨s, s.measurable⟩ : Sym X k) ∈ E := by
    induction s using SimpleFunc.induction with
    | const c hs =>
      rename_i s
      let g := SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)
      have he : (⟨g, g.measurable⟩ : Sym X k) =
          times (constant c) (symbolIndicator s hs) := by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ s <;> simp [g, SimpleFunc.coe_piecewise, times, constant,
          QAlgorithms.Papers.Independent.Claimed50.P05.indicator, hx]
      rw [he]
      exact (hE.1.2.1 _ _ (hE.1.1 _) (hind _ _)).2
    | add hd hf hg => exact (hE.1.2.1 _ _ hf hg).1
  funext f
  change f ∈ E
  have hf := f.property.stronglyMeasurable
  exact hE.2.2.2.1 (fun n => ⟨hf.approx n, (hf.approx n).measurable⟩) f
    (fun n => hsimp (hf.approx n)) hf.tendsto_approx

end ContinuousMetricProof

open ContinuousMetricProof in
theorem solution {k : Type*} [RCLike k] {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]
    [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    (L : C(X, k) → H →L[k] H) (hL : ContinuousHom L) :
    ∃! F : Sym X k → Relation H, Calculus F ∧ ExtendsContinuous F L := by
  obtain ⟨F, hF, hFL⟩ := extension_exists L hL
  exact ⟨F, ⟨hF, hFL⟩, fun G ⟨hG, hGL⟩ =>
    continuous_agreement G F hG hF (fun f => (hGL f).trans (hFL f).symm)⟩
