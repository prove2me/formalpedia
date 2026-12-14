-- Prove2me | solution 1 for PoincareFormalization.smoothConnectedSum_simplyConnected_factors
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T02:29:21.771234+00:00
-- url     : https://prove2.me/submissions/afddc6c2-689d-4fa4-893f-0b30ffb5ca23

import Definitions.hex_a0.hex_2d.Def_PoincareFormalization_SmoothSurgery
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open PoincareFormalization Metric Set

namespace SmoothConnectedSumFactors

section PathReplacement

variable {X : Type*} [TopologicalSpace X]

/-- A correction path from `a z` to `z`: constant outside `K`, contained in `V` on `K`. -/
def Good (K V : Set X) (z : X) {w : X} (c : Path w z) : Prop :=
  (z ∈ K → ∀ t, c t ∈ V) ∧ (z ∉ K → ∀ t, c t = z)

/-- Path-replacement property: up to endpoint corrections in `V`, `γ` is homotopic to a path `δ`
avoiding `U`. -/
def PathAvoids (U K V : Set X) (a : X → X) {x y : X} (γ : Path x y) : Prop :=
  ∃ (cx : Path (a x) x) (cy : Path (a y) y) (δ : Path (a x) (a y)),
    Good K V x cx ∧ Good K V y cy ∧ (∀ t, δ t ∉ U) ∧ (cx.trans γ).Homotopic (δ.trans cy)

lemma trans_mem {S : Set X} {x y z : X} {p : Path x y} {q : Path y z}
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : ∀ t, (p.trans q) t ∈ S := by
  intro t
  have hmem : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at hmem
  rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hp s
  · rw [← hs]; exact hq s

lemma symm_mem {S : Set X} {x y : X} {p : Path x y} (hp : ∀ t, p t ∈ S) :
    ∀ t, p.symm t ∈ S := fun _ => hp _

variable {U K V : Set X} {a : X → X}

lemma good_unique
    (hV : ∀ {x y : X} (p q : Path x y), (∀ t, p t ∈ V) → (∀ t, q t ∈ V) → p.Homotopic q)
    {z w : X} {c c' : Path w z} (h : Good K V z c) (h' : Good K V z c') : c.Homotopic c' := by
  by_cases hz : z ∈ K
  · exact hV _ _ (h.1 hz) (h'.1 hz)
  · have hce : c = c' := by
      ext t
      rw [h.2 hz t, h'.2 hz t]
    subst hce
    exact Path.Homotopic.refl _

lemma good_mem_V {z w : X} {c : Path w z} (h : Good K V z c) (hz : z ∈ V) : ∀ t, c t ∈ V := by
  by_cases hzK : z ∈ K
  · exact h.1 hzK
  · intro t
    rw [h.2 hzK t]
    exact hz

lemma pathAvoids_trans
    (hV : ∀ {x y : X} (p q : Path x y), (∀ t, p t ∈ V) → (∀ t, q t ∈ V) → p.Homotopic q)
    {x m y : X} {γ₁ : Path x m} {γ₂ : Path m y}
    (h₁ : PathAvoids U K V a γ₁) (h₂ : PathAvoids U K V a γ₂) :
    PathAvoids U K V a (γ₁.trans γ₂) := by
  obtain ⟨cx, cm, δ₁, gx, gm, hδ₁, e₁⟩ := h₁
  obtain ⟨cm', cy, δ₂, gm', gy, hδ₂, e₂⟩ := h₂
  refine ⟨cx, cy, δ₁.trans δ₂, gx, gy, trans_mem (S := Uᶜ) hδ₁ hδ₂, ?_⟩
  have hm := good_unique hV gm gm'
  rw [← Path.Homotopic.Quotient.eq] at e₁ e₂ hm ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at e₁ e₂ ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, e₁, Path.Homotopic.Quotient.trans_assoc, hm, e₂,
    ← Path.Homotopic.Quotient.trans_assoc]

lemma pathAvoids_homotopic {x y : X} {γ γ' : Path x y} (hγ : γ.Homotopic γ')
    (h : PathAvoids U K V a γ) : PathAvoids U K V a γ' := by
  obtain ⟨cx, cy, δ, gx, gy, hδ, e⟩ := h
  exact ⟨cx, cy, δ, gx, gy, hδ, (Path.Homotopic.hcomp (Path.Homotopic.refl cx) hγ.symm).trans e⟩

lemma pathAvoids_outside (ha1 : ∀ z, z ∉ K → a z = z) (hUK : U ⊆ K) {x y : X} (γ : Path x y)
    (hγ : ∀ t, γ t ∉ K) : PathAvoids U K V a γ := by
  have hx : x ∉ K := by simpa using hγ 0
  have hy : y ∉ K := by simpa using hγ 1
  let cx : Path (a x) x := (Path.refl x).cast (ha1 x hx) rfl
  let cy : Path (a y) y := (Path.refl y).cast (ha1 y hy) rfl
  have gx : Good K V x cx := ⟨fun h => absurd h hx, fun _ _ => rfl⟩
  have gy : Good K V y cy := ⟨fun h => absurd h hy, fun _ _ => rfl⟩
  refine ⟨cx, cy, (cx.trans γ).trans cy.symm, gx, gy, ?_, ?_⟩
  · have h1 : ∀ t, cx t ∈ Uᶜ := fun _ h => hx (hUK h)
    have h2 : ∀ t, γ t ∈ Uᶜ := fun t h => hγ t (hUK h)
    have h3 : ∀ t, cy.symm t ∈ Uᶜ := fun _ h => hy (hUK h)
    exact trans_mem (trans_mem h1 h2) h3
  · rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

lemma pathAvoids_inside
    (hV : ∀ {x y : X} (p q : Path x y), (∀ t, p t ∈ V) → (∀ t, q t ∈ V) → p.Homotopic q)
    (ha : ∀ z ∈ V, a z ∈ V \ K) (hc : ∀ z, ∃ c : Path (a z) z, Good K V z c)
    (hA : ∀ x y, x ∈ V \ K → y ∈ V \ K → ∃ p : Path x y, ∀ t, p t ∈ V ∧ p t ∉ U)
    {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ V) : PathAvoids U K V a γ := by
  have hx : x ∈ V := by simpa using hγ 0
  have hy : y ∈ V := by simpa using hγ 1
  obtain ⟨cx, gx⟩ := hc x
  obtain ⟨cy, gy⟩ := hc y
  obtain ⟨δ, hδ⟩ := hA (a x) (a y) (ha x hx) (ha y hy)
  refine ⟨cx, cy, δ, gx, gy, fun t => (hδ t).2, ?_⟩
  exact hV _ _ (trans_mem (good_mem_V gx hx) hγ)
    (trans_mem (fun t => (hδ t).1) (good_mem_V gy hy))

lemma pathAvoids_refl (haK : ∀ z, a z ∉ K) (hUK : U ⊆ K)
    (hc : ∀ z, ∃ c : Path (a z) z, Good K V z c) (z : X) :
    PathAvoids U K V a (Path.refl z) := by
  obtain ⟨c, g⟩ := hc z
  refine ⟨c, c, Path.refl (a z), g, g, fun _ h => haK z (hUK h), ?_⟩
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]

lemma pathAvoids_concat
    (hV : ∀ {x y : X} (p q : Path x y), (∀ t, p t ∈ V) → (∀ t, q t ∈ V) → p.Homotopic q)
    (haK : ∀ z, a z ∉ K) (hUK : U ⊆ K) (hc : ∀ z, ∃ c : Path (a z) z, Good K V z c) :
    ∀ (n : ℕ) (p : Fin (n + 1) → X) (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)),
      (∀ k, PathAvoids U K V a (F k)) → PathAvoids U K V a (Path.concat p F) := by
  intro n
  induction n with
  | zero =>
    intro p F _
    rw [Path.concat_zero]
    exact pathAvoids_refl haK hUK hc _
  | succ n ih =>
    intro p F hF
    rw [Path.concat_succ]
    exact pathAvoids_trans hV (ih (p ∘ Fin.castSucc) (fun k => F k.castSucc) (fun k => hF _)) (hF _)

lemma pathAvoids_cast {x y x' y' : X} (γ : Path x y) (h0 : x' = x) (h1 : y' = y)
    (h : PathAvoids U K V a (γ.cast h0 h1)) : PathAvoids U K V a γ := by
  subst h0 h1
  simpa using h

lemma pathAvoids_of_subpath {x y : X} (γ : Path x y) {s0 s1 : unitInterval}
    (h0 : s0 = 0) (h1 : s1 = 1) (h : PathAvoids U K V a (γ.subpath s0 s1)) :
    PathAvoids U K V a γ := by
  subst h0 h1
  rw [Path.subpath_zero_one] at h
  exact pathAvoids_cast γ _ _ h

lemma pathAvoids_all
    (hV : ∀ {x y : X} (p q : Path x y), (∀ t, p t ∈ V) → (∀ t, q t ∈ V) → p.Homotopic q)
    (hVo : IsOpen V) (hKc : IsClosed K) (hKV : K ⊆ V) (hUK : U ⊆ K)
    (ha1 : ∀ z, z ∉ K → a z = z) (ha : ∀ z ∈ V, a z ∈ V \ K) (haK : ∀ z, a z ∉ K)
    (hc : ∀ z, ∃ c : Path (a z) z, Good K V z c)
    (hA : ∀ x y, x ∈ V \ K → y ∈ V \ K → ∃ p : Path x y, ∀ t, p t ∈ V ∧ p t ∉ U)
    {x y : X} (γ : Path x y) : PathAvoids U K V a γ := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set unitInterval))
    (c := fun b : Bool => if b then γ ⁻¹' V else γ ⁻¹' Kᶜ) isCompact_univ
    (fun b => by
      cases b
      · exact hKc.isOpen_compl.preimage γ.continuous
      · exact hVo.preimage γ.continuous)
    (fun t _ => by
      by_cases h : γ t ∈ K
      · exact mem_iUnion.2 ⟨true, by simpa using hKV h⟩
      · exact mem_iUnion.2 ⟨false, by simpa using h⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set m : ℕ := n + 1 with hm
  have hmpos : (0 : ℝ) < m := by positivity
  let t : Fin (m + 1) → unitInterval := fun k =>
    ⟨(k : ℝ) / m, by
      constructor
      · positivity
      · rw [div_le_one hmpos]; exact_mod_cast Nat.lt_succ_iff.mp k.2⟩
  have hpieces : ∀ k : Fin m, PathAvoids U K V a (γ.subpath (t k.castSucc) (t k.succ)) := by
    intro k
    have e1 : ((t k.castSucc : unitInterval) : ℝ) = (k : ℝ) / m := rfl
    have e2 : ((t k.succ : unitInterval) : ℝ) = ((k : ℝ) + 1) / m := by
      show ((k.succ : ℕ) : ℝ) / m = _
      rw [Fin.val_succ]; push_cast; ring
    have hle : t k.castSucc ≤ t k.succ := by
      rw [← Subtype.coe_le_coe, e1, e2]
      gcongr; linarith
    have hrange : ∀ τ, γ.subpath (t k.castSucc) (t k.succ) τ ∈ γ '' Icc (t k.castSucc) (t k.succ) := by
      intro τ
      rw [← Path.range_subpath_of_le γ _ _ hle]
      exact mem_range_self τ
    have hball : Icc (t k.castSucc) (t k.succ) ⊆ ball (t k.castSucc) δ := by
      intro s hs
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : ((t k.castSucc : unitInterval) : ℝ) ≤ s := hs.1
      have h2 : (s : ℝ) ≤ ((t k.succ : unitInterval) : ℝ) := hs.2
      rw [abs_of_nonneg (by linarith)]
      have hmr : (m : ℝ) = (n : ℝ) + 1 := by simp [hm]
      have hdiff : ((k : ℝ) + 1) / m - (k : ℝ) / m = 1 / ((n : ℝ) + 1) := by
        rw [← hmr]; field_simp; ring
      linarith
    obtain ⟨b, hb⟩ := hleb (t k.castSucc) trivial
    cases b with
    | false =>
      apply pathAvoids_outside ha1 hUK
      intro τ
      obtain ⟨s, hs, hs'⟩ := hrange τ
      have hmem := hb (hball hs)
      simp only [Bool.false_eq_true, ↓reduceIte, mem_preimage, mem_compl_iff] at hmem
      rw [← hs']; exact hmem
    | true =>
      apply pathAvoids_inside hV ha hc hA
      intro τ
      obtain ⟨s, hs, hs'⟩ := hrange τ
      have hmem := hb (hball hs)
      simp only [↓reduceIte, mem_preimage] at hmem
      rw [← hs']; exact hmem
  have hcat := pathAvoids_concat hV haK hUK hc m (γ ∘ t) _ hpieces
  have hsub : PathAvoids U K V a (γ.subpath (t 0) (t (Fin.last m))) :=
    pathAvoids_homotopic (Path.Homotopic.concat_subpath γ t) hcat
  have e0 : t 0 = 0 := by ext; simp [t]
  have e1 : t (Fin.last m) = 1 := by ext; simp [t, hmpos.ne']
  exact pathAvoids_of_subpath γ e0 e1 hsub

end PathReplacement

section CollapseAndFactor

open Classical

/-- Alexandroff collapse map `Y → X` extending `e : W ≃ₜ X \ {p}` by sending `Y \ W` to `p`. -/
noncomputable def alexandroffCollapse {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (W : TopologicalSpace.Opens Y) (p : X) (e : W ≃ₜ ({p}ᶜ : Set X)) (y : Y) : X :=
  if hy : y ∈ (W : Set Y) then (e ⟨y, hy⟩).1 else p

lemma continuous_alexandroffCollapse {Y X : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace X] [CompactSpace X]
    (W : TopologicalSpace.Opens Y) (p : X) (e : W ≃ₜ ({p}ᶜ : Set X)) :
    Continuous (alexandroffCollapse W p e) := by
  classical
  rw [continuous_def]
  intro O hO
  by_cases hpO : p ∈ O
  · have hcompl : (alexandroffCollapse W p e ⁻¹' O)ᶜ =
        Subtype.val '' (e.symm '' ((Subtype.val : ({p}ᶜ : Set X) → X) ⁻¹' Oᶜ)) := by
      ext y
      constructor
      · intro hy
        simp only [mem_compl_iff, mem_preimage, alexandroffCollapse] at hy
        by_cases hyW : y ∈ (W : Set Y)
        · rw [dif_pos hyW] at hy
          refine ⟨⟨y, hyW⟩, ⟨e ⟨y, hyW⟩, ?_, e.symm_apply_apply _⟩, rfl⟩
          exact hy
        · rw [dif_neg hyW] at hy
          exact absurd hpO hy
      · rintro ⟨u, ⟨q, hq, rfl⟩, rfl⟩
        simp only [mem_compl_iff, mem_preimage, alexandroffCollapse]
        have huW : (e.symm q : Y) ∈ (W : Set Y) := (e.symm q).2
        rw [dif_pos huW]
        have hEq : (⟨(e.symm q : Y), huW⟩ : W) = e.symm q := rfl
        rw [hEq, e.apply_symm_apply]
        exact hq
    have hOc_sub : (Oᶜ : Set X) ⊆ ({p}ᶜ : Set X) := by
      intro x hx hxp
      rw [mem_singleton_iff] at hxp
      exact hx (hxp ▸ hpO)
    have hK_base : IsCompact (Oᶜ : Set X) := hO.isClosed_compl.isCompact
    have hK_sub : IsCompact ((Subtype.val : ({p}ᶜ : Set X) → X) ⁻¹' Oᶜ) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr hOc_sub]
      exact hK_base
    have hClosed : IsClosed ((alexandroffCollapse W p e ⁻¹' O)ᶜ) := by
      rw [hcompl]
      exact ((hK_sub.image e.symm.continuous).image continuous_subtype_val).isClosed
    simpa using hClosed.isOpen_compl
  · have heq : alexandroffCollapse W p e ⁻¹' O =
        Subtype.val '' ((fun u : W => (e u).1) ⁻¹' O) := by
      ext y
      constructor
      · intro hy
        simp only [mem_preimage, alexandroffCollapse] at hy
        by_cases hyW : y ∈ (W : Set Y)
        · rw [dif_pos hyW] at hy
          exact ⟨⟨y, hyW⟩, hy, rfl⟩
        · rw [dif_neg hyW] at hy
          exact absurd hy hpO
      · rintro ⟨⟨y, hyW⟩, hyO, rfl⟩
        have hyW' : y ∈ (W : Set Y) := hyW
        show alexandroffCollapse W p e y ∈ O
        unfold alexandroffCollapse
        rw [dif_pos hyW']
        exact hyO
    rw [heq]
    exact W.isOpen.isOpenMap_subtype_val _ (hO.preimage (continuous_subtype_val.comp e.continuous))

lemma rank_E3 : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- If a punctured smooth `3`-manifold `X \ {p}` embeds as an open subset of a Hausdorff
simply connected space `Y`, then `X` is simply connected. -/
theorem simplyConnected_of_punctured_open {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] (X : SmoothThreeManifold) (p : X.Carrier)
    (W : TopologicalSpace.Opens Y) (e : W ≃ₜ ({p}ᶜ : Set X.Carrier)) :
    SimplyConnectedSpace X.Carrier := by
  classical
  have : LocallyPathConnectedSpace X.Carrier :=
    ChartedSpace.locallyPathConnectedSpace E3 X.Carrier
  have : PathConnectedSpace X.Carrier :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let φ := chartAt E3 p
  have hp_src : p ∈ φ.source := mem_chart_source E3 p
  let v₀ : E3 := φ p
  have hv₀_tgt : v₀ ∈ φ.target := φ.map_source hp_src
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp φ.open_target v₀ hv₀_tgt
  let r : ℝ := R / 2
  have hrpos : 0 < r := by positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hRsub' : ball v₀ R ⊆ φ.symm.source := hRsub
  let U : Set X.Carrier := φ.symm '' ball v₀ r
  let K : Set X.Carrier := φ.symm '' closedBall v₀ r
  let V : Set X.Carrier := φ.symm '' ball v₀ R
  have hpU : p ∈ U := ⟨v₀, mem_ball_self hrpos, φ.left_inv hp_src⟩
  have hVo : IsOpen V := φ.symm.isOpen_image_of_subset_source isOpen_ball hRsub'
  have hKc : IsClosed K :=
    ((isCompact_closedBall v₀ r).image_of_continuousOn
      (φ.symm.continuousOn.mono ((closedBall_subset_ball hrR).trans hRsub'))).isClosed
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hKV : K ⊆ V := image_mono (closedBall_subset_ball hrR)
  have hnotK : ∀ v ∈ ball v₀ R, r < dist v v₀ → φ.symm v ∉ K := by
    rintro v hv hrv ⟨w, hw, hwv⟩
    have hweq : w = v :=
      φ.symm.injOn ((closedBall_subset_ball hrR).trans hRsub' hw) (hRsub' hv) hwv
    subst hweq
    rw [mem_closedBall] at hw
    linarith
  have hnotU : ∀ v ∈ ball v₀ R, r ≤ dist v v₀ → φ.symm v ∉ U := by
    rintro v hv hrv ⟨w, hw, hwv⟩
    have hweq : w = v :=
      φ.symm.injOn (ball_subset_closedBall.trans (closedBall_subset_ball hrR) |>.trans hRsub' hw)
        (hRsub' hv) hwv
    subst hweq
    rw [mem_ball] at hw
    linarith
  have hVK : ∀ z ∈ V, z ∉ K → ∃ v, z = φ.symm v ∧ r < dist v v₀ ∧ dist v v₀ < R := by
    rintro z ⟨v, hv, rfl⟩ hz
    refine ⟨v, rfl, ?_, by simpa [mem_ball] using hv⟩
    by_contra hle
    exact hz ⟨v, by simpa [mem_closedBall] using not_lt.mp hle, rfl⟩
  -- Choose a basepoint in the spherical shell `V \ K`.
  let v_mid : E3 := v₀ + ((r + R) / 2) • EuclideanSpace.single 0 1
  have hv_mid_dist : dist v_mid v₀ = (r + R) / 2 := by
    dsimp [v_mid]
    rw [dist_self_add_left, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hv_mid_ball : v_mid ∈ ball v₀ R := by
    rw [mem_ball, hv_mid_dist]; linarith
  let pt : X.Carrier := φ.symm v_mid
  have hpt : pt ∈ V \ K :=
    ⟨⟨v_mid, hv_mid_ball, rfl⟩, hnotK v_mid hv_mid_ball (by rw [hv_mid_dist]; linarith)⟩
  -- `V` is homeomorphic to the open Euclidean ball `ball v₀ R`, hence simply connected.
  have hVsc : SimplyConnectedSpace V := by
    let g : ball v₀ R → X.Carrier := fun v => φ.symm v.1
    have hg : Topology.IsEmbedding g :=
      φ.symm.isOpenEmbedding_restrict.isEmbedding.comp (Topology.IsEmbedding.inclusion hRsub')
    have hgV : range g = V := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨v.1, v.2, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    have hHomeo : ball v₀ R ≃ₜ V := hg.toHomeomorph.trans (Homeomorph.setCongr hgV)
    have : ContractibleSpace (ball v₀ R) :=
      (convex_ball v₀ R).contractibleSpace ⟨v₀, mem_ball_self hRpos⟩
    exact hHomeo.symm.toHomotopyEquiv.simplyConnectedSpace
  have hV : ∀ {x y : X.Carrier} (p₁ p₂ : Path x y), (∀ t, p₁ t ∈ V) → (∀ t, p₂ t ∈ V) →
      p₁.Homotopic p₂ := by
    intro x y p₁ p₂ hp₁ hp₂
    have hx : x ∈ V := by simpa using hp₁ 0
    have hy : y ∈ V := by simpa using hp₁ 1
    let p₁' : Path (⟨x, hx⟩ : V) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨p₁ t, hp₁ t⟩
        continuous_toFun := p₁.continuous.subtype_mk _
        source' := by ext; simp
        target' := by ext; simp }
    let p₂' : Path (⟨x, hx⟩ : V) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨p₂ t, hp₂ t⟩
        continuous_toFun := p₂.continuous.subtype_mk _
        source' := by ext; simp
        target' := by ext; simp }
    have h := (SimplyConnectedSpace.paths_homotopic p₁' p₂').map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X.Carrier))
    have e1 : p₁'.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X.Carrier)).continuous = p₁ := by
      ext; rfl
    have e2 : p₂'.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X.Carrier)).continuous = p₂ := by
      ext; rfl
    rw [e1, e2] at h
    exact h
  -- The spherical shell `V \ K` is path-connected.
  let T : Set E3 := (fun q : E3 × ℝ => v₀ + q.2 • q.1) '' (sphere (0 : E3) 1 ×ˢ Ioo r R)
  have hT : IsPathConnected T :=
    ((isPathConnected_sphere rank_E3 0 zero_le_one).prod
      ((convex_Ioo r R).isPathConnected (nonempty_Ioo.2 hrR))).image (by fun_prop)
  have hTsub : ∀ w ∈ T, w ∈ ball v₀ R ∧ r < dist w v₀ := by
    rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hd : dist (v₀ + s • u) v₀ = s := by
      rw [dist_self_add_left, norm_smul, hu1, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_trans hrpos hs.1)]
    exact ⟨by rw [mem_ball, hd]; exact hs.2, by rw [hd]; exact hs.1⟩
  let S : Set X.Carrier := φ.symm '' T
  have hS : IsPathConnected S :=
    hT.image' (φ.symm.continuousOn.mono (fun w hw => hRsub' (hTsub w hw).1))
  have hVKS : ∀ z ∈ V, z ∉ K → z ∈ S := by
    intro z hz hzK
    obtain ⟨v, rfl, h1, h2⟩ := hVK z hz hzK
    have hv_ne : v - v₀ ≠ 0 := by
      intro h0
      rw [dist_eq_norm, h0, norm_zero] at h1
      linarith
    have hnorm_pos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr hv_ne
    refine ⟨v, ⟨(‖v - v₀‖⁻¹ • (v - v₀), ‖v - v₀‖), ⟨?_, ⟨?_, ?_⟩⟩, ?_⟩, rfl⟩
    · rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hv_ne
    · simpa [dist_eq_norm] using h1
    · simpa [dist_eq_norm] using h2
    · simp only [smul_smul]
      rw [mul_inv_cancel₀ hnorm_pos.ne', one_smul, add_sub_cancel]
  have hSsub : ∀ z ∈ S, z ∈ V ∧ z ∉ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, (hTsub w hw).1, rfl⟩, hnotU w (hTsub w hw).1 (hTsub w hw).2.le⟩
  have hA : ∀ x y, x ∈ V \ K → y ∈ V \ K → ∃ pth : Path x y, ∀ t, pth t ∈ V ∧ pth t ∉ U := by
    intro x y hx hy
    have hj := hS.joinedIn x (hVKS x hx.1 hx.2) y (hVKS y hy.1 hy.2)
    exact ⟨hj.somePath, fun t => hSsub _ (hj.somePath_mem t)⟩
  -- Correction point map `a : X → X` sending `K` into the shell basepoint `pt`.
  let a : X.Carrier → X.Carrier := fun z => if z ∈ K then pt else z
  have ha1 : ∀ z, z ∉ K → a z = z := fun z hz => if_neg hz
  have haK : ∀ z, a z ∉ K := by
    intro z
    by_cases hz : z ∈ K
    · show (if z ∈ K then pt else z) ∉ K; rw [if_pos hz]; exact hpt.2
    · show (if z ∈ K then pt else z) ∉ K; rw [if_neg hz]; exact hz
  have ha : ∀ z ∈ V, a z ∈ V \ K := by
    intro z hz
    by_cases hzK : z ∈ K
    · show (if z ∈ K then pt else z) ∈ V \ K; rw [if_pos hzK]; exact hpt
    · show (if z ∈ K then pt else z) ∈ V \ K; rw [if_neg hzK]; exact ⟨hz, hzK⟩
  have hVpc : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hc : ∀ z, ∃ c : Path (a z) z, Good K V z c := by
    intro z
    by_cases hz : z ∈ K
    · have hj := hVpc.joinedIn pt hpt.1 z (hKV hz)
      exact ⟨hj.somePath.cast (if_pos hz) rfl, fun _ t => hj.somePath_mem t,
        fun h => absurd hz h⟩
    · exact ⟨(Path.refl z).cast (if_neg hz) rfl, fun h => absurd h hz, fun _ _ => rfl⟩
  -- Embed `Uᶜ` into `Y` via `e.symm` and retract `Y → X` via `alexandroffCollapse`.
  let i : ↥(Uᶜ) → Y := fun q =>
    (e.symm ⟨q.1, fun hqp => q.2 (by rw [mem_singleton_iff] at hqp; exact hqp ▸ hpU)⟩).1
  have hi : Continuous i :=
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  let f : Y → X.Carrier := alexandroffCollapse W p e
  have hf : Continuous f := continuous_alexandroffCollapse W p e
  have hfi : ∀ q : ↥(Uᶜ), f (i q) = q.1 := by
    intro q
    let q' : ({p}ᶜ : Set X.Carrier) :=
      ⟨q.1, fun hqp => q.2 (by rw [mem_singleton_iff] at hqp; exact hqp ▸ hpU)⟩
    show alexandroffCollapse W p e (e.symm q').1 = q.1
    unfold alexandroffCollapse
    have huW : (e.symm q' : Y) ∈ (W : Set Y) := (e.symm q').2
    simp only [dif_pos huW]
    have hEq : (⟨(e.symm q' : Y), huW⟩ : W) = e.symm q' := rfl
    rw [hEq, e.apply_symm_apply]
  have gen : ∀ {v w : X.Carrier} (eq : v = w) (P : Path v v), P.Homotopic (Path.refl v) →
      (P.cast eq.symm eq.symm).Homotopic (Path.refl w) := by
    intro v w eq P hP; subst eq; simpa using hP
  have hnull : ∀ (w : X.Carrier) (hw : w ∉ U) (δ : Path w w), (∀ t, δ t ∉ U) →
      δ.Homotopic (Path.refl w) := by
    intro w hw δ hδ
    let w' : ↥(Uᶜ) := ⟨w, hw⟩
    let δ' : Path w' w' :=
      { toFun := fun t => ⟨δ t, hδ t⟩
        continuous_toFun := δ.continuous.subtype_mk _
        source' := by apply Subtype.ext; simp [w']
        target' := by apply Subtype.ext; simp [w'] }
    have h1 := (SimplyConnectedSpace.paths_homotopic (δ'.map hi) (Path.refl (i w'))).map
      (⟨f, hf⟩ : C(Y, X.Carrier))
    have h1' : ((δ'.map hi).map hf).Homotopic (Path.refl (f (i w'))) := by
      have hrefl : ((Path.refl (i w')).map (⟨f, hf⟩ : C(Y, X.Carrier)).continuous) =
          Path.refl (f (i w')) := by ext; rfl
      rw [hrefl] at h1
      exact h1
    have h2 := gen (hfi w') _ h1'
    have h3 : (((δ'.map hi).map hf).cast (hfi w').symm (hfi w').symm) = δ := by
      ext t; exact hfi (δ' t)
    rw [h3] at h2
    exact h2
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  obtain ⟨cx, cy, δ, gx, gy, hδ, hhom⟩ :=
    pathAvoids_all hV hVo hKc hKV hUK ha1 ha haK hc hA γ
  have hδn := hnull (a x) (fun h => haK x (hUK h)) δ hδ
  have hcc := good_unique hV gx gy
  rw [← Path.Homotopic.Quotient.eq] at hhom hδn hcc ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, hδn, hcc, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans] at hhom
  rw [Path.Homotopic.Quotient.mk_refl]
  calc Path.Homotopic.Quotient.mk γ
      = Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk cy))
          (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk cy)
            (Path.Homotopic.Quotient.mk γ)) := by
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    _ = Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk cy))
          (Path.Homotopic.Quotient.mk cy) := by rw [hhom]
    _ = _ := Path.Homotopic.Quotient.symm_trans _

end CollapseAndFactor

end SmoothConnectedSumFactors

theorem solution
    (M A B : SmoothThreeManifold) (h : IsSmoothConnectedSum M A B)
    [SimplyConnectedSpace M.Carrier] :
    SimplyConnectedSpace A.Carrier ∧ SimplyConnectedSpace B.Carrier := by
  obtain ⟨U, V, pA, pB, -, ⟨dA⟩, ⟨dB⟩, -⟩ := h
  exact ⟨SmoothConnectedSumFactors.simplyConnected_of_punctured_open A pA U dA.toHomeomorph,
    SmoothConnectedSumFactors.simplyConnected_of_punctured_open B pB V dB.toHomeomorph⟩
