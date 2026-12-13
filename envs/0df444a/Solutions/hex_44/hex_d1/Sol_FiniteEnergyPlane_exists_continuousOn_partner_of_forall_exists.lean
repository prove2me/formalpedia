-- Prove2me | solution 1 for FiniteEnergyPlane.exists_continuousOn_partner_of_forall_exists
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:24:01.95498+00:00
-- url     : https://prove2.me/submissions/114b378a-b5fa-4e58-b0df-debb6ced2205

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Continuity of a partner map into a compact set on which `f` is injective. -/
lemma t114f_continuousOn_partner {X : Type*} [TopologicalSpace X] [T2Space X] (f : ℂ → X)
    (K : Set ℂ) (hK : IsCompact K) (hfK : ContinuousOn f K) (hinj : Set.InjOn f K)
    (B : Set ℂ) (hfB : ContinuousOn f B) (g : ℂ → ℂ) (hgK : Set.MapsTo g B K)
    (hfg : ∀ z ∈ B, f (g z) = f z) : ContinuousOn g B := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set e : K → X := fun k => f k with he
  have hec : Continuous e := hfK.restrict
  have hei : Function.Injective e := fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
  have hemb : Topology.IsClosedEmbedding e := hec.isClosedEmbedding hei
  set g' : B → K := fun z => ⟨g z, hgK z.2⟩ with hg'
  have hcomp : Continuous (e ∘ g') := by
    have : e ∘ g' = B.restrict f := by
      funext z; simp only [Function.comp, he, hg', Set.restrict_apply]; exact hfg z z.2
    rw [this]; exact hfB.restrict
  have hg'c : Continuous g' := hemb.isInducing.continuous_iff.2 hcomp
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_subtype_val.comp hg'c

/-- Baire selection of a continuous partner map. Let `f : ℂ → X` be continuous on open sets `W`
and `V`, locally injective on `V`, and suppose every point of `W` outside a countable set `E`
has a different point of `V` with the same image under `f`. Then on some ball in `W` there is a
continuous map `g` into `V` with `f ∘ g = f` and `g z₁ ≠ z₁` at the centre. -/
theorem exists_continuousOn_partner_of_forall_exists_aux {X : Type*} [TopologicalSpace X]
    [T2Space X] (f : ℂ → X) (W V : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hV : IsOpen V)
    (hfW : ContinuousOn f W) (hfV : ContinuousOn f V)
    (hloc : ∀ ζ ∈ V, ∃ δ > (0 : ℝ), Set.InjOn f (ball ζ δ))
    (E : Set ℂ) (hE : E.Countable) (hpart : ∀ z ∈ W \ E, ∃ z' ∈ V, z' ≠ z ∧ f z' = f z) :
    ∃ z₁ : ℂ, ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ, ball z₁ r ⊆ W ∧ ContinuousOn g (ball z₁ r) ∧
      Set.MapsTo g (ball z₁ r) V ∧ g z₁ ≠ z₁ ∧ ∀ z ∈ ball z₁ r, f (g z) = f z := by
  classical
  -- countable cover of `V` by closed balls inside `V` on which `f` is injective
  have hloc' : ∀ ζ ∈ V, ∃ δ > (0 : ℝ), closedBall ζ δ ⊆ V ∧ Set.InjOn f (closedBall ζ δ) := by
    intro ζ hζ
    obtain ⟨δ, hδ, hinj⟩ := hloc ζ hζ
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV ζ hζ
    refine ⟨min δ ε / 2, by positivity, fun x hx => hεV ?_, hinj.mono fun x hx => ?_⟩
    · have := mem_closedBall.1 hx
      rw [mem_ball]; linarith [min_le_right δ ε]
    · have := mem_closedBall.1 hx
      rw [mem_ball]; linarith [min_le_left δ ε]
  choose! δ hδ hδV hδinj using hloc'
  obtain ⟨T, hTV, hTc, hTcov⟩ := TopologicalSpace.isOpen_biUnion_countable V
    (fun ζ => ball ζ (δ ζ)) (fun ζ _ => isOpen_ball)
  have hVcov : V ⊆ ⋃ ζ ∈ T, ball ζ (δ ζ) := by
    rw [hTcov]; intro x hx; exact Set.mem_biUnion hx (mem_ball_self (hδ x hx))
  -- a closed ball in `W`
  obtain ⟨z₀, hz₀⟩ := hWne
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW z₀ hz₀
  set Bc : Set ℂ := closedBall z₀ (ρ / 2) with hBc
  have hBcW : Bc ⊆ W := fun x hx => hρW (by
    rw [mem_ball]; have := mem_closedBall.1 hx; linarith)
  -- the closed sets
  set C : T × ℕ → Set ℂ := fun p => {z | z ∈ Bc ∧ ∃ z' ∈ closedBall (p.1 : ℂ) (δ p.1),
    1 / ((p.2 : ℝ) + 1) ≤ dist z' z ∧ f z' = f z} with hC
  have hCcl : ∀ p, IsClosed (C p) := by
    intro p
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨zs, hzsC, hzs⟩ := mem_closure_iff_seq_limit.1 hz
    have hzB : z ∈ Bc := isClosed_closedBall.mem_of_tendsto hzs
      (Eventually.of_forall fun k => (hzsC k).1)
    choose zs' hzs'K hzs'd hzs'f using fun k => (hzsC k).2
    obtain ⟨z', hz'K, φ, hφ, hlim⟩ := (isCompact_closedBall (p.1 : ℂ) (δ p.1)).tendsto_subseq hzs'K
    have hzsφ : Tendsto (fun k => zs (φ k)) atTop (𝓝 z) := hzs.comp hφ.tendsto_atTop
    refine ⟨hzB, z', hz'K, ?_, ?_⟩
    · exact ge_of_tendsto (hlim.dist hzsφ) (Eventually.of_forall fun k => hzs'd (φ k))
    · have hK : closedBall (p.1 : ℂ) (δ p.1) ⊆ V := hδV p.1 (hTV p.1.2)
      have h1 : Tendsto (fun k => f (zs' (φ k))) atTop (𝓝 (f z')) :=
        ((hfV z' (hK hz'K)).mono hK).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hzs'K (φ k)⟩)
      have h2 : Tendsto (fun k => f (zs (φ k))) atTop (𝓝 (f z)) :=
        ((hfW z (hBcW hzB)).mono hBcW).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hzsφ, Eventually.of_forall fun k => (hzsC (φ k)).1⟩)
      exact tendsto_nhds_unique h1 (h2.congr fun k => (hzs'f (φ k)).symm)
  -- Baire
  haveI : Countable T := hTc.to_subtype
  haveI : Countable E := hE.to_subtype
  set F : Option (T × ℕ) ⊕ E → Set ℂ := fun i => match i with
    | Sum.inl none => (ball z₀ (ρ / 2))ᶜ
    | Sum.inl (some p) => C p
    | Sum.inr e => {(e : ℂ)} with hF
  have hFcl : ∀ i, IsClosed (F i) := by
    intro i
    rcases i with (_ | p) | e
    · exact isOpen_ball.isClosed_compl
    · exact hCcl p
    · exact isClosed_singleton
  have hFcov : ⋃ i, F i = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    by_cases hzb : z ∈ ball z₀ (ρ / 2)
    · by_cases hzE : z ∈ E
      · exact Set.mem_iUnion.2 ⟨Sum.inr ⟨z, hzE⟩, rfl⟩
      · have hzW : z ∈ W := hBcW (ball_subset_closedBall hzb)
        obtain ⟨z', hz'V, hne, hfz⟩ := hpart z ⟨hzW, hzE⟩
        obtain ⟨ζ, hζT, hz'ζ⟩ := Set.mem_iUnion₂.1 (hVcov hz'V)
        have hd : 0 < dist z' z := dist_pos.2 hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
        refine Set.mem_iUnion.2 ⟨Sum.inl (some (⟨ζ, hζT⟩, n)), ball_subset_closedBall hzb,
          z', ball_subset_closedBall hz'ζ, hn.le, hfz⟩
    · exact Set.mem_iUnion.2 ⟨Sum.inl none, hzb⟩
  have hdense := dense_iUnion_interior_of_closed hFcl hFcov
  obtain ⟨z₁, hz₁b, hz₁i⟩ := hdense.inter_open_nonempty (ball z₀ (ρ / 2)) isOpen_ball
    ⟨z₀, mem_ball_self (by positivity)⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz₁i
  rcases i with (_ | p) | e
  · exact absurd hz₁b (interior_subset hi)
  · obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 isOpen_interior z₁ hi
    have hrC' : ball z₁ r ⊆ C p := hrC.trans interior_subset
    set K := closedBall (p.1 : ℂ) (δ p.1) with hKdef
    have hK : K ⊆ V := hδV p.1 (hTV p.1.2)
    set g : ℂ → ℂ := fun z => if h : ∃ z' ∈ K, 1 / ((p.2 : ℝ) + 1) ≤ dist z' z ∧ f z' = f z
      then h.choose else z with hg
    have hgspec : ∀ z ∈ ball z₁ r, g z ∈ K ∧ 1 / ((p.2 : ℝ) + 1) ≤ dist (g z) z ∧
        f (g z) = f z := by
      intro z hz
      have h := (hrC' hz).2
      have e : g z = h.choose := by rw [hg]; exact dif_pos h
      rw [e]; exact h.choose_spec
    have hBW : ball z₁ r ⊆ W := fun x hx => hBcW (hrC' hx).1
    refine ⟨z₁, r, hr, g, hBW, ?_, fun z hz => hK (hgspec z hz).1, ?_,
      fun z hz => (hgspec z hz).2.2⟩
    · exact t114f_continuousOn_partner f K (isCompact_closedBall _ _) (hfV.mono hK)
        (hδinj p.1 (hTV p.1.2)) _ (hfW.mono hBW) g (fun z hz => (hgspec z hz).1)
        (fun z hz => (hgspec z hz).2.2)
    · intro h
      have := (hgspec z₁ (mem_ball_self hr)).2.1
      rw [h, dist_self] at this
      have : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) := by positivity
      linarith
  · have : interior ({(e : ℂ)} : Set ℂ) = ∅ := interior_singleton _
    simp only [hF, this] at hi
    exact hi.elim

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology

theorem solution {X : Type*} [TopologicalSpace X]
    [T2Space X] (f : ℂ → X) (W V : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hV : IsOpen V)
    (hfW : ContinuousOn f W) (hfV : ContinuousOn f V)
    (hloc : ∀ ζ ∈ V, ∃ δ > (0 : ℝ), Set.InjOn f (ball ζ δ))
    (E : Set ℂ) (hE : E.Countable) (hpart : ∀ z ∈ W \ E, ∃ z' ∈ V, z' ≠ z ∧ f z' = f z) :
    ∃ z₁ : ℂ, ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ, ball z₁ r ⊆ W ∧ ContinuousOn g (ball z₁ r) ∧
      Set.MapsTo g (ball z₁ r) V ∧ g z₁ ≠ z₁ ∧ ∀ z ∈ ball z₁ r, f (g z) = f z :=
  exists_continuousOn_partner_of_forall_exists_aux f W V hW hWne hV hfW hfV hloc E hE hpart
