-- Prove2me | solution 1 for WhitneyEmbedding.local_self_transverse_critical_value_cover
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:19:50.499906+00:00
-- url     : https://prove2.me/submissions/07fb698a-68e3-4241-ac56-dcdd54b4ee04

import Theorems.hex_99.hex_ff.Thm_WhitneyEmbedding_kernel_linear_maps_column_parametrization

open Function Filter Module Set Topology
open scoped ContDiff InnerProductSpace

set_option hygiene false in
local notation "𝔻" => EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) ×
  EuclideanSpace ℝ (Fin (k * (N - 1))))

set_option hygiene false in
local notation "𝓗" => EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)

set_option maxHeartbeats 1000000 in
theorem solution (n N : ℕ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hg₁ : ContDiffOn ℝ ∞ g₁ V₁) (hg₂ : ContDiffOn ℝ ∞ g₂ V₂)
    (k : ℕ) (hk : 2 * n ≤ k) :
    ∃ (f : ℕ → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)))
      (U : ℕ → Set (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (a b : EuclideanSpace ℝ (Fin n)),
        a ∈ V₁ → b ∈ V₂ → g₁ a ≠ g₂ b → L (g₁ a) = L (g₂ b) →
        Submodule.span ℝ (L '' Set.range (fderiv ℝ g₁ a) ∪ L '' Set.range (fderiv ℝ g₂ b)) ≠ ⊤ →
        ∃ i, ∃ z ∈ U i, ¬ Surjective (fderiv ℝ (f i) z) ∧ f i z = L := by
  classical
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨fun _ => id, fun _ => ∅, fun _ => isOpen_empty, fun _ => contDiffOn_id, ?_⟩
    intro L a b _ _ hne
    exact absurd (by ext i; exact i.elim0) hne
  choose Ψ Φ hΨs hΦ hΨr using
    WhitneyEmbedding.kernel_linear_maps_column_parametrization N k
  -- dimension bookkeeping: pad the parameter domain up to dimension `N * k`
  have hfinH : finrank ℝ 𝓗 = N * k := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
      (F' := EuclideanSpace ℝ (Fin k))).finrank_eq, Module.finrank_linearMap,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hNk : k * (N - 1) + k = N * k := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_lt hN
    simp only [zero_add, Nat.add_sub_cancel]
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = N * k - (n + (n + k * (N - 1))) := ⟨_, rfl⟩
  have hfinD : finrank ℝ (𝔻 × EuclideanSpace ℝ (Fin r)) = finrank ℝ 𝓗 := by
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin, hfinH]
    omega
  obtain ⟨J, hJ⟩ : ∃ J : 𝓗 →L[ℝ] 𝔻, Surjective J := by
    let e := ContinuousLinearEquiv.ofFinrankEq hfinD
    refine ⟨(ContinuousLinearMap.fst ℝ 𝔻 (EuclideanSpace ℝ (Fin r))).comp
      (e.symm : 𝓗 →L[ℝ] 𝔻 × EuclideanSpace ℝ (Fin r)), fun p => ⟨e (p, 0), ?_⟩⟩
    simp
  -- the difference map `w'(a, b, c) = g₁ a - g₂ b`
  have hS0o : IsOpen (V₁ ×ˢ (V₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (k * (N - 1))))))) :=
    hV₁.prod (hV₂.prod isOpen_univ)
  obtain ⟨w', hw'⟩ : ∃ w' : 𝔻 → EuclideanSpace ℝ (Fin N),
      ∀ p, w' p = g₁ p.1 - g₂ p.2.1 := ⟨_, fun _ => rfl⟩
  have hw'c : ContDiffOn ℝ ∞ w'
      (V₁ ×ˢ (V₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (k * (N - 1))))))) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : 𝔻 => g₁ p.1)
        (V₁ ×ˢ (V₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (k * (N - 1))))))) :=
      hg₁.comp contDiff_fst.contDiffOn (fun p hp => hp.1)
    have h2 : ContDiffOn ℝ ∞ (fun p : 𝔻 => g₂ p.2.1)
        (V₁ ×ˢ (V₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (k * (N - 1))))))) :=
      hg₂.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun p hp => hp.2.1)
    exact (h1.sub h2).congr (fun p _ => hw' p)
  have hopen : ∀ m : Fin N, IsOpen {w : EuclideanSpace ℝ (Fin N) | w m ≠ 0} := fun m =>
    isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) m).continuous continuous_const
  obtain ⟨W, hW⟩ : ∃ W : Fin N → Set 𝔻, ∀ m, W m =
      (V₁ ×ˢ (V₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (k * (N - 1))))))) ∩
        w' ⁻¹' {w | w m ≠ 0} := ⟨_, fun _ => rfl⟩
  have hWo : ∀ m, IsOpen (W m) := fun m => by
    rw [hW]; exact hw'c.continuousOn.isOpen_inter_preimage hS0o (hopen m)
  have hFc : ∀ m : Fin N, ContDiffOn ℝ ∞ (fun p : 𝔻 => Ψ m (w' p) p.2.2) (W m) := fun m => by
    rw [hW]
    exact ((hΨs m).comp (hw'c.mono inter_subset_left) (fun p hp => hp.2)).clm_apply
      (contDiff_snd.comp contDiff_snd).contDiffOn
  refine ⟨fun i => if h : i < N then fun z => Ψ ⟨i, h⟩ (w' (J z)) (J z).2.2 else fun _ => 0,
    fun i => if h : i < N then J ⁻¹' W ⟨i, h⟩ else ∅, fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hWo _).preimage J.continuous
    · exact isOpen_empty
  · dsimp only
    split_ifs with h
    · exact ((hFc _).comp J.contDiff.contDiffOn (fun z hz => hz)).of_le
        (by exact_mod_cast le_top)
    · exact contDiffOn_const
  intro L a b ha hb hne hLeq hspan
  set w0 := g₁ a - g₂ b with hw0def
  have hw0 : w0 ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨m, hm⟩ : ∃ m : Fin N, w0 m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (by ext i; simpa using hcon i)
  have hLw0 : L w0 = 0 := by rw [hw0def, map_sub, hLeq, sub_self]
  obtain ⟨c, hc⟩ := (hΨr m w0 hm L).1 hLw0
  set p0 : 𝔻 := (a, (b, c)) with hp0def
  have hwp0 : w' p0 = w0 := (hw' p0).trans rfl
  have hp0W : p0 ∈ W m := by
    rw [hW]
    refine ⟨⟨ha, hb, mem_univ _⟩, ?_⟩
    show w' p0 m ≠ 0
    rw [hwp0]; exact hm
  obtain ⟨z, hJz⟩ := hJ p0
  -- derivatives at the bad point
  have hd₁ : HasFDerivAt g₁ (fderiv ℝ g₁ a) a :=
    ((hg₁.differentiableOn (by simp)) a ha |>.differentiableAt (hV₁.mem_nhds ha)).hasFDerivAt
  have hd₂ : HasFDerivAt g₂ (fderiv ℝ g₂ b) b :=
    ((hg₂.differentiableOn (by simp)) b hb |>.differentiableAt (hV₂.mem_nhds hb)).hasFDerivAt
  obtain ⟨Dw, hw'd, hDw⟩ : ∃ Dw : 𝔻 →L[ℝ] EuclideanSpace ℝ (Fin N), HasFDerivAt w' Dw p0 ∧
      ∀ η : 𝔻, Dw η = fderiv ℝ g₁ a η.1 - fderiv ℝ g₂ b η.2.1 := by
    have h1 : HasFDerivAt (fun p : 𝔻 => g₁ p.1)
        ((fderiv ℝ g₁ a).comp (ContinuousLinearMap.fst ℝ _ _)) p0 :=
      hd₁.comp p0 hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : 𝔻 => g₂ p.2.1)
        ((fderiv ℝ g₂ b).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))) p0 :=
      hd₂.comp p0 hasFDerivAt_snd.fst
    exact ⟨_, (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall hw'), fun η => rfl⟩
  have hΨd : HasFDerivAt (Ψ m) (fderiv ℝ (Ψ m) w0) (w' p0) := by
    rw [hwp0]
    exact ((hΨs m).differentiableOn (by simp) w0 hm |>.differentiableAt
      ((hopen m).mem_nhds hm)).hasFDerivAt
  obtain ⟨DF, hFd⟩ : ∃ DF : 𝔻 →L[ℝ] 𝓗, HasFDerivAt (fun p : 𝔻 => Ψ m (w' p) p.2.2) DF p0 :=
    ⟨_, (hΨd.comp p0 hw'd).clm_apply hasFDerivAt_snd.snd⟩
  -- the key identity: `p ↦ Ψ_{w'(p)}(p.2.2) (w'(p))` vanishes near `p0`
  have hzero : HasFDerivAt (fun p : 𝔻 => Ψ m (w' p) p.2.2 (w' p))
      (0 : 𝔻 →L[ℝ] EuclideanSpace ℝ (Fin k)) p0 := by
    refine (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin k)) p0).congr_of_eventuallyEq ?_
    filter_upwards [(hWo m).mem_nhds hp0W] with p hp
    rw [hW] at hp
    exact (hΨr m (w' p) hp.2 _).2 ⟨_, rfl⟩
  have hid := (hFd.clm_apply hw'd).unique hzero
  refine ⟨m.val, z, ?_, ?_, ?_⟩
  · dsimp only
    rw [dif_pos m.2]
    show J z ∈ W m
    rw [hJz]; exact hp0W
  · dsimp only
    rw [dif_pos m.2]
    show ¬ Surjective (fderiv ℝ (fun z => Ψ m (w' (J z)) (J z).2.2) z)
    have hFd' : HasFDerivAt (fun p : 𝔻 => Ψ m (w' p) p.2.2) DF (J z) := by
      rw [hJz]; exact hFd
    have hfd : fderiv ℝ (fun z => Ψ m (w' (J z)) (J z).2.2) z = DF.comp J :=
      (hFd'.comp z J.hasFDerivAt).fderiv
    rw [hfd]
    intro hsurj
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => hspan (Submodule.orthogonal_eq_bot_iff.1 h))
    obtain ⟨δ, hδ⟩ := hsurj ((innerSL ℝ w0).smulRight v)
    have hDFη : DF (J δ) = (innerSL ℝ w0).smulRight v := hδ
    have h1 := congrArg (fun T => T (J δ)) hid
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply] at h1
    have hc' : Ψ m w0 p0.2.2 = L := hc
    rw [hDFη, hwp0, hc', hDw, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at h1
    have h2 := congrArg (fun x => ⟪x, v⟫_ℝ) h1
    simp only [inner_add_left, map_sub, inner_sub_left, real_inner_smul_left,
      inner_zero_left] at h2
    have hA : ⟪L (fderiv ℝ g₁ a (J δ).1), v⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Or.inl ⟨_, ⟨(J δ).1, rfl⟩, rfl⟩)) hvS
    have hB : ⟪L (fderiv ℝ g₂ b (J δ).2.1), v⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Or.inr ⟨_, ⟨(J δ).2.1, rfl⟩, rfl⟩)) hvS
    rw [hA, hB, sub_self, zero_add] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · exact hw0 (inner_self_eq_zero.1 h)
    · exact hv0 (inner_self_eq_zero.1 h)
  · dsimp only
    rw [dif_pos m.2]
    show Ψ m (w' (J z)) (J z).2.2 = L
    rw [hJz, hwp0]
    exact hc
