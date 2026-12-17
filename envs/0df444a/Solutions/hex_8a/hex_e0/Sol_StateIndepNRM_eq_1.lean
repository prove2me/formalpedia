-- Prove2me | solution 1 for StateIndepNRM.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:26:21.648864+00:00
-- url     : https://prove2.me/submissions/e730885f-9cb4-4be9-bc13-afed2fa7b635

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy

open MeasureTheory Set StateIndepNRM
open scoped Classical

section Helpers

/-! ### Part 1: Finite-dimensional convex integral membership and Jensen's inequality -/

private lemma convex_integral_zero_mem_of_submodule :
    ∀ (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (V : Submodule ℝ E) (_hV : Module.finrank ℝ V ≤ d)
      {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {S : Set E} (_hS : Convex ℝ S) (_hSV : S ⊆ (V : Set E))
      {f : Ω → E} (_hf_int : Integrable f P) (_hf_mem : ∀ᵐ ω ∂P, f ω ∈ S)
      (_hf_zero : ∫ ω, f ω ∂P = 0),
      (0 : E) ∈ S := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ V hV Ω _ P _ S _ hSV f _ hf_mem _
    have hV0 : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
    obtain ⟨ω, hω⟩ := hf_mem.exists
    have hmemV : f ω ∈ V := hSV hω
    rw [hV0, Submodule.mem_bot] at hmemV
    rwa [← hmemV]
  | succ d ih =>
    intro E _ _ _ V hV Ω _ P _ S hS hSV f hf_int hf_mem hf_zero
    by_contra h0S
    obtain ⟨ω₀, hω₀⟩ := hf_mem.exists
    have hS_ne : S.Nonempty := ⟨f ω₀, hω₀⟩
    -- Case 1: Submodule.span ℝ S < V
    have hspan_le : Submodule.span ℝ S ≤ V := Submodule.span_le.mpr hSV
    by_cases hspan_lt : Submodule.span ℝ S < V
    · have hfin : Module.finrank ℝ (Submodule.span ℝ S) < Module.finrank ℝ V :=
        Submodule.finrank_lt_finrank_of_lt hspan_lt
      exact h0S (ih (Submodule.span ℝ S) (Nat.le_of_lt_succ (lt_of_lt_of_le hfin hV))
        hS Submodule.subset_span hf_int hf_mem hf_zero)
    have hspan_eq : Submodule.span ℝ S = V := eq_of_le_of_not_lt hspan_le hspan_lt
    -- Case 2: vectorSpan ℝ S < V
    have hvspan_le : vectorSpan ℝ S ≤ V := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact V.sub_mem (hSV hx) (hSV hy)
    by_cases hvspan_lt : vectorSpan ℝ S < V
    · -- Pick a linear functional vanishing on vectorSpan ℝ S and nonzero on V
      let W : Submodule ℝ V := Submodule.comap V.subtype (vectorSpan ℝ S)
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        apply ne_of_lt hvspan_lt
        apply le_antisymm hvspan_le
        intro v hv
        have : (⟨v, hv⟩ : V) ∈ W := by rw [htop]; trivial
        exact this
      obtain ⟨ψV, hψV_ne, hψV_ker⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hW_ne_top)
      obtain ⟨ψ, hψ_ext⟩ := LinearMap.exists_extend ψV
      let φ : E →L[ℝ] ℝ := ψ.toContinuousLinearMap
      have hφ_on_vspan : ∀ u ∈ vectorSpan ℝ S, φ u = 0 := by
        intro u hu
        have huV : u ∈ V := hvspan_le hu
        have hmemW : (⟨u, huV⟩ : V) ∈ W := hu
        have h1 : φ u = ψV ⟨u, huV⟩ := by
          change ψ (V.subtype ⟨u, huV⟩) = ψV ⟨u, huV⟩
          exact LinearMap.congr_fun hψ_ext ⟨u, huV⟩
        rw [h1]
        exact LinearMap.mem_ker.mp (hψV_ker hmemW)
      have hφ_const : ∀ x ∈ S, φ x = φ (f ω₀) := by
        intro x hx
        have hsub : x - f ω₀ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hx hω₀
        have h0 := hφ_on_vspan (x - f ω₀) hsub
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have hφ_int_eq : ∫ ω, φ (f ω) ∂P = φ (f ω₀) := by
        have hae : (fun ω => φ (f ω)) =ᵐ[P] fun _ => φ (f ω₀) :=
          hf_mem.mono fun ω hω => hφ_const (f ω) hω
        rw [integral_congr_ae hae, integral_const]
        simp
      have hφ_int_zero : ∫ ω, φ (f ω) ∂P = 0 := by
        rw [φ.integral_comp_comm hf_int, hf_zero, map_zero]
      have hφ_x0 : φ (f ω₀) = 0 := by linarith
      have hφ_S : ∀ x ∈ S, φ x = 0 := fun x hx => (hφ_const x hx).trans hφ_x0
      apply hψV_ne
      ext ⟨v, hv⟩
      have hv_span : v ∈ Submodule.span ℝ S := hspan_eq.symm ▸ hv
      have hker : Submodule.span ℝ S ≤ LinearMap.ker φ.toLinearMap :=
        Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (hφ_S x hx)
      have hφv : φ v = 0 := LinearMap.mem_ker.mp (hker hv_span)
      have h1 : ψV ⟨v, hv⟩ = φ v := by
        change ψV ⟨v, hv⟩ = ψ (V.subtype ⟨v, hv⟩)
        exact (LinearMap.congr_fun hψ_ext ⟨v, hv⟩).symm
      rw [h1, hφv]; rfl
    -- Case 3: vectorSpan ℝ S = V
    have hvspan_eq : vectorSpan ℝ S = V := eq_of_le_of_not_lt hvspan_le hvspan_lt
    let SV : Set V := V.subtype ⁻¹' S
    have hSV_conv : Convex ℝ SV := hS.linear_preimage V.subtype
    have hSV_ne : SV.Nonempty := ⟨⟨f ω₀, hSV hω₀⟩, hω₀⟩
    have h0_not_SV : (0 : V) ∉ SV := h0S
    have haff_SV : affineSpan ℝ SV = ⊤ := by
      have hdir : (affineSpan ℝ SV).direction = ⊤ := by
        rw [direction_affineSpan]
        apply top_unique
        intro v _
        have hv_vspan : (v : E) ∈ vectorSpan ℝ S := hvspan_eq.symm ▸ v.2
        have hmap : Submodule.map V.subtype (vectorSpan ℝ SV) = vectorSpan ℝ S := by
          rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, haS, ⟨b, hb⟩, hbS, rfl⟩, rfl⟩
            exact ⟨a, haS, b, hbS, rfl⟩
          · rintro ⟨a, haS, b, hbS, rfl⟩
            exact ⟨(⟨a, hSV haS⟩ : V) -ᵥ (⟨b, hSV hbS⟩ : V),
              ⟨(⟨a, hSV haS⟩ : V), haS, (⟨b, hSV hbS⟩ : V), hbS, rfl⟩, rfl⟩
        rw [← hmap] at hv_vspan
        rcases hv_vspan with ⟨w, hw, hweq⟩
        have : w = v := Subtype.ext hweq
        rwa [← this]
      ext x
      simp only [AffineSubspace.mem_top, iff_true]
      obtain ⟨y₀, hy₀⟩ := hSV_ne
      have hy₀_aff : y₀ ∈ affineSpan ℝ SV := subset_affineSpan ℝ SV hy₀
      have hsub : x -ᵥ y₀ ∈ (affineSpan ℝ SV).direction := by rw [hdir]; trivial
      simpa using AffineSubspace.vadd_mem_of_mem_direction hsub hy₀_aff
    have hint_ne : (interior SV).Nonempty :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top hSV_conv).mpr haff_SV
    have h0_not_int : (0 : V) ∉ interior SV := fun h => h0_not_SV (interior_subset h)
    obtain ⟨φV, hφV⟩ := geometric_hahn_banach_point_open hSV_conv.interior isOpen_interior h0_not_int
    have hφV_pos : ∀ y ∈ interior SV, 0 < φV y := fun y hy => by
      have := hφV y hy; rwa [map_zero] at this
    have hφV_nonneg : ∀ x ∈ SV, 0 ≤ φV x := by
      intro x hx
      obtain ⟨y, hy⟩ := hint_ne
      by_contra hneg
      push Not at hneg
      -- For small t ∈ (0, 1), (1 - t) • x + t • y ∈ interior SV, yet φV becomes negative
      have hcont : Continuous (fun t : ℝ => φV ((1 - t) • x + t • y)) := by
        fun_prop
      have h0 : φV ((1 - (0 : ℝ)) • x + (0 : ℝ) • y) < 0 := by simpa using hneg
      have hnhds : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), φV ((1 - t) • x + t • y) < 0 :=
        (hcont.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
      have hIoo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      obtain ⟨t, ht_neg, ht_pos, ht_lt1⟩ := (hnhds.and hIoo).exists
      have hmem : (1 - t) • x + t • y ∈ interior SV := by
        let g : V → V := fun z => t⁻¹ • (z - (1 - t) • x)
        have hg_cont : Continuous g := by fun_prop
        have hW_open : IsOpen (g ⁻¹' interior SV) := isOpen_interior.preimage hg_cont
        have hW_mem : (1 - t) • x + t • y ∈ g ⁻¹' interior SV := by
          change t⁻¹ • ((1 - t) • x + t • y - (1 - t) • x) ∈ interior SV
          rwa [add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne']
        have hW_sub : g ⁻¹' interior SV ⊆ SV := by
          intro z hz
          have hgz : g z ∈ SV := interior_subset hz
          have hz_eq : z = (1 - t) • x + t • g z := by
            simp only [g, smul_inv_smul₀ ht_pos.ne', add_sub_cancel]
          rw [hz_eq]
          exact hSV_conv hx hgz (sub_nonneg.mpr ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
        exact mem_interior.mpr ⟨g ⁻¹' interior SV, hW_sub, hW_open, hW_mem⟩
      linarith [hφV_pos _ hmem]
    obtain ⟨y₀, hy₀⟩ := hint_ne
    have hφV_ne0 : φV y₀ ≠ 0 := ne_of_gt (hφV_pos y₀ hy₀)
    obtain ⟨ψ, hψ_ext⟩ := LinearMap.exists_extend φV.toLinearMap
    let φ : E →L[ℝ] ℝ := ψ.toContinuousLinearMap
    have hφ_on_V : ∀ v : V, φ v = φV v := fun v => by
      change ψ (V.subtype v) = φV.toLinearMap v
      exact LinearMap.congr_fun hψ_ext v
    have hφ_nonneg_ae : ∀ᵐ ω ∂P, 0 ≤ φ (f ω) :=
      hf_mem.mono fun ω hω => by
        have h1 := hφ_on_V ⟨f ω, hSV hω⟩
        rw [h1]
        exact hφV_nonneg ⟨f ω, hSV hω⟩ hω
    have hφ_int_zero : ∫ ω, φ (f ω) ∂P = 0 := by
      rw [φ.integral_comp_comm hf_int, hf_zero, map_zero]
    have hφ_ae_zero : (fun ω => φ (f ω)) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hφ_nonneg_ae (φ.integrable_comp hf_int)).mp hφ_int_zero
    let V' : Submodule ℝ E := V ⊓ LinearMap.ker φ.toLinearMap
    have hV'_lt : V' < V := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hy0_mem : (y₀ : E) ∈ V' := heq.symm ▸ y₀.2
      have hker : φ y₀ = 0 := LinearMap.mem_ker.mp hy0_mem.2
      rw [hφ_on_V y₀] at hker
      exact hφV_ne0 hker
    have hfin' : Module.finrank ℝ V' < Module.finrank ℝ V :=
      Submodule.finrank_lt_finrank_of_lt hV'_lt
    let S' : Set E := S ∩ (LinearMap.ker φ.toLinearMap : Set E)
    have hS'_conv : Convex ℝ S' := hS.inter (LinearMap.ker φ.toLinearMap).convex
    have hS'_sub : S' ⊆ (V' : Set E) := fun x hx => ⟨hSV hx.1, hx.2⟩
    have hf_mem' : ∀ᵐ ω ∂P, f ω ∈ S' :=
      hf_mem.and hφ_ae_zero |>.mono fun ω ⟨h1, h2⟩ => ⟨h1, LinearMap.mem_ker.mpr h2⟩
    have h0S' : (0 : E) ∈ S' :=
      ih V' (Nat.le_of_lt_succ (lt_of_lt_of_le hfin' hV)) hS'_conv hS'_sub hf_int hf_mem' hf_zero
    exact h0S h0S'.1

private lemma convex_integral_mem_of_finiteDimensional
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set E} (hS : Convex ℝ S) {f : Ω → E}
    (hf_int : Integrable f P) (hf_mem : ∀ᵐ ω ∂P, f ω ∈ S) :
    ∫ ω, f ω ∂P ∈ S := by
  let μ : E := ∫ ω, f ω ∂P
  let S' : Set E := (fun x => x - μ) '' S
  have hS' : Convex ℝ S' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_⟩
    simp only [smul_sub]
    rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
  let g : Ω → E := fun ω => f ω - μ
  have hg_int : Integrable g P := hf_int.sub (integrable_const μ)
  have hg_mem : ∀ᵐ ω ∂P, g ω ∈ S' := hf_mem.mono fun ω hω => ⟨f ω, hω, rfl⟩
  have hg_zero : ∫ ω, g ω ∂P = 0 := by
    rw [integral_sub hf_int (integrable_const μ), integral_const]
    simp [μ]
  have h0 : (0 : E) ∈ S' :=
    convex_integral_zero_mem_of_submodule (Module.finrank ℝ E) ⊤ (finrank_top ℝ E).le hS'
      (fun _ _ => trivial) hg_int hg_mem hg_zero
  rcases h0 with ⟨x, hx, hxeq⟩
  have : μ = x := by rw [sub_eq_zero] at hxeq; exact hxeq.symm
  change μ ∈ S
  rwa [this]

private lemma concaveOn_integral_le_of_finiteDimensional
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set E} {R : E → ℝ} (hR : ConcaveOn ℝ S R) {f : Ω → E}
    (hf_int : Integrable f P) (hRf_int : Integrable (fun ω => R (f ω)) P)
    (hf_mem : ∀ᵐ ω ∂P, f ω ∈ S) :
    ∫ ω, f ω ∂P ∈ S ∧ ∫ ω, R (f ω) ∂P ≤ R (∫ ω, f ω ∂P) := by
  let H : Set (E × ℝ) := {p | p.1 ∈ S ∧ p.2 ≤ R p.1}
  have hH_conv : Convex ℝ H := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ a b ha hb hab
    refine ⟨hR.1 hx₁ hx₂ ha hb hab, ?_⟩
    have hconc := hR.2 hx₁ hx₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc ⊢
    calc a * y₁ + b * y₂ ≤ a * R x₁ + b * R x₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
      _ ≤ R (a • x₁ + b • x₂) := hconc
  let F : Ω → E × ℝ := fun ω => (f ω, R (f ω))
  have hF_int : Integrable F P := hf_int.prodMk hRf_int
  have hF_mem : ∀ᵐ ω ∂P, F ω ∈ H := hf_mem.mono fun ω hω => ⟨hω, le_rfl⟩
  have hmem := convex_integral_mem_of_finiteDimensional hH_conv hF_int hF_mem
  have hF_eq : ∫ ω, F ω ∂P = (∫ ω, f ω ∂P, ∫ ω, R (f ω) ∂P) := by
    refine Prod.ext ?_ ?_
    · simpa [F] using ((ContinuousLinearMap.fst ℝ E ℝ).integral_comp_comm hF_int).symm
    · simpa [F] using ((ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm hF_int).symm
  rw [hF_eq] at hmem
  exact hmem

/-! ### Part 2: Piecewise-stationary geometry of `Instance` -/

private lemma instance_J_pos {M N : ℕ} (I : Instance M N) : 0 < I.J := by
  by_contra h
  have h0 : I.J = 0 := Nat.eq_zero_of_not_pos h
  have hlast : Fin.last I.J = (0 : Fin (I.J + 1)) := by
    ext; simp [h0]
  have hT0 : I.T = 0 := by rw [← I.s_last, hlast, I.s_zero]
  linarith [I.T_pos]

private lemma inPiece_unique {M N : ℕ} (I : Instance M N) {j₁ j₂ : Fin I.J} {t : ℝ}
    (h₁ : I.inPiece j₁ t) (h₂ : I.inPiece j₂ t) : j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hle_idx : j₁.succ ≤ j₂.castSucc := by
    change j₁.1 + 1 ≤ j₂.1
    exact hlt
  have hs_le : I.s j₁.succ ≤ I.s j₂.castSucc := I.s_strictMono.monotone hle_idx
  rcases h₁.2 with hlt1 | ⟨hlast1, _⟩
  · linarith [h₂.1]
  · have : j₁.1 + 1 = I.J := by
      have := congrArg Fin.val hlast1
      simpa using this
    omega

private lemma exists_inPiece {M N : ℕ} (I : Instance M N) {t : ℝ} (ht : t ∈ Icc 0 I.T) :
    ∃ j : Fin I.J, I.inPiece j t := by
  have hJ : 0 < I.J := instance_J_pos I
  by_cases htT : t = I.T
  · refine ⟨⟨I.J - 1, Nat.sub_lt hJ one_pos⟩, ?_, Or.inr ⟨?_, htT⟩⟩
    · rw [htT, ← I.s_last]
      exact I.s_strictMono.monotone (by change I.J - 1 ≤ I.J; omega)
    · ext; simp; omega
  · have ht_lt : t < I.T := lt_of_le_of_ne ht.2 htT
    let S : Finset (Fin (I.J + 1)) := Finset.univ.filter (fun i => I.s i ≤ t)
    have h0S : (0 : Fin (I.J + 1)) ∈ S := by
      simp [S, I.s_zero, ht.1]
    let m : Fin (I.J + 1) := S.max' ⟨0, h0S⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hm_le : I.s m ≤ t := (Finset.mem_filter.mp hm_mem).2
    have hm_lt : m.1 < I.J := by
      by_contra hge
      have hm_eq : m = Fin.last I.J := by
        ext
        simp only [Fin.val_last]
        have := m.isLt
        omega
      rw [hm_eq, I.s_last] at hm_le
      linarith
    let j : Fin I.J := ⟨m.1, hm_lt⟩
    refine ⟨j, hm_le, Or.inl ?_⟩
    by_contra hge
    push Not at hge
    have hsucc_mem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hle_m : j.succ ≤ m := Finset.le_max' S j.succ hsucc_mem
    have : m.1 + 1 ≤ m.1 := hle_m
    omega

private lemma inPiece_of_mem_Ico {M N : ℕ} (I : Instance M N) (j : Fin I.J) {t : ℝ}
    (ht : t ∈ Ico (I.s j.castSucc) (I.s j.succ)) : I.inPiece j t :=
  ⟨ht.1, Or.inl ht.2⟩

private lemma revRate_eq_of_inPiece {M N : ℕ} (I : Instance M N) {j : Fin I.J} {t : ℝ}
    (hj : I.inPiece j t) (x : Fin N → ℝ) : I.revRate t x = I.R j x := by
  unfold Instance.revRate
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro b _ hbj
    have hnb : ¬ I.inPiece b t := fun hb => hbj (inPiece_unique I hb hj)
    simp [hnb]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma revRate_zero {M N : ℕ} (I : Instance M N) (t : ℝ) : I.revRate t 0 = 0 := by
  unfold Instance.revRate
  simp [I.R_zero]

private lemma mem_Λ_of_mem_rateSet {M N : ℕ} (I : Instance M N) {j : Fin I.J} {t : ℝ}
    (hj : I.inPiece j t) {x : Fin N → ℝ} (hx : x ∈ I.rateSet t) : x ∈ I.Λ j := by
  rcases hx with ⟨j', hj', hx'⟩
  rwa [inPiece_unique I hj hj']

private lemma s_mem_Icc {M N : ℕ} (I : Instance M N) (i : Fin (I.J + 1)) :
    I.s i ∈ Icc 0 I.T := by
  refine ⟨?_, ?_⟩
  · rw [← I.s_zero]; exact I.s_strictMono.monotone (Fin.zero_le i)
  · rw [← I.s_last]; exact I.s_strictMono.monotone (Fin.le_last i)

private lemma measurableSet_inPiece {M N : ℕ} (I : Instance M N) (j : Fin I.J) :
    MeasurableSet {t : ℝ | I.inPiece j t} := by
  unfold Instance.inPiece
  refine MeasurableSet.inter measurableSet_Ici ?_
  refine MeasurableSet.union measurableSet_Iio ?_
  change MeasurableSet {t : ℝ | j.succ = Fin.last I.J ∧ t = I.T}
  by_cases h : j.succ = Fin.last I.J
  · have heq : {t : ℝ | j.succ = Fin.last I.J ∧ t = I.T} = {I.T} := by ext t; simp [h]
    rw [heq]; exact measurableSet_singleton I.T
  · have heq : {t : ℝ | j.succ = Fin.last I.J ∧ t = I.T} = ∅ := by ext t; simp [h]
    rw [heq]; exact MeasurableSet.empty

private lemma Ioc_subset_Ioc_T {M N : ℕ} (I : Instance M N) (j : Fin I.J) :
    Ioc (I.s j.castSucc) (I.s j.succ) ⊆ Ioc 0 I.T := by
  intro t ht
  exact ⟨lt_of_le_of_lt (s_mem_Icc I j.castSucc).1 ht.1,
    le_trans ht.2 (s_mem_Icc I j.succ).2⟩

private lemma detValue_zero_feasible {M N : ℕ} (I : Instance M N) :
    IsDetFeasible I (fun _ => 0) where
  measurable := measurable_const
  mem := fun t ht => by
    obtain ⟨j, hj⟩ := exists_inPiece I ht
    exact ⟨j, hj, I.zero_mem j⟩
  integrable := fun _ => intervalIntegrable_const
  rev_integrable := by
    have : (fun t => I.revRate t 0) = fun _ => 0 := funext (revRate_zero I)
    rw [this]; exact intervalIntegrable_const
  capacity := fun m => by simp

private lemma intervalIntegral_sum_pieces {M N : ℕ} (I : Instance M N) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 I.T) :
    ∫ t in (0 : ℝ)..I.T, f t = ∑ j : Fin I.J, ∫ t in I.s j.castSucc..I.s j.succ, f t := by
  have h1 : ∀ k : ℕ, (hk : k ≤ I.J) →
      ∑ j : Fin k, ∫ t in I.s ⟨j.1, by omega⟩..I.s ⟨j.1 + 1, by omega⟩, f t =
        ∫ t in (0 : ℝ)..I.s ⟨k, by omega⟩, f t := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (I.J + 1)) = 0 := rfl
      simp [h0, I.s_zero]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      symm
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hf.mono_set (uIcc_subset_uIcc (by simp [I.T_pos.le])
          (by simpa [uIcc_of_le I.T_pos.le] using s_mem_Icc I ⟨k, by omega⟩))
      · exact hf.mono_set (uIcc_subset_uIcc
          (by simpa [uIcc_of_le I.T_pos.le] using s_mem_Icc I ⟨k, by omega⟩)
          (by simpa [uIcc_of_le I.T_pos.le] using s_mem_Icc I ⟨k + 1, by omega⟩))
  have hfinal := h1 I.J le_rfl
  have hlast : (⟨I.J, Nat.lt_succ_self I.J⟩ : Fin (I.J + 1)) = Fin.last I.J := rfl
  rw [hlast, I.s_last] at hfinal
  exact hfinal.symm

private lemma piece_indicator_integral {M N : ℕ} (I : Instance M N) (j : Fin I.J) (c : ℝ) :
    ∫ t in (0 : ℝ)..I.T, (if I.inPiece j t then c else 0) =
      (I.s j.succ - I.s j.castSucc) * c := by
  have hle : I.s j.castSucc ≤ I.s j.succ := I.s_strictMono.monotone (by change j.1 ≤ j.1 + 1; omega)
  have hT : (0 : ℝ) ≤ I.T := I.T_pos.le
  rw [intervalIntegral.integral_of_le hT]
  have hae : (fun t => if I.inPiece j t then c else 0) =ᵐ[volume.restrict (Ioc 0 I.T)]
      (Ioc (I.s j.castSucc) (I.s j.succ)).indicator (fun _ => c) := by
    have hdiff : volume ({I.s j.castSucc, I.s j.succ} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    have hne : ∀ᵐ t ∂volume.restrict (Ioc 0 I.T), t ∉ ({I.s j.castSucc, I.s j.succ} : Set ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr hdiff] with t ht _
      exact ht
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with t ht_ne ht_Ioc
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht_ne
    by_cases hmem : t ∈ Ioc (I.s j.castSucc) (I.s j.succ)
    · have hlt : t < I.s j.succ := lt_of_le_of_ne hmem.2 ht_ne.2
      have hin : I.inPiece j t := ⟨hmem.1.le, Or.inl hlt⟩
      simp [hin, hmem]
    · have hnin : ¬ I.inPiece j t := by
        intro hin
        apply hmem
        refine ⟨lt_of_le_of_ne hin.1 (Ne.symm ht_ne.1), ?_⟩
        rcases hin.2 with hlt | ⟨hlast, htT⟩
        · exact hlt.le
        · rw [hlast, I.s_last]; exact htT.le
      simp [hnin, hmem]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc_T I j),
    setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]

private lemma piece_indicator_intervalIntegrable {M N : ℕ} (I : Instance M N) (j : Fin I.J) (c : ℝ) :
    IntervalIntegrable (fun t => if I.inPiece j t then c else 0) volume 0 I.T := by
  have h1 : (fun t => if I.inPiece j t then c else 0) =
      {t : ℝ | I.inPiece j t}.indicator (fun _ => c) := by
    ext t; simp [Set.indicator]
  rw [h1, intervalIntegrable_iff_integrableOn_Ioc_of_le I.T_pos.le]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator (measurableSet_inPiece I j)

/-! ### Part 3: Admissible policy integrability and piecewise-constant fluid reduction -/

private lemma admissible_lam_stronglyMeasurable {M N : ℕ} (I : Instance M N)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {sys : PricingSystem I.T N mΩ} (hadm : IsAdmissible I P sys) :
    StronglyMeasurable (fun p : ℝ × Ω => if p.1 ∈ Icc 0 I.T then sys.lam p.1 p.2 else 0) := by
  let tT : Icc (0 : ℝ) I.T := ⟨I.T, I.T_pos.le, le_rfl⟩
  have hprog := hadm.lam_prog tT
  have hmono : @Prod.instMeasurableSpace (Iic tT) Ω inferInstance (sys.𝓕 tT) ≤
      @Prod.instMeasurableSpace (Iic tT) Ω inferInstance mΩ :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono (sys.𝓕.le tT))
  have hsm_sub : StronglyMeasurable
      (fun p : (Iic tT) × Ω => sys.lam p.1.1.1 p.2) :=
    hprog.mono hmono
  -- Map ℝ × Ω → Iic tT × Ω by clamping to [0, T]
  let clamp : ℝ → Iic tT := fun t =>
    ⟨⟨max 0 (min t I.T), ⟨le_max_left _ _, max_le I.T_pos.le (min_le_right _ _)⟩⟩,
      max_le I.T_pos.le (min_le_right _ _)⟩
  have hclamp_meas : Measurable clamp :=
    ((measurable_const.max (measurable_id.min measurable_const)).subtype_mk).subtype_mk
  have hcomp : StronglyMeasurable (fun p : ℝ × Ω => sys.lam (clamp p.1).1.1 p.2) :=
    hsm_sub.comp_measurable (hclamp_meas.prodMap measurable_id)
  have heq : (fun p : ℝ × Ω => if p.1 ∈ Icc 0 I.T then sys.lam p.1 p.2 else 0) =
      fun p : ℝ × Ω => if p.1 ∈ Icc 0 I.T then sys.lam (clamp p.1).1.1 p.2 else 0 := by
    ext ⟨t, ω⟩ n
    by_cases ht : t ∈ Icc 0 I.T
    · have hcl : (clamp t).1.1 = t := by
        change max 0 (min t I.T) = t
        rw [min_eq_left ht.2, max_eq_right ht.1]
      simp [ht, hcl]
    · simp [ht]
  rw [heq]
  exact StronglyMeasurable.ite (measurableSet_Icc.preimage measurable_fst) hcomp
    stronglyMeasurable_const

private lemma admissible_lam_nonneg {M N : ℕ} (I : Instance M N)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {sys : PricingSystem I.T N mΩ} (hadm : IsAdmissible I P sys)
    {t : ℝ} (ht : t ∈ Icc 0 I.T) (ω : Ω) (n : Fin N) :
    0 ≤ sys.lam t ω n := by
  rcases hadm.lam_mem t ht ω with ⟨j, _, hmem⟩
  exact I.Λ_nonneg j _ hmem n

private lemma admissible_X_integrable_and_lam_eq {M N : ℕ} (I : Instance M N)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {sys : PricingSystem I.T N mΩ} (hadm : IsAdmissible I P sys) (n : Fin N) :
    Integrable (fun ω => (sys.X n I.T ω : ℝ)) P ∧
    Integrable (fun p : ℝ × Ω => sys.lam p.1 p.2 n) ((volume.restrict (Ioc 0 I.T)).prod P) ∧
    ∫ ω, (∫ t in (0 : ℝ)..I.T, sys.lam t ω n) ∂P = ∫ ω, (sys.X n I.T ω : ℝ) ∂P := by
  let t0 : Icc (0 : ℝ) I.T := ⟨0, le_rfl, I.T_pos.le⟩
  let tT : Icc (0 : ℝ) I.T := ⟨I.T, I.T_pos.le, le_rfl⟩
  -- 1. Integrability of X n I.T
  obtain ⟨m₀, hm₀⟩ := I.col_pos n
  have hX_meas : StronglyMeasurable (fun ω => (sys.X n I.T ω : ℝ)) := by
    have h1 := (hadm.X_adapted n tT).mono (sys.𝓕.le tT)
    exact continuous_of_discreteTopology.comp_stronglyMeasurable h1
  have hX_bdd : ∀ᵐ ω ∂P, ‖(sys.X n I.T ω : ℝ)‖ ≤ (I.b m₀ : ℝ) / I.a m₀ n := by
    filter_upwards [hadm.capacity] with ω hcap
    have hnonneg : (0 : ℝ) ≤ sys.X n I.T ω := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnonneg, le_div_iff₀ hm₀]
    have hsingle : I.a m₀ n * (sys.X n I.T ω : ℝ) ≤ ∑ k, I.a m₀ k * (sys.X k I.T ω : ℝ) :=
      Finset.single_le_sum (f := fun k => I.a m₀ k * (sys.X k I.T ω : ℝ))
        (fun k _ => mul_nonneg (I.a_nonneg m₀ k) (Nat.cast_nonneg _)) (Finset.mem_univ n)
    linarith [hcap m₀]
  have hX_int : Integrable (fun ω => (sys.X n I.T ω : ℝ)) P :=
    Integrable.of_bound hX_meas.aestronglyMeasurable ((I.b m₀ : ℝ) / I.a m₀ n) hX_bdd
  -- 2. Martingale expectation at t0 and tT
  have hmart := hadm.compensator n
  have hM_int : Integrable (fun ω => (sys.X n I.T ω : ℝ) - ∫ s in (0 : ℝ)..I.T, sys.lam s ω n) P :=
    hmart.integrable tT
  have hM_eq : ∫ ω, ((sys.X n I.T ω : ℝ) - ∫ s in (0 : ℝ)..I.T, sys.lam s ω n) ∂P =
      ∫ ω, ((sys.X n 0 ω : ℝ) - ∫ s in (0 : ℝ)..0, sys.lam s ω n) ∂P := by
    have hle : t0 ≤ tT := I.T_pos.le
    have hset := (hmart.setIntegral_eq hle MeasurableSet.univ).symm
    simpa [setIntegral_univ, t0, tT] using hset
  have hM0_zero : ∫ ω, ((sys.X n 0 ω : ℝ) - ∫ s in (0 : ℝ)..0, sys.lam s ω n) ∂P = 0 := by
    have hae : (fun ω => (sys.X n 0 ω : ℝ) - ∫ s in (0 : ℝ)..0, sys.lam s ω n) =ᵐ[P]
        fun _ => (0 : ℝ) := by
      filter_upwards [hadm.X_path n] with ω hpath
      simp [hpath.zero]
    rw [integral_congr_ae hae, integral_zero]
  have hlam_int_ω : Integrable (fun ω => ∫ s in (0 : ℝ)..I.T, sys.lam s ω n) P := by
    exact (hX_int.sub hM_int).congr (Filter.Eventually.of_forall fun ω => by dsimp; ring)
  have hexp_eq : ∫ ω, (∫ s in (0 : ℝ)..I.T, sys.lam s ω n) ∂P = ∫ ω, (sys.X n I.T ω : ℝ) ∂P := by
    have := integral_sub hX_int hlam_int_ω
    linarith
  -- 3. Joint integrability on (Ioc 0 I.T) × Ω via Tonelli
  have hsm_all := admissible_lam_stronglyMeasurable I hadm
  have hsm_n : StronglyMeasurable (fun p : ℝ × Ω => (if p.1 ∈ Icc 0 I.T then sys.lam p.1 p.2 else 0) n) :=
    (continuous_apply n).comp_stronglyMeasurable hsm_all
  have hae_eq : (fun p : ℝ × Ω => sys.lam p.1 p.2 n) =ᵐ[(volume.restrict (Ioc 0 I.T)).prod P]
      fun p : ℝ × Ω => (if p.1 ∈ Icc 0 I.T then sys.lam p.1 p.2 else 0) n := by
    have hmem : ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Ioc 0 I.T)).prod P), p.1 ∈ Ioc 0 I.T := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Filter.Eventually.of_forall fun _ => ht
    filter_upwards [hmem] with p hp
    simp [Ioc_subset_Icc_self hp]
  have haesm : AEStronglyMeasurable (fun p : ℝ × Ω => sys.lam p.1 p.2 n)
      ((volume.restrict (Ioc 0 I.T)).prod P) :=
    hsm_n.aestronglyMeasurable.congr hae_eq.symm
  have hlam_prod_int : Integrable (fun p : ℝ × Ω => sys.lam p.1 p.2 n)
      ((volume.restrict (Ioc 0 I.T)).prod P) := by
    rw [integrable_prod_iff' haesm]
    refine ⟨?_, ?_⟩
    · filter_upwards [hadm.lam_pathInt n] with ω hω
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le I.T_pos.le).mp hω
    · have hae_norm : (fun ω => ∫ t in Ioc 0 I.T, ‖sys.lam t ω n‖) =ᵐ[P]
          fun ω => ∫ t in (0 : ℝ)..I.T, sys.lam t ω n := by
        filter_upwards [hadm.lam_pathInt n] with ω _
        rw [intervalIntegral.integral_of_le I.T_pos.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        exact Real.norm_of_nonneg (admissible_lam_nonneg I hadm (Ioc_subset_Icc_self ht) ω n)
      exact hlam_int_ω.congr hae_norm.symm
  exact ⟨hX_int, hlam_prod_int, hexp_eq⟩

private lemma revenue_le_detValue {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ)
    (hl : IsDetOptimal I l) {Ω : Type} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : PricingSystem I.T N mΩ) (hadm : IsAdmissible I P sys) :
    revenue I P sys ≤ detValue I l := by
  -- Joint integrability of sys.lam (as vector in Fin N → ℝ) on (Ioc 0 T) × Ω
  have hcoord := fun n => admissible_X_integrable_and_lam_eq I hadm n
  have hlam_prod_int : Integrable (fun p : ℝ × Ω => sys.lam p.1 p.2)
      ((volume.restrict (Ioc 0 I.T)).prod P) :=
    integrable_pi_iff.mpr fun n => (hcoord n).2.1
  -- For each piece j, form the normalized product probability measure μ j
  let Δs : Fin I.J → ℝ := fun j => I.s j.succ - I.s j.castSucc
  have hΔs_pos : ∀ j, 0 < Δs j := fun j =>
    sub_pos.mpr (I.s_strictMono (by change j.1 < j.1 + 1; omega))
  let ν : Fin I.J → Measure ℝ := fun j =>
    (ENNReal.ofReal (Δs j))⁻¹ • volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    constructor
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hΔs_pos j)).ne' ENNReal.ofReal_ne_top
  let μ : Fin I.J → Measure (ℝ × Ω) := fun j => (ν j).prod P
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) := fun j => by
    have := hν_prob j
    infer_instance
  let xbar : Fin I.J → Fin N → ℝ := fun j => ∫ p, sys.lam p.1 p.2 ∂(μ j)
  -- Check that on each piece j, xbar j ∈ I.Λ j and avg rev ≤ I.R j (xbar j)
  have hpiece : ∀ j : Fin I.J,
      xbar j ∈ I.Λ j ∧
      ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω),
          I.revRate p.1 (sys.lam p.1 p.2) ∂(volume.prod P) ≤ Δs j * I.R j (xbar j) ∧
      ∀ n, Δs j * xbar j n =
        ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω),
          sys.lam p.1 p.2 n ∂(volume.prod P) := by
    intro j
    have := hν_prob j
    have := hμ_prob j
    have hle_j : I.s j.castSucc ≤ I.s j.succ := sub_nonneg.mp (hΔs_pos j).le
    have hsub_meas : (volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P ≤
        (volume.restrict (Ioc 0 I.T)).prod P :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_T I j) le_rfl) le_rfl
    have hμ_eq : μ j = (ENNReal.ofReal (Δs j))⁻¹ •
        ((volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P) := by
      refine Measure.prod_eq fun s t hs ht => ?_
      simp [ν, Measure.prod_prod, mul_assoc]
    have hlam_j_int_unnorm : Integrable (fun p : ℝ × Ω => sys.lam p.1 p.2)
        ((volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P) :=
      hlam_prod_int.mono_measure hsub_meas
    have hlam_j_int : Integrable (fun p : ℝ × Ω => sys.lam p.1 p.2) (μ j) := by
      rw [hμ_eq]
      exact hlam_j_int_unnorm.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hΔs_pos j)).ne')
    have hrev_j_int_unnorm : Integrable (fun p : ℝ × Ω => I.revRate p.1 (sys.lam p.1 p.2))
        ((volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P) :=
      hadm.revenue_integrable.mono_measure hsub_meas
    have hrev_j_int : Integrable (fun p : ℝ × Ω => I.revRate p.1 (sys.lam p.1 p.2)) (μ j) := by
      rw [hμ_eq]
      exact hrev_j_int_unnorm.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hΔs_pos j)).ne')
    -- On μ j, a.e. p has p.1 ∈ Ioo (I.s j.castSucc) (I.s j.succ), hence I.inPiece j p.1
    have hae_Ioo : ∀ᵐ p : ℝ × Ω ∂(μ j), p.1 ∈ Ioo (I.s j.castSucc) (I.s j.succ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)]
      have h1 : ∀ᵐ t ∂(ν j), t ∈ Ioo (I.s j.castSucc) (I.s j.succ) := by
        rw [ae_iff]
        simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioc]
        have hsub : {t | t ∉ Ioo (I.s j.castSucc) (I.s j.succ)} ∩
            Ioc (I.s j.castSucc) (I.s j.succ) ⊆ {I.s j.succ} := by
          rintro t ⟨hno, ht⟩
          have hge : I.s j.succ ≤ t := by
            by_contra hlt; push Not at hlt; exact hno ⟨ht.1, hlt⟩
          exact le_antisymm ht.2 hge
        have hzero : volume ({t | t ∉ Ioo (I.s j.castSucc) (I.s j.succ)} ∩
            Ioc (I.s j.castSucc) (I.s j.succ)) = 0 :=
          measure_mono_null hsub (measure_singleton _)
        rw [hzero, mul_zero]
      filter_upwards [h1] with t ht
      exact Filter.Eventually.of_forall fun _ => ht
    have hae_inPiece : ∀ᵐ p : ℝ × Ω ∂(μ j), I.inPiece j p.1 :=
      hae_Ioo.mono fun p hp => inPiece_of_mem_Ico I j ⟨hp.1.le, hp.2⟩
    have hae_mem : ∀ᵐ p : ℝ × Ω ∂(μ j), sys.lam p.1 p.2 ∈ I.Λ j :=
      hae_Ioo.and hae_inPiece |>.mono fun p ⟨hp_oo, hp_in⟩ =>
        mem_Λ_of_mem_rateSet I hp_in (hadm.lam_mem p.1
          ⟨le_trans (s_mem_Icc I j.castSucc).1 hp_oo.1.le,
           le_trans hp_oo.2.le (s_mem_Icc I j.succ).2⟩ p.2)
    have hae_rev : (fun p : ℝ × Ω => I.R j (sys.lam p.1 p.2)) =ᵐ[μ j]
        fun p : ℝ × Ω => I.revRate p.1 (sys.lam p.1 p.2) :=
      hae_inPiece.mono fun p hp => (revRate_eq_of_inPiece I hp _).symm
    have hR_int : Integrable (fun p : ℝ × Ω => I.R j (sys.lam p.1 p.2)) (μ j) :=
      hrev_j_int.congr hae_rev.symm
    have hjensen := concaveOn_integral_le_of_finiteDimensional (I.R_concave j) hlam_j_int hR_int hae_mem
    have hrev_le : ∫ p, I.revRate p.1 (sys.lam p.1 p.2) ∂(μ j) ≤ I.R j (xbar j) := by
      rw [← integral_congr_ae hae_rev]
      exact hjensen.2
    have hscale_rev : ∫ p, I.revRate p.1 (sys.lam p.1 p.2) ∂(μ j) =
        (Δs j)⁻¹ * ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω),
          I.revRate p.1 (sys.lam p.1 p.2) ∂(volume.prod P) := by
      rw [hμ_eq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hΔs_pos j).le,
        smul_eq_mul, Measure.restrict_prod_eq_prod_univ]
    have hbound : ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω),
        I.revRate p.1 (sys.lam p.1 p.2) ∂(volume.prod P) ≤ Δs j * I.R j (xbar j) := by
      rw [hscale_rev] at hrev_le
      have hmul := mul_le_mul_of_nonneg_left hrev_le (hΔs_pos j).le
      rwa [mul_inv_cancel_left₀ (hΔs_pos j).ne'] at hmul
    have hxbar_coord : ∀ n, Δs j * xbar j n =
        ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω),
          sys.lam p.1 p.2 n ∂(volume.prod P) := by
      intro n
      have heval : xbar j n = ∫ p, sys.lam p.1 p.2 n ∂(μ j) := by
        simpa [xbar] using (eval_integral (f := fun p : ℝ × Ω => sys.lam p.1 p.2)
          (integrable_pi_iff.mp hlam_j_int) n)
      rw [heval, hμ_eq, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (hΔs_pos j).le, smul_eq_mul,
        Measure.restrict_prod_eq_prod_univ, mul_inv_cancel_left₀ (hΔs_pos j).ne']
    exact ⟨hjensen.1, hbound, hxbar_coord⟩
  -- Define piecewise-constant fluid rate l_const
  let l_const : ℝ → Fin N → ℝ := fun t => ∑ j : Fin I.J, if I.inPiece j t then xbar j else 0
  have hl_const_eq : ∀ {j : Fin I.J} {t : ℝ}, I.inPiece j t → l_const t = xbar j := by
    intro j t hj
    change ∑ b : Fin I.J, (if I.inPiece b t then xbar b else 0) = xbar j
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj
      have hnb : ¬ I.inPiece b t := fun hb => hbj (inPiece_unique I hb hj)
      simp [hnb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hl_const_rev : ∀ t, I.revRate t (l_const t) =
      ∑ j : Fin I.J, if I.inPiece j t then I.R j (xbar j) else 0 := by
    intro t
    unfold Instance.revRate
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : I.inPiece j t
    · simp [hj, hl_const_eq hj]
    · simp [hj]
  -- Helper: sum of integrals over the pieces equals integral over (Ioc 0 T) × Ω
  have hsum_prod : ∀ {f : ℝ × Ω → ℝ}, Integrable f ((volume.restrict (Ioc 0 I.T)).prod P) →
      ∑ j : Fin I.J, ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω), f p ∂(volume.prod P) =
        ∫ ω, (∫ t in (0 : ℝ)..I.T, f (t, ω)) ∂P := by
    intro f hf
    have hprod_each : ∀ j : Fin I.J,
        ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω), f p ∂(volume.prod P) =
          ∫ ω, (∫ t in I.s j.castSucc..I.s j.succ, f (t, ω)) ∂P := by
      intro j
      have hsub : (volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P ≤
          (volume.restrict (Ioc 0 I.T)).prod P :=
        Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_T I j) le_rfl) le_rfl
      have hfj : Integrable f ((volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P) :=
        hf.mono_measure hsub
      rw [← Measure.restrict_prod_eq_prod_univ, integral_prod_symm _ hfj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      exact (intervalIntegral.integral_of_le (sub_nonneg.mp (hΔs_pos j).le)).symm
    simp_rw [hprod_each]
    have hint_each : ∀ j : Fin I.J,
        Integrable (fun ω => ∫ t in I.s j.castSucc..I.s j.succ, f (t, ω)) P := by
      intro j
      have hsub : (volume.restrict (Ioc (I.s j.castSucc) (I.s j.succ))).prod P ≤
          (volume.restrict (Ioc 0 I.T)).prod P :=
        Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_T I j) le_rfl) le_rfl
      have hfj := (hf.mono_measure hsub).integral_prod_right
      refine hfj.congr (Filter.Eventually.of_forall fun ω => ?_)
      exact (intervalIntegral.integral_of_le (sub_nonneg.mp (hΔs_pos j).le)).symm
    rw [← integral_finsetSum _ fun j _ => hint_each j]
    have hae_int : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => f (t, ω)) volume 0 I.T := by
      filter_upwards [(integrable_prod_iff' hf.aestronglyMeasurable).mp hf |>.1] with ω hω
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le I.T_pos.le).mpr hω
    refine integral_congr_ae ?_
    filter_upwards [hae_int] with ω hω
    exact (intervalIntegral_sum_pieces I hω).symm
  -- Verify IsDetFeasible I l_const
  have hl_const_feas : IsDetFeasible I l_const := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.measurable_sum _ fun j _ => ?_
      exact Measurable.ite (measurableSet_inPiece I j) measurable_const measurable_const
    · intro t ht
      obtain ⟨j, hj⟩ := exists_inPiece I ht
      exact ⟨j, hj, hl_const_eq hj ▸ (hpiece j).1⟩
    · intro n
      have hfn : (fun t => l_const t n) =
          fun t => ∑ j : Fin I.J, if I.inPiece j t then xbar j n else 0 := by
        ext t
        simp only [l_const, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      rw [hfn]
      have heq_sum : (fun t => ∑ j : Fin I.J, if I.inPiece j t then xbar j n else 0) =
          ∑ j : Fin I.J, fun t => if I.inPiece j t then xbar j n else 0 := by
        ext t; simp [Finset.sum_apply]
      rw [heq_sum]
      exact IntervalIntegrable.sum Finset.univ fun j _ => piece_indicator_intervalIntegrable I j (xbar j n)
    · rw [show (fun t => I.revRate t (l_const t)) =
          fun t => ∑ j : Fin I.J, if I.inPiece j t then I.R j (xbar j) else 0 from
          funext hl_const_rev]
      have heq_sum : (fun t => ∑ j : Fin I.J, if I.inPiece j t then I.R j (xbar j) else 0) =
          ∑ j : Fin I.J, fun t => if I.inPiece j t then I.R j (xbar j) else 0 := by
        ext t; simp [Finset.sum_apply]
      rw [heq_sum]
      exact IntervalIntegrable.sum Finset.univ fun j _ => piece_indicator_intervalIntegrable I j (I.R j (xbar j))
    · intro m
      have hint_coord : ∀ n, ∫ t in (0 : ℝ)..I.T, l_const t n = ∫ ω, (sys.X n I.T ω : ℝ) ∂P := by
        intro n
        have hfn : (fun t => l_const t n) =
            fun t => ∑ j : Fin I.J, if I.inPiece j t then xbar j n else 0 := by
          ext t
          simp only [l_const, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> rfl
        rw [hfn, intervalIntegral.integral_finsetSum fun j _ =>
          piece_indicator_intervalIntegrable I j (xbar j n)]
        simp_rw [piece_indicator_integral I]
        rw [Finset.sum_congr rfl fun j _ => (hpiece j).2.2 n]
        rw [hsum_prod (hcoord n).2.1, (hcoord n).2.2]
      simp_rw [hint_coord, ← integral_const_mul]
      rw [← integral_finsetSum _ fun n _ => ((hcoord n).1).const_mul (I.a m n)]
      calc ∫ ω, (∑ n, I.a m n * (sys.X n I.T ω : ℝ)) ∂P
          ≤ ∫ _ω, (I.b m : ℝ) ∂P := by
            refine integral_mono_ae
              (integrable_finsetSum _ fun n _ => ((hcoord n).1).const_mul (I.a m n))
              (integrable_const _) ?_
            filter_upwards [hadm.capacity] with ω hcap
            exact hcap m
        _ = I.b m := by rw [integral_const, measureReal_def, measure_univ]; simp
  -- Compare revenue I P sys ≤ detValue I l_const ≤ detValue I l
  have hdet_const : detValue I l_const = ∑ j : Fin I.J, Δs j * I.R j (xbar j) := by
    unfold detValue
    rw [show (fun t => I.revRate t (l_const t)) =
        fun t => ∑ j : Fin I.J, if I.inPiece j t then I.R j (xbar j) else 0 from
        funext hl_const_rev]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      piece_indicator_intervalIntegrable I j (I.R j (xbar j))]
    simp_rw [piece_indicator_integral I]
    rfl
  calc revenue I P sys
      = ∫ ω, (∫ t in (0 : ℝ)..I.T, I.revRate t (sys.lam t ω)) ∂P := rfl
    _ = ∑ j : Fin I.J, ∫ p in Ioc (I.s j.castSucc) (I.s j.succ) ×ˢ (univ : Set Ω),
          I.revRate p.1 (sys.lam p.1 p.2) ∂(volume.prod P) :=
        (hsum_prod hadm.revenue_integrable).symm
    _ ≤ ∑ j : Fin I.J, Δs j * I.R j (xbar j) :=
        Finset.sum_le_sum fun j _ => (hpiece j).2.1
    _ = detValue I l_const := hdet_const.symm
    _ ≤ detValue I l := hl.optimal l_const hl_const_feas

end Helpers

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l) :
    (∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (sys : PricingSystem I.T N mΩ), IsAdmissible I P sys → revenue I P sys ≤ detValue I l) ∧
    BddAbove (valueSet I) ∧ optimalRevenue I ≤ detValue I l := by
  have h1 : ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (sys : PricingSystem I.T N mΩ), IsAdmissible I P sys → revenue I P sys ≤ detValue I l :=
    fun P _ sys hadm => revenue_le_detValue I l hl P sys hadm
  have hbdd : BddAbove (valueSet I) := by
    refine ⟨detValue I l, ?_⟩
    rintro v ⟨Ω, mΩ, P, hP, sys, hadm, rfl⟩
    exact h1 P sys hadm
  have h0_le : 0 ≤ detValue I l := by
    have h0 : detValue I (fun _ => 0) = 0 := by
      unfold detValue
      simp [revRate_zero]
    linarith [hl.optimal (fun _ => 0) (detValue_zero_feasible I)]
  have hsup : optimalRevenue I ≤ detValue I l := by
    refine Real.sSup_le ?_ h0_le
    rintro v ⟨Ω, mΩ, P, hP, sys, hadm, rfl⟩
    exact h1 P sys hadm
  exact ⟨h1, hbdd, hsup⟩
