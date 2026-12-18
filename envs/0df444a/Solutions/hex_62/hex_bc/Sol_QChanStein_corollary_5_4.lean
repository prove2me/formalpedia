-- Prove2me | solution 1 for QChanStein.corollary_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:09:49.476631+00:00
-- url     : https://prove2.me/submissions/7ececfa5-9166-4f27-8b8a-3a7967df459b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing
import Theorems.hex_23.hex_ef.Thm_QChanStein_tester_inclusions
import Theorems.hex_13.hex_66.Thm_QChanStein_iid_domination
import Theorems.hex_27.hex_eb.Thm_QChanStein_theorem_2_4
import Theorems.hex_37.hex_5b.Thm_QChanStein_theorem_3_1
import Theorems.hex_36.hex_85.Thm_QChanStein_parallel_achievability

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein RegChannelRenyi


private lemma psd_trace_mul_re_nonneg {d : Type} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  HermitianMat.inner_ge_zero (A := ⟨A, hA.1⟩) (B := ⟨B, hB.1⟩)
    (HermitianMat.zero_le_iff.mpr hA) (HermitianMat.zero_le_iff.mpr hB)

private lemma choiAB_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : MatrixMap a b ℂ} (hC : IsCPTP C) : (choiAB C).PosSemidef :=
  ((MatrixMap.choi_PSD_iff_CP_map C).mp hC.1).submatrix Prod.swap

private lemma prodChoi_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} {C : Fin n → MatrixMap a b ℂ} (hC : ∀ i, IsCPTP (C i)) :
    (prodChoi C).PosSemidef :=
  (Matrix.PosSemidef.piProd fun i => choiAB_posSemidef (hC i)).submatrix
    (fun p : Idx a b n => fun i => (p.1 i, p.2 i))

private lemma ptraceB_choiAB {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : MatrixMap a b ℂ} (hC : IsCPTP C) : ptraceB (choiAB C) = 1 := by
  have htp : (choi C).traceLeft = 1 := (MatrixMap.IsTracePreserving_iff_trace_choi C).mp hC.2
  ext i j
  simpa [ptraceB, choiAB, Matrix.traceLeft] using congrFun₂ htp i j

private lemma ptraceB_prodChoi {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} {C : Fin n → MatrixMap a b ℂ} (hC : ∀ i, IsCPTP (C i)) :
    ptraceB (prodChoi C) = 1 := by
  ext p q
  simp only [ptraceB, prodChoi, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i k => choiAB (C i) (p i, k) (q i, k))]
  have h1 : ∀ i, ∑ k : b, choiAB (C i) (p i, k) (q i, k) = (1 : Matrix a a ℂ) (p i) (q i) := by
    intro i
    simpa [ptraceB] using congrFun₂ (ptraceB_choiAB (hC i)) (p i) (q i)
  simp_rw [h1, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have : ∃ i, p i ≠ q i := by
      by_contra h
      push Not at h
      exact hpq (funext h)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), if_neg hpq]

private lemma ptraceB_choiPow {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : MatrixMap a b ℂ} (hC : IsCPTP C) (n : ℕ) : ptraceB (choiPow C n) = 1 :=
  ptraceB_prodChoi (fun _ => hC)

private lemma trace_kron_one_mul {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    ((σ ⊗ₖ (1 : Matrix β β ℂ)) * X).trace = (σ * ptraceB X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ptraceB, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

private lemma kiid_subset_kprod {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) : Kiid a b n ⊆ Kprod a b n := by
  apply convexHull_mono
  rintro X ⟨C, hC, rfl⟩
  exact ⟨fun _ => C, fun _ => hC, rfl⟩

private lemma kprod_subset_kaff {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) : Kprod a b n ⊆ Kaff a b n := by
  intro Q hQ
  refine ⟨convexHull_subset_affineSpan (prodChoiSet a b n) hQ, ?_⟩
  have hsub : Kprod a b n ⊆ {X | X.PosSemidef} := by
    apply convexHull_min
    · rintro X ⟨C, hC, rfl⟩
      exact prodChoi_posSemidef hC
    · intro X hX Y hY c d hc hd _
      exact (hX.smul hc).add (hY.smul hd)
  exact hsub hQ

private lemma kaff_subset_kall {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) : Kaff a b n ⊆ Kall a b n := by
  intro Q ⟨hQaff, hQpsd⟩
  refine ⟨hQpsd, ?_⟩
  let L : Matrix (Idx a b n) (Idx a b n) ℂ →ₗ[ℝ] Matrix (Fin n → a) (Fin n → a) ℂ :=
    { toFun := ptraceB
      map_add' := fun X Y => by ext i j; simp [ptraceB, Finset.sum_add_distrib]
      map_smul' := fun r X => by ext i j; simp [ptraceB, Finset.mul_sum] }
  let S : AffineSubspace ℝ (Matrix (Idx a b n) (Idx a b n) ℂ) :=
    { carrier := {X | L X = 1}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add] }
  have hsub : affineSpan ℝ (prodChoiSet a b n) ≤ S := by
    rw [affineSpan_le]
    rintro X ⟨C, hC, rfl⟩
    exact ptraceB_prodChoi hC
  exact hsub hQaff

private lemma kset_mono_all {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s : SmoothSet) (n : ℕ) : Kset a b s n ⊆ Kall a b n := by
  cases s with
  | all => exact Set.Subset.rfl
  | aff => exact kaff_subset_kall n
  | prod => exact (kprod_subset_kaff n).trans (kaff_subset_kall n)
  | iid => exact ((kiid_subset_kprod n).trans (kprod_subset_kaff n)).trans (kaff_subset_kall n)

private lemma kiid_subset_kset {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s : SmoothSet) (n : ℕ) : Kiid a b n ⊆ Kset a b s n := by
  cases s with
  | all => exact ((kiid_subset_kprod n).trans (kprod_subset_kaff n)).trans (kaff_subset_kall n)
  | aff => exact (kiid_subset_kprod n).trans (kprod_subset_kaff n)
  | prod => exact kiid_subset_kprod n
  | iid => exact Set.Subset.rfl

private lemma modSmoothDmax_le_of_subset {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {s₁ s₂ : SmoothSet} (δ : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ)
    (hsub : ∀ Q, Q ∈ Kset a b s₁ n → Q ∈ Kset a b s₂ n) :
    modSmoothDmax s₂ δ n N M ≤ modSmoothDmax s₁ δ n N M := by
  unfold modSmoothDmax
  apply ENNReal.log_le_log
  refine le_iInf₂ fun l ⟨hl, Q, hQ, hpos⟩ => ?_
  exact iInf₂_le l ⟨hl, Q, hsub Q hQ, hpos⟩

private lemma nonempty_output_of_cptp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] {M : MatrixMap a b ℂ} (hM : IsCPTP M) : Nonempty b := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hM.2 (1 : Matrix a a ℂ)
  have h0 : (M (1 : Matrix a a ℂ)).trace = 0 := by simp [Matrix.trace]
  rw [h0, Matrix.trace_one] at h1
  have hpos : (0 : ℕ) < Fintype.card a := Fintype.card_pos
  have : ((Fintype.card a : ℂ) = 0) := h1.symm
  exact absurd (Nat.cast_eq_zero.mp this) hpos.ne'

private lemma gFactor_le_pow {a b : Type} [Fintype a] [Fintype b] (n : ℕ) :
    (gFactor a b n : ℝ) ≤ ((n + (Fintype.card a ^ 2 * Fintype.card b ^ 2) : ℕ) : ℝ) ^
      (Fintype.card a ^ 2 * Fintype.card b ^ 2) := by
  unfold gFactor
  set d := Fintype.card a ^ 2 * Fintype.card b ^ 2
  have hle : n + d - 1 ≤ n + d := Nat.sub_le _ _
  have hc : Nat.choose (n + d - 1) n ≤ Nat.choose (n + d) d := by
    calc Nat.choose (n + d - 1) n
      _ ≤ Nat.choose (n + d) n := Nat.choose_le_choose n hle
      _ = Nat.choose (n + d) d := Nat.choose_symm_add
  have hpow : (Nat.choose (n + d) d : ℝ) ≤ ((n + d : ℕ) : ℝ) ^ d := by
    have := Nat.choose_le_pow (n + d) d
    exact_mod_cast this
  exact le_trans (by exact_mod_cast hc) hpow

private lemma tendsto_gFactor_mul_exp_neg {a b : Type} [Fintype a] [Fintype b]
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (gFactor a b n : ℝ) * Real.exp (-(c * n))) atTop (𝓝 0) := by
  set d := Fintype.card a ^ 2 * Fintype.card b ^ 2
  have h0 : Tendsto (fun n : ℕ => ((n + d : ℕ) : ℝ) ^ d * Real.exp (-(c * n))) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ => ((n + d : ℝ) ^ d) * Real.exp (-c * n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (x + d) ^ d * Real.exp (-c * x)) atTop (𝓝 0) := by
        have hsum : (fun x : ℝ => (x + d) ^ d * Real.exp (-c * x)) =
            fun x => ∑ k ∈ Finset.range (d + 1),
              ((Nat.choose d k : ℝ) * (d : ℝ) ^ (d - k)) * (x ^ k * Real.exp (-c * x)) := by
          ext x
          rw [add_pow]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hsum]
        have hzero : (0 : ℝ) = ∑ k ∈ Finset.range (d + 1), 0 := by simp
        rw [hzero]
        refine tendsto_finsetSum _ fun k _ => ?_
        have hk := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have hsc : Tendsto (fun x : ℝ => (c * x) ^ k * Real.exp (-(c * x))) atTop (𝓝 0) :=
          hk.comp (tendsto_id.const_mul_atTop hc)
        have heq : (fun x : ℝ => ((Nat.choose d k : ℝ) * (d : ℝ) ^ (d - k)) * (x ^ k * Real.exp (-c * x))) =
            fun x => (((Nat.choose d k : ℝ) * (d : ℝ) ^ (d - k)) / c ^ k) *
              ((c * x) ^ k * Real.exp (-(c * x))) := by
          ext x
          have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
          field_simp [hck]
          ring_nf
        rw [heq]
        simpa using hsc.const_mul _
      exact h1.comp tendsto_natCast_atTop_atTop
    simpa [Nat.cast_add, neg_mul] using hpoly
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
  · intro n; positivity
  · intro n
    exact mul_le_mul_of_nonneg_right (gFactor_le_pow n) (Real.exp_pos _).le

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s : SmoothSet) :
    Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * modSmoothDmax s δ n N M) atTop
      (𝓝 (regRelEnt N M)) := by
  have hEadd : ∀ (x y : EReal) (c : ℝ), x ≤ y - (c : EReal) → x + (c : EReal) ≤ y := by
    intro x y c hxy
    cases x with
    | bot => simp
    | top =>
      cases y with
      | bot => simp at hxy
      | coe b =>
        exfalso
        have : ((b - c : ℝ) : EReal) = ⊤ := eq_top_iff.mpr (by rw [← EReal.coe_sub] at hxy; exact hxy)
        exact EReal.coe_ne_top _ this
      | top => simp
    | coe a =>
      cases y with
      | bot =>
        exfalso
        exact not_le_of_gt (EReal.bot_lt_coe a) hxy
      | coe b =>
        norm_cast at hxy ⊢; linarith
      | top => simp
  by_cases hsupp : SuppLE (choi N) (choi M)
  · let q := (δ + 1) / 2
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hlow : Tendsto (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * DH .par (1 - q) n N M +
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log (q - δ) : ℝ) : EReal)) atTop (𝓝 (regRelEnt N M)) := by
      have h24 := (theorem_2_4 N M hN hM (1 - q) (by linarith) (by linarith)).1 .par
      have hlog : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log (q - δ) : ℝ) : EReal))
          atTop (𝓝 0) := by
        have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (q - δ)) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log (q - δ))
        have hr' := continuous_coe_real_ereal.continuousAt.tendsto.comp hr
        simpa [Function.comp_def, EReal.coe_mul] using hr'
      have hadd := (EReal.continuousAt_add (p := (regRelEnt N M, (0 : EReal)))
        (Or.inr (by simp)) (Or.inr (by simp))).tendsto.comp (h24.prodMk_nhds hlog)
      rw [add_zero] at hadd
      exact hadd
    have hle_low : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ)⁻¹ : ℝ) : EReal) * DH .par (1 - q) n N M +
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log (q - δ) : ℝ) : EReal) ≤
        (((n : ℝ)⁻¹ : ℝ) : EReal) * modSmoothDmax s δ n N M := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have h31 := (theorem_3_1 N M hN hM hsupp n hn q hq0 hq1).1
      have hle1 : DH .par (1 - q) n N M ≤
          modSmoothDmax .all δ n N M - ((Real.log (q - δ) : ℝ) : EReal) := by
        rw [h31]
        exact iInf₂_le δ ⟨hδ0.le, by dsimp [q]; linarith⟩
      have hle2 : DH .par (1 - q) n N M + ((Real.log (q - δ) : ℝ) : EReal) ≤
          modSmoothDmax .all δ n N M :=
        hEadd _ _ _ hle1
      have hle3 : modSmoothDmax .all δ n N M ≤ modSmoothDmax s δ n N M :=
        modSmoothDmax_le_of_subset δ n N M (kset_mono_all s n)
      have hinv : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) := by
        exact_mod_cast (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
      have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        positivity
      have hmul := mul_le_mul_of_nonneg_left (hle2.trans hle3) hinv
      have hdistrib : (((n : ℝ)⁻¹ : ℝ) : EReal) * (DH .par (1 - q) n N M + ((Real.log (q - δ) : ℝ) : EReal)) =
          (((n : ℝ)⁻¹ : ℝ) : EReal) * DH .par (1 - q) n N M +
          (((n : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log (q - δ) : ℝ) : EReal) := by
        cases hdh : DH .par (1 - q) n N M with
        | bot =>
          simp only [EReal.bot_add]
          rw [EReal.mul_bot_of_pos (by exact_mod_cast hinv_pos), EReal.bot_add]
        | top =>
          simp only [EReal.top_add_coe]
          rw [EReal.mul_top_of_pos (by exact_mod_cast hinv_pos), ← EReal.coe_mul, EReal.top_add_coe]
        | coe d =>
          norm_cast
          ring
      rw [← hdistrib]
      exact hmul
    by_cases htop : regRelEnt N M = ⊤
    · rw [htop] at hlow ⊢
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle_low ?_
      filter_upwards with n
      exact le_top
    · have hne_top : regRelEnt N M < ⊤ := lt_top_iff_ne_top.mpr htop
      have hnb : Nonempty b := nonempty_output_of_cptp hM
      have hupp : ∀ r : ℝ, regRelEnt N M < (r : EReal) →
          ∀ᶠ n : ℕ in atTop, (((n : ℝ)⁻¹ : ℝ) : EReal) * modSmoothDmax s δ n N M ≤ (r : EReal) := by
        intro r hr
        obtain ⟨c, hc, n₀, hn₀⟩ := (theorem_2_4 N M hN hM (1 / 2) (by norm_num) (by norm_num)).2
          hne_top r hr
        have hlim := tendsto_gFactor_mul_exp_neg (a := a) (b := b) hc
        have hev_small : ∀ᶠ n in atTop, (gFactor a b n : ℝ) * Real.exp (-(c * n)) ≤ δ :=
          hlim.eventually (Iic_mem_nhds hδ0)
        filter_upwards [eventually_ge_atTop (max n₀ 1), hev_small] with n hn hsmall
        have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
        have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
        set l := Real.exp ((n : ℝ) * r)
        have hl : 0 < l := Real.exp_pos _
        have hDelta : Delta n l N M ≤ Real.exp (-(c * n)) := by
          unfold Delta
          apply csSup_le
          · refine ⟨0, (Fintype.card (Fin n → a) : ℝ)⁻¹ • 1, 0, ?_, ?_, Matrix.PosSemidef.zero, ?_, by simp⟩
            · exact (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin n → a) : ℝ)⁻¹)).1
            · simp [Matrix.trace_smul, Matrix.trace_one]
            · rw [sub_zero]
              exact (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin n → a) : ℝ)⁻¹)).kronecker
                Matrix.PosSemidef.one
          · rintro v ⟨σ, T, hσH, hσtr, hTpsd, hTle, rfl⟩
            have hkron_psd : (σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)).PosSemidef := by
              have := hTpsd.add hTle
              simpa using this
            have hσpsd : σ.PosSemidef := by
              let b0 : Fin n → b := fun _ => Classical.arbitrary b
              have hsub := hkron_psd.submatrix (fun i : Fin n → a => (i, b0))
              convert hsub using 1
              ext i j
              simp [Matrix.kroneckerMap_apply]
            let Tpair : Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ :=
              (T, σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ) - T)
            have hTpar : Tpair ∈ parTesters a b n :=
              ⟨hTpsd, hTle, σ, hσpsd, hσtr, by simp [Tpair]⟩
            have hTgen : Tpair ∈ genTesters a b n :=
              (tester_inclusions n hn1).2 ((tester_inclusions n hn1).1 hTpar)
            have hexp : (T * (choiPow N n - l • choiPow M n)).trace.re =
                accProb N n Tpair.1 - l * accProb M n Tpair.1 := by
              simp [Tpair, accProb, Matrix.mul_sub, Matrix.trace_sub]
            rw [hexp]
            by_cases hb : accProb M n Tpair.1 ≤ Real.exp (-((n : ℝ) * r))
            · have ha : accProb N n Tpair.1 ≤ Real.exp (-(c * n)) := hn₀ n hn0 Tpair hTgen hb
              have hb0 : 0 ≤ accProb M n Tpair.1 :=
                psd_trace_mul_re_nonneg hTpsd (prodChoi_posSemidef (fun _ => hM))
              nlinarith
            · push Not at hb
              have hlb : 1 ≤ l * accProb M n Tpair.1 := by
                have hinv : Real.exp (-((n : ℝ) * r)) = l⁻¹ := by simp [l, Real.exp_neg]
                rw [hinv] at hb
                have := mul_le_mul_of_nonneg_left hb.le hl.le
                rwa [mul_inv_cancel₀ hl.ne'] at this
              have ha1 : accProb N n Tpair.1 ≤ 1 := by
                have htrN : ((Tpair.1 + Tpair.2) * choiPow N n).trace = 1 := by
                  simp [Tpair, trace_kron_one_mul, ptraceB_choiPow hN n, hσtr]
                have hT2N : 0 ≤ (Tpair.2 * choiPow N n).trace.re :=
                  psd_trace_mul_re_nonneg hTle (prodChoi_posSemidef (fun _ => hN))
                have hsum : accProb N n Tpair.1 + (Tpair.2 * choiPow N n).trace.re = 1 := by
                  have := congrArg Complex.re htrN
                  simpa [accProb, Matrix.add_mul, Matrix.trace_add] using this
                linarith
              have hexp_pos : 0 ≤ Real.exp (-(c * n)) := (Real.exp_pos _).le
              linarith
        have hgDelta : (gFactor a b n : ℝ) * Delta n l N M ≤ δ := by
          have := mul_le_mul_of_nonneg_left hDelta (Nat.cast_nonneg (gFactor a b n))
          exact this.trans hsmall
        obtain ⟨Q, hQmem, hQdom⟩ := iid_domination N M hN hM n hn1 l hl
        have hQpsd : Q.PosSemidef := (kset_mono_all .iid n hQmem).1
        have hQdom' : (l • choiPow M n + δ • Q - choiPow N n).PosSemidef := by
          have hdiff : 0 ≤ δ - (gFactor a b n : ℝ) * Delta n l N M := sub_nonneg.mpr hgDelta
          have hadd := hQdom.add (hQpsd.smul hdiff)
          convert hadd using 1
          rw [sub_smul]
          abel
        have hmod_iid : modSmoothDmax .iid δ n N M ≤ ((n * r : ℝ) : EReal) := by
          unfold modSmoothDmax
          have hi : (⨅ (l' : ℝ) (_ : 0 ≤ l' ∧ ∃ Q' ∈ Kset a b .iid n,
              (l' • choiPow M n + δ • Q' - choiPow N n).PosSemidef), ENNReal.ofReal l') ≤
              ENNReal.ofReal l :=
            iInf₂_le l ⟨hl.le, Q, hQmem, hQdom'⟩
          have hlog : ENNReal.log (⨅ (l' : ℝ) (_ : 0 ≤ l' ∧ ∃ Q' ∈ Kset a b .iid n,
              (l' • choiPow M n + δ • Q' - choiPow N n).PosSemidef), ENNReal.ofReal l') ≤
              ENNReal.log (ENNReal.ofReal l) :=
            ENNReal.log_le_log hi
          have hlogl : ENNReal.log (ENNReal.ofReal l) = ((n * r : ℝ) : EReal) := by
            rw [ENNReal.log_ofReal_of_pos hl]
            simp [l, Real.log_exp]
          exact hlog.trans_eq hlogl
        have hmod_s : modSmoothDmax s δ n N M ≤ modSmoothDmax .iid δ n N M :=
          modSmoothDmax_le_of_subset δ n N M (kiid_subset_kset s n)
        have hinv : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) := by
          exact_mod_cast (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
        have hmul := mul_le_mul_of_nonneg_left (hmod_s.trans hmod_iid) hinv
        have hnr : (((n : ℝ)⁻¹ : ℝ) : EReal) * ((n * r : ℝ) : EReal) = (r : EReal) := by
          have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          norm_cast
          field_simp [hn0']
        exact hmul.trans_eq hnr
      refine tendsto_order.mpr ⟨?_, ?_⟩
      · intro b hb
        have h1 := (tendsto_order.mp hlow).1 b hb
        filter_upwards [h1, hle_low] with n hn1 hn2
        exact hn1.trans_le hn2
      · intro b hb
        cases b with
        | bot => exact absurd hb not_lt_bot
        | top =>
          obtain ⟨r, hr⟩ : ∃ r : ℝ, regRelEnt N M < (r : EReal) := by
            cases hval : regRelEnt N M with
            | bot => exact ⟨0, by simp⟩
            | coe a => exact ⟨a + 1, by norm_cast; linarith⟩
            | top => exact absurd hval htop
          filter_upwards [hupp r hr] with n hn
          exact hn.trans_lt (EReal.coe_lt_top r)
        | coe b =>
          obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, regRelEnt N M < (r : EReal) ∧ r < b := by
            cases hval : regRelEnt N M with
            | bot => exact ⟨b - 1, EReal.bot_lt_coe _, by linarith⟩
            | coe a =>
              have hab : a < b := by exact_mod_cast (hval ▸ hb)
              exact ⟨(a + b) / 2, by norm_cast; linarith, by linarith⟩
            | top => exact absurd hval htop
          filter_upwards [hupp r hr1] with n hn
          exact hn.trans_lt (by exact_mod_cast hr2)
  · have hpa := (parallel_achievability N M hN hM (1 / 2) (by norm_num) (by norm_num)).2 hsupp
    obtain ⟨hq0pos, hTseq, _, _, hregTop⟩ := hpa
    set q0 := (specProj {0} (choi M) * choi N).trace.re / Fintype.card a
    have hq0le : q0 ≤ 1 := by
      obtain ⟨T1, hT1par, _, hT1acc⟩ := hTseq 1 le_rfl
      obtain ⟨_, hT1_2psd, σ, _, hσtr, hsum⟩ := hT1par
      have hNpsd : (choiPow N 1).PosSemidef := prodChoi_posSemidef (fun _ => hN)
      have h2 : 0 ≤ (T1.2 * choiPow N 1).trace.re := psd_trace_mul_re_nonneg hT1_2psd hNpsd
      have htot : ((T1.1 + T1.2) * choiPow N 1).trace = 1 := by
        rw [hsum, trace_kron_one_mul, ptraceB_choiPow hN 1, Matrix.mul_one, hσtr]
      have htot_re : accProb N 1 T1.1 + (T1.2 * choiPow N 1).trace.re = 1 := by
        have := congrArg Complex.re htot
        simpa [accProb, Matrix.add_mul, Matrix.trace_add] using this
      have hacc1 : accProb N 1 T1.1 = q0 := by simpa [pow_one] using hT1acc
      linarith
    have hq0pos' : 0 < q0 := hq0pos
    have hpow_lim : Tendsto (fun n : ℕ => 1 - (1 - q0) ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - q0) (by linarith : 1 - q0 < 1))
    have hev : ∀ᶠ n in atTop, δ < 1 - (1 - q0) ^ n :=
      hpow_lim.eventually (Ioi_mem_nhds hδ1)
    have hev_top : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ)⁻¹ : ℝ) : EReal) * modSmoothDmax s δ n N M = ⊤ := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hev] with n hn hδlt
      obtain ⟨T, hTpar, hTM, hTN⟩ := hTseq n hn
      have hempty : ¬ ∃ l : ℝ, 0 ≤ l ∧ ∃ Q ∈ Kset a b .all n,
          (l • choiPow M n + δ • Q - choiPow N n).PosSemidef := by
        rintro ⟨l, hl, Q, ⟨hQpsd, hQptr⟩, hdom⟩
        obtain ⟨hT1psd, hT2psd, σ, _, hσtr, hsum⟩ := hTpar
        have hnonneg := psd_trace_mul_re_nonneg hT1psd hdom
        have hQle : (T.1 * Q).trace.re ≤ 1 := by
          have h2 : 0 ≤ (T.2 * Q).trace.re := psd_trace_mul_re_nonneg hT2psd hQpsd
          have htot : ((T.1 + T.2) * Q).trace = 1 := by
            rw [hsum, trace_kron_one_mul, hQptr, Matrix.mul_one, hσtr]
          have htot_re : (T.1 * Q).trace.re + (T.2 * Q).trace.re = 1 := by
            have := congrArg Complex.re htot
            simpa [Matrix.add_mul, Matrix.trace_add] using this
          linarith
        have hexp : (T.1 * (l • choiPow M n + δ • Q - choiPow N n)).trace.re =
            l * accProb M n T.1 + δ * (T.1 * Q).trace.re - accProb N n T.1 := by
          simp [accProb, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
        rw [hexp, hTM, hTN] at hnonneg
        nlinarith
      have hall_top : modSmoothDmax .all δ n N M = ⊤ := by
        unfold modSmoothDmax
        have hinf : (⨅ (l : ℝ) (_ : 0 ≤ l ∧ ∃ Q ∈ Kset a b .all n,
            (l • choiPow M n + δ • Q - choiPow N n).PosSemidef), ENNReal.ofReal l) = ⊤ := by
          rw [iInf_eq_top]
          intro l
          rw [iInf_eq_top]
          intro ⟨hl, Q, hQ, hdom⟩
          exact absurd ⟨l, hl, Q, hQ, hdom⟩ hempty
        rw [hinf, ENNReal.log_top]
      have hs_top : modSmoothDmax s δ n N M = ⊤ :=
        top_unique (hall_top ▸ modSmoothDmax_le_of_subset δ n N M (kset_mono_all s n))
      rw [hs_top]
      have hpos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) := by
        exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)
      exact EReal.mul_top_of_pos hpos
    rw [hregTop]
    exact tendsto_const_nhds.congr' (hev_top.mono fun _ h => h.symm)

