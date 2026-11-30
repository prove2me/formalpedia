-- Prove2me | solution 1 for KannanLattice.Core.lattice_free_body_few_integral_translates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:55.700947+00:00
-- url     : https://prove2.me/submissions/144ec3da-89d5-44c5-b8a4-d493e46352db

import Mathlib
import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_dd.hex_07.Def_KannanLattice_Core_IsReduced
import Theorems.hex_4b.hex_c1.Thm_KannanLattice_Core_exists_reduced_basis
import Theorems.hex_d3.hex_91.Thm_KannanLattice_Core_exists_lattice_point_near_projection
import Theorems.hex_9e.hex_c9.Thm_KannanLattice_John_john_ellipsoid
import Theorems.hex_05.hex_c1.Thm_KannanLattice_Pack_card_le_of_separated

namespace KannanLattice.Core.Aux

open Pointwise Submodule


/-- nonzero elements of a set have norm ≥ lambdaOne -/
theorem lambdaOne_le {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) (y : EuclideanSpace ℝ (Fin k))
    (hy : y ∈ S) (hy0 : y ≠ 0) : lambdaOne S ≤ ‖y‖ := by
  unfold lambdaOne
  exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩ ⟨y, ⟨hy, hy0⟩, rfl⟩

theorem projOrth_zero {m k : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin k)) (j : Fin m) (hj : (j : ℕ) = 0)
    (v : EuclideanSpace ℝ (Fin k)) : projOrth b j v = v := by
  unfold projOrth
  have : b '' Set.Iio j = ∅ := by
    rw [Set.image_eq_empty]; ext i; simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact Fin.le_def.2 (by omega)
  apply Submodule.starProjection_eq_self_iff.2
  rw [this, Submodule.span_empty, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem projLattice_zero {m k : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin k)) (j : Fin m) (hj : (j : ℕ) = 0) :
    projLattice b j = (lattice b : Set _) := by
  unfold projLattice
  simp [projOrth_zero b j hj]

theorem gsLen_zero {m k : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin k)) (j : Fin m) (hj : (j : ℕ) = 0) :
    gsLen b j = ‖b j‖ := by
  unfold gsLen
  rw [InnerProductSpace.gramSchmidt_def]
  have : Finset.Iio j = ∅ := by
    ext i; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.le_def.2 (by omega)
  simp [this]

theorem image_Iio_one {m k : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin k)) (j0 j1 : Fin m)
    (h0 : (j0 : ℕ) = 0) (h1 : (j1 : ℕ) = 1) : b '' Set.Iio j1 = {b j0} := by
  have : Set.Iio j1 = {j0} := by
    ext i; simp only [Set.mem_Iio, Set.mem_singleton_iff]
    rw [Fin.lt_def, Fin.ext_iff]; omega
  rw [this, Set.image_singleton]

/-- The rounding argument: in a reduced basis, nonzero vectors of `L_2` have norm
`≥ (√3/2) b_1(1)`. -/
theorem projLattice_one_lower {m k : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin k))
    (hred : IsReduced b) (j0 j1 : Fin m) (h0 : (j0 : ℕ) = 0) (h1 : (j1 : ℕ) = 1)
    (y : EuclideanSpace ℝ (Fin k)) (hy : y ∈ projLattice b j1) (hy0 : y ≠ 0) :
    Real.sqrt 3 / 2 * gsLen b j0 ≤ ‖y‖ := by
  obtain ⟨z, hz, rfl⟩ := hy
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ {b j0} with hW
  have hSW : Submodule.span ℝ (b '' Set.Iio j1) = W := by rw [image_Iio_one b j0 j1 h0 h1]
  set y := projOrth b j1 z with hydef
  have hyW : y ∈ Wᗮ := by
    rw [← hSW]; exact Submodule.starProjection_apply_mem _ _
  have hzy : z - y ∈ W := by
    have := Submodule.sub_starProjection_mem_orthogonal (K := (Submodule.span ℝ (b '' Set.Iio j1))ᗮ) z
    rw [Submodule.orthogonal_orthogonal] at this
    rw [← hSW]; exact this
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hzy
  have hz' : z = y + t • b j0 := by rw [ht]; abel
  set kk : ℤ := round t
  set z' := z - kk • b j0 with hz'def
  have hb0mem : b j0 ∈ lattice b := Submodule.subset_span ⟨j0, rfl⟩
  have hz'mem : z' ∈ lattice b := Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hb0mem)
  have hz'eq : z' = y + (t - kk) • b j0 := by
    rw [hz'def, hz', sub_smul, ← Int.cast_smul_eq_zsmul ℝ]; abel
  have horth : inner ℝ y ((t - kk) • b j0) = 0 := by
    have : (t - kk) • b j0 ∈ W := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact Submodule.inner_left_of_mem_orthogonal this hyW
  have hnorm : ‖z'‖ ^ 2 = ‖y‖ ^ 2 + (t - kk) ^ 2 * ‖b j0‖ ^ 2 := by
    rw [hz'eq, norm_add_sq_real, horth, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hz'0 : z' ≠ 0 := by
    intro h0'
    apply hy0
    have hyv : y = -((t - kk) • b j0) := by rw [hz'eq] at h0'; exact eq_neg_of_add_eq_zero_left h0'
    have hyW' : y ∈ W := by rw [hyv]; exact W.neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    exact (Submodule.mem_orthogonal' _ _).1 hyW y hyW' |> fun h => by
      simpa using (inner_self_eq_zero (𝕜 := ℝ)).1 (by rw [real_inner_comm]; exact h)
  have hlow : gsLen b j0 ≤ ‖z'‖ := by
    rw [hred.1 j0, projLattice_zero b j0 h0]
    exact lambdaOne_le _ _ hz'mem hz'0
  have hround : |t - kk| ≤ 1 / 2 := abs_sub_round t
  have hg0 : gsLen b j0 = ‖b j0‖ := gsLen_zero b j0 h0
  rw [hg0] at hlow ⊢
  have hsq : (t - kk) ^ 2 ≤ 1 / 4 := by
    have := sq_abs (t - kk) ▸ pow_le_pow_left₀ (abs_nonneg _) hround 2
    nlinarith
  have hb0n := norm_nonneg (b j0)
  have hyn := norm_nonneg y
  have key : 3 / 4 * ‖b j0‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have := pow_le_pow_left₀ hb0n hlow 2
    nlinarith
  have h3 : Real.sqrt 3 / 2 * ‖b j0‖ = Real.sqrt (3 / 4 * ‖b j0‖ ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb0n, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h3]
  calc Real.sqrt (3 / 4 * ‖b j0‖ ^ 2) ≤ Real.sqrt (‖y‖ ^ 2) := Real.sqrt_le_sqrt key
    _ = ‖y‖ := Real.sqrt_sq hyn

end KannanLattice.Core.Aux

namespace KannanLattice.Core.Aux

open Pointwise Submodule

theorem finset_card_le {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ y ∈ projLattice b i, y ≠ 0 → δ ≤ ‖y‖)
    (c : EuclideanSpace ℝ (Fin n)) (hc : c ∈ (span ℝ (b '' Set.Iio i))ᗮ)
    (T : Finset (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ y ∈ T, y ∈ projLattice b i ∧ ‖y - c‖ ≤ n) :
    T.card ≤ ⌊((2 * n + δ) / δ) ^ (Module.finrank ℝ (span ℝ (b '' Set.Iio i))ᗮ)⌋₊ := by
  set W := (span ℝ (b '' Set.Iio i))ᗮ
  have hTW : ∀ y ∈ T, y ∈ W := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := (hT y hy).1
    exact Submodule.starProjection_apply_mem _ _
  classical
  set T' : Finset W := T.subtype (· ∈ W)
  have hcard : T'.card = T.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hTW]
  have hsub : ∀ y ∈ projLattice b i, ∀ y' ∈ projLattice b i, y - y' ∈ projLattice b i := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    exact ⟨z - z', Submodule.sub_mem _ hz hz', map_sub _ _ _⟩
  have := KannanLattice.Pack.card_le_of_separated T' ⟨c, hc⟩ n δ (Nat.cast_nonneg _) hδ
    (by
      intro x hx
      rw [Finset.mem_subtype] at hx
      have := (hT _ hx).2
      exact (le_of_eq_of_le rfl this))
    (by
      intro x hx y hy hxy
      rw [Finset.mem_subtype] at hx hy
      have hne : (x : EuclideanSpace ℝ (Fin n)) - y ≠ 0 := by
        rw [sub_ne_zero]; exact fun h => hxy (Subtype.ext h)
      have := hsep _ (hsub _ (hT _ hx).1 _ (hT _ hy).1) hne
      exact (le_of_le_of_eq this rfl))
  rw [hcard] at this
  exact Nat.le_floor this

theorem count_translates (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (τ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n))
    (hK : ∀ x ∈ K, ‖τ x - p‖ ≤ n)
    (b : Fin n → EuclideanSpace ℝ (Fin n)) (hb : LinearIndependent ℝ b)
    (hlat : ∀ x, x ∈ lattice b ↔ ∃ z, x = τ (intPt z))
    (i : Fin n) (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ y ∈ projLattice b i, y ≠ 0 → δ ≤ ‖y‖) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∃ S : Set (Fin n → ℤ), V = Submodule.span ℝ (intPt '' S)) ∧
      Module.finrank ℝ V = i ∧
      {A : Set (EuclideanSpace ℝ (Fin n)) |
          ∃ z : Fin n → ℤ, A = intPt z +ᵥ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
            (A ∩ K).Nonempty}.encard ≤
        ((⌊((2 * n + δ) / δ) ^ (n - (i : ℕ))⌋₊ : ℕ) : ℕ∞) := by
  classical
  set V0 := span ℝ (b '' Set.Iio i) with hV0
  set P := projOrth b i with hP
  have hPdef : ∀ v, P v = V0ᗮ.starProjection v := fun v => rfl
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V0.map (τ.symm : _ →ₗ[ℝ] _) with hVdef
  -- integer generators
  have hbl : ∀ j, ∃ z, b j = τ (intPt z) := fun j => (hlat _).1 (Submodule.subset_span ⟨j, rfl⟩)
  choose zf hzf using hbl
  have hS : V = span ℝ (intPt '' (zf '' Set.Iio i)) := by
    rw [hVdef, hV0, Submodule.map_span]
    congr 1
    rw [Set.image_image, Set.image_image]
    apply Set.image_congr
    intro j _
    simp [hzf j]
  -- dimension
  have hfr0 : Module.finrank ℝ V0 = i := by
    have hli : LinearIndependent ℝ (fun j : Set.Iio i => b j) := hb.comp _ Subtype.val_injective
    have := finrank_span_eq_card hli
    rw [show Set.range (fun j : Set.Iio i => b j) = b '' Set.Iio i by ext; simp] at this
    rw [hV0, this]
    simp
  have hfr : Module.finrank ℝ V = i := by
    rw [hVdef]
    have := LinearEquiv.finrank_map_eq τ.symm.toLinearEquiv V0
    rw [← hfr0, ← this]
  have hfrW : Module.finrank ℝ V0ᗮ = n - i := by
    have := Submodule.finrank_add_finrank_orthogonal V0
    rw [finrank_euclideanSpace_fin, hfr0] at this
    omega
  refine ⟨V, ⟨_, hS⟩, hfr, ?_⟩
  -- membership in V
  have hmemV : ∀ v, v ∈ V ↔ τ v ∈ V0 := by
    intro v
    rw [hVdef, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨τ v, h, by simp⟩
  have hPV : ∀ v ∈ V0, P v = 0 := by
    intro v hv
    rw [hPdef, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hv
  have hPker : ∀ v, P v = 0 → v ∈ V0 := by
    intro v hv
    rw [hPdef, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hv
    exact hv
  -- the translate map
  set Tset := {A : Set (EuclideanSpace ℝ (Fin n)) |
          ∃ z : Fin n → ℤ, A = intPt z +ᵥ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
            (A ∩ K).Nonempty}
  let F : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun A => if h : A.Nonempty then P (τ h.some) else 0
  have hFval : ∀ z : Fin n → ℤ, ∀ a ∈ intPt z +ᵥ (V : Set (EuclideanSpace ℝ (Fin n))),
      P (τ a) = P (τ (intPt z)) := by
    intro z a ha
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at ha
    have h1 : τ (-intPt z + a) ∈ V0 := (hmemV _).1 ha
    have h2 := hPV _ h1
    rw [map_add, map_add, map_neg, map_neg] at h2
    exact (neg_add_eq_zero.1 h2).symm
  have hFA : ∀ z : Fin n → ℤ, F (intPt z +ᵥ (V : Set (EuclideanSpace ℝ (Fin n)))) =
      P (τ (intPt z)) := by
    intro z
    have hne : (intPt z +ᵥ (V : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
      ⟨intPt z, by rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel]; exact V.zero_mem⟩
    simp only [F, dif_pos hne]
    exact hFval z _ hne.some_mem
  have hinj : Set.InjOn F Tset := by
    rintro _ ⟨z1, rfl, -⟩ _ ⟨z2, rfl, -⟩ h
    rw [hFA, hFA] at h
    have h0 : P (τ (intPt z1 - intPt z2)) = 0 := by rw [map_sub, map_sub, h, sub_self]
    have hdiff : intPt z1 - intPt z2 ∈ V := (hmemV _).2 (hPker _ h0)
    ext w
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      vadd_eq_add]
    rw [SetLike.mem_coe, SetLike.mem_coe]
    constructor
    · intro hw
      have e : -intPt z2 + w = -intPt z1 + w + (intPt z1 - intPt z2) := by abel
      rw [e]; exact V.add_mem hw hdiff
    · intro hw
      have e : -intPt z1 + w = -intPt z2 + w - (intPt z1 - intPt z2) := by abel
      rw [e]; exact V.sub_mem hw hdiff
  -- the image lies in a finite set
  set c := P p with hc
  have hcW : c ∈ V0ᗮ := Submodule.starProjection_apply_mem _ _
  set Y := {y | y ∈ projLattice b i ∧ ‖y - c‖ ≤ n} with hY
  have hFY : F '' Tset ⊆ Y := by
    rintro _ ⟨_, ⟨z, rfl, a, haA, haK⟩, rfl⟩
    rw [hFA]
    refine ⟨⟨τ (intPt z), (hlat _).2 ⟨z, rfl⟩, rfl⟩, ?_⟩
    rw [← hFval z a haA, hc, ← map_sub]
    exact le_trans (Submodule.norm_starProjection_apply_le _ _) (hK a haK)
  set N := ⌊((2 * n + δ) / δ) ^ (n - (i : ℕ))⌋₊
  have hfinset : ∀ T : Finset (EuclideanSpace ℝ (Fin n)), (T : Set _) ⊆ Y → T.card ≤ N := by
    intro T hT
    have := finset_card_le b i δ hδ hsep c hcW T (fun y hy => hT hy)
    rwa [hfrW] at this
  have hYfin : Y.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := hfinset T hT
    omega
  calc Tset.encard = (F '' Tset).encard := (hinj.encard_image).symm
    _ ≤ Y.encard := Set.encard_le_encard hFY
    _ = (hYfin.toFinset.card : ℕ∞) := hYfin.encard_eq_coe_toFinset_card
    _ ≤ N := by
      exact_mod_cast hfinset _ (by simp)

end KannanLattice.Core.Aux

namespace KannanLattice.Core.Aux

theorem num1 (n : ℕ) (hn : 2 ≤ n) (g : ℝ) (hg : 1 ≤ Real.sqrt n / 2 * g) :
    0 < g ∧ (2 * n + g) / g ≤ (n : ℝ) ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt n with hsdef
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hgpos : 0 < g := by
    by_contra h; push Not at h; nlinarith
  refine ⟨hgpos, ?_⟩
  have hsg : 2 ≤ s * g := by linarith
  have hs14 : 1.4 ≤ s := by nlinarith
  rw [div_le_iff₀ hgpos]
  have h1 : s ^ 3 + 1 ≤ s ^ 4 := by nlinarith [mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) hs0]
  have h2 : (n : ℝ) ^ 2 = s ^ 4 := by rw [← hs2]; ring
  have h3 : (n : ℝ) * s = s ^ 3 := by rw [← hs2]; ring
  -- 2n + g ≤ (n s + 1) g ≤ n^2 g
  have h4 : 2 * (n : ℝ) ≤ n * s * g := by nlinarith
  nlinarith

theorem num2 (n : ℕ) (hn : 3 ≤ n) (g : ℝ) (hg : 1 ≤ Real.sqrt n / 2 * g) :
    0 < Real.sqrt 3 / 2 * g ∧
      (2 * n + Real.sqrt 3 / 2 * g) / (Real.sqrt 3 / 2 * g) ≤ (n : ℝ) ^ 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt n with hsdef
  set r := Real.sqrt 3 with hrdef
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hrs : r ≤ s := Real.sqrt_le_sqrt hn'
  have hgpos : 0 < g := by
    by_contra h; push Not at h; nlinarith
  have hδ : 0 < r / 2 * g := by positivity
  refine ⟨hδ, ?_⟩
  have hsg : 2 ≤ s * g := by linarith
  rw [div_le_iff₀ hδ]
  -- goal: 2n + δ ≤ n^2 δ, i.e. 2 s^2 ≤ (s^4 - 1) r g / 2
  have h2 : (n : ℝ) ^ 2 = s ^ 4 := by rw [← hs2]; ring
  rw [h2, ← hs2]
  have hs3 : r ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr0.le hrs 3
  have hs4 : r * s ^ 3 ≤ s ^ 4 := by
    have := mul_le_mul_of_nonneg_right hrs (pow_nonneg hs0 3); nlinarith
  -- r s^4 ≥ 2 s^3 + r
  have key : 2 * s ^ 3 + r ≤ r * s ^ 4 := by
    have : r * (r * s ^ 3) ≤ r * s ^ 4 := mul_le_mul_of_nonneg_left hs4 hr0.le
    have hr3 : r ^ 3 = 3 * r := by rw [pow_succ, hr2]
    nlinarith
  -- (s^4 - 1) r g / 2 ≥ (s^4-1) r / s  ≥ 2 s^2
  have hgs : 2 / s ≤ g := by
    have hspos : 0 < s := by nlinarith
    rw [div_le_iff₀ hspos]; linarith
  have hspos : 0 < s := by nlinarith
  have e1 : 2 * s ^ 2 + r / 2 * (2 / s) ≤ s ^ 4 * (r / 2 * (2 / s)) := by
    field_simp
    nlinarith
  have hmono : 2 * s ^ 2 + r / 2 * g ≤ s ^ 4 * (r / 2 * g) := by
    have hd : 0 ≤ g - 2 / s := by linarith
    have hs41 : 1 ≤ s ^ 4 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s ^ 4 - 1) (mul_nonneg hr0.le hd)]
  exact hmono

theorem num3 (g : ℝ) (hg : 1 ≤ Real.sqrt 2 / 2 * g) :
    0 < Real.sqrt 3 / 2 * g ∧
      (2 * 2 + Real.sqrt 3 / 2 * g) / (Real.sqrt 3 / 2 * g) < 5 := by
  set s := Real.sqrt 2
  set r := Real.sqrt 3
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hrs : s < r := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgpos : 0 < g := by
    by_contra h; push Not at h; nlinarith
  have hδ : 0 < r / 2 * g := by positivity
  refine ⟨hδ, ?_⟩
  rw [div_lt_iff₀ hδ]
  -- need 4 < 4 δ i.e. δ > 1:  r g / 2 > 1 since s g ≥ 2 and r > s
  nlinarith

end KannanLattice.Core.Aux

open Pointwise Submodule KannanLattice.Core KannanLattice.Core.Aux

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hconv : Convex ℝ K)
    (hbdd : Bornology.IsBounded K) (hbody : (interior K).Nonempty)
    (hfree : ∀ z : Fin n → ℤ, intPt z ∉ K) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∃ S : Set (Fin n → ℤ), V = Submodule.span ℝ (intPt '' S)) ∧
      1 ≤ Module.finrank ℝ V ∧ Module.finrank ℝ V ≤ n - 1 ∧
      {A : Set (EuclideanSpace ℝ (Fin n)) |
          ∃ z : Fin n → ℤ, A = intPt z +ᵥ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
            (A ∩ K).Nonempty}.encard ≤
        ((n ^ (2 * (n - Module.finrank ℝ V)) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨A, c, hin, hout⟩ := KannanLattice.John.john_ellipsoid (closure K) hconv.closure
    hbdd.isCompact_closure (hbody.mono (interior_mono subset_closure))
  rw [finrank_euclideanSpace_fin] at hout
  set τ := A.symm with hτ
  set p := τ c with hp
  have hK : ∀ x ∈ K, ‖τ x - p‖ ≤ n := fun x hx => by
    rw [hp, ← map_sub]; exact hout x (subset_closure hx)
  have hball : ∀ x, ‖τ x - p‖ < 1 → x ∈ K := by
    intro x hx
    set O := {x | ‖A.symm (x - c)‖ < 1}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    have hOK : O ⊆ closure K := by
      intro w hw
      have := hin (A.symm (w - c)) (le_of_lt hw)
      simpa using this
    have hint := interior_maximal hOK hO
    rw [hconv.interior_closure_eq_interior_of_nonempty_interior hbody] at hint
    apply interior_subset (hint _)
    show ‖A.symm (x - c)‖ < 1
    rw [map_sub]; exact hx
  -- the lattice τ ℤⁿ
  set e := EuclideanSpace.basisFun (Fin n) ℝ
  set b0 : Fin n → EuclideanSpace ℝ (Fin n) := fun j => τ (e j) with hb0
  have hb0li : LinearIndependent ℝ b0 := by
    have := e.toBasis.linearIndependent.map' τ.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
    have h2 : b0 = ⇑τ.toLinearEquiv.toLinearMap ∘ ⇑e.toBasis := by funext j; simp [b0]
    rw [h2]; exact this
  have hint : ∀ z : Fin n → ℤ, intPt z = ∑ j, (z j : ℝ) • e j := by
    intro z; ext j; simp [intPt, e, Pi.single_apply]
  have hlat0 : ∀ x, x ∈ lattice b0 ↔ ∃ z, x = τ (intPt z) := by
    intro x
    unfold lattice
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      rw [hint, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Int.cast_smul_eq_zsmul]
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      rw [hint, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨b, hb, hlb, hred⟩ := exists_reduced_basis n n b0 hb0li
  have hlat : ∀ x, x ∈ lattice b ↔ ∃ z, x = τ (intPt z) := by rw [hlb]; exact hlat0
  -- covering radius bound
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have htop : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb.span_eq_top_of_card_eq_finrank (by simp)
  have hpm : p ∈ Submodule.span ℝ (Set.range b) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨v, hv, -, hv2⟩ := exists_lattice_point_near_projection n n b hb p
  rw [Submodule.starProjection_eq_self_iff.2 hpm] at hv2
  obtain ⟨i, hi⟩ := Finite.exists_max (gsLen b)
  have hcov : 1 ≤ Real.sqrt n / 2 * gsLen b i := by
    have h1 := hv2 i hi
    obtain ⟨z, rfl⟩ := (hlat v).1 hv
    by_contra hlt
    push Not at hlt
    apply hfree z
    apply hball
    rw [← norm_neg, neg_sub]; linarith
  by_cases hi0 : (i : ℕ) = 0
  · -- argmax at the first index: use L_2
    set j1 : Fin n := ⟨1, by omega⟩
    have hsep : ∀ y ∈ projLattice b j1, y ≠ 0 → Real.sqrt 3 / 2 * gsLen b i ≤ ‖y‖ :=
      fun y hy hy0 => projLattice_one_lower b hred i j1 hi0 rfl y hy hy0
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · have hn2 : n = 2 := by omega
      subst hn2
      obtain ⟨hδ, hq⟩ := num3 (gsLen b i) (by exact_mod_cast hcov)
      obtain ⟨V, hS, hfr, hcount⟩ := count_translates 2 K τ p hK b hb hlat j1 _ hδ hsep
      refine ⟨V, hS, by simp [hfr, j1], by simp [hfr, j1], le_trans hcount ?_⟩
      rw [hfr]
      set X := (2 * 2 + Real.sqrt 3 / 2 * gsLen b i) / (Real.sqrt 3 / 2 * gsLen b i) with hX
      have hx0 : 0 ≤ X := by positivity
      have h5 := (Nat.floor_lt hx0).2 (show X < ((5 : ℕ) : ℝ) by push_cast; linarith)
      have e2 : (2 * ((2 : ℕ) : ℝ) + Real.sqrt 3 / 2 * gsLen b i) / (Real.sqrt 3 / 2 * gsLen b i)
          = X := by rw [hX]; norm_num
      have hj1 : (2 : ℕ) - ((j1 : Fin 2) : ℕ) = 1 := rfl
      rw [e2, hj1, pow_one]
      have : ⌊X⌋₊ ≤ 2 ^ (2 * 1) := by norm_num; omega
      exact_mod_cast this
    · obtain ⟨hδ, hq⟩ := num2 n hn3 (gsLen b i) hcov
      obtain ⟨V, hS, hfr, hcount⟩ := count_translates n K τ p hK b hb hlat j1 _ hδ hsep
      refine ⟨V, hS, by simp [hfr, j1], by simp [hfr, j1]; omega, le_trans hcount ?_⟩
      rw [hfr]
      have hx : 0 ≤ ((2 * (n : ℝ) + Real.sqrt 3 / 2 * gsLen b i) / (Real.sqrt 3 / 2 * gsLen b i)) :=
        by positivity
      have h1 := Nat.floor_le (pow_nonneg hx (n - (j1 : ℕ)))
      have h2 := pow_le_pow_left₀ hx hq (n - (j1 : ℕ))
      have h3 : (⌊((2 * (n : ℝ) + Real.sqrt 3 / 2 * gsLen b i) / (Real.sqrt 3 / 2 * gsLen b i)) ^
          (n - (j1 : ℕ))⌋₊ : ℝ) ≤ ((n ^ (2 * (n - (j1 : ℕ))) : ℕ) : ℝ) := by
        push_cast; rw [pow_mul]; linarith
      exact_mod_cast h3
  · obtain ⟨hδ, hq⟩ := num1 n hn (gsLen b i) hcov
    have hsep : ∀ y ∈ projLattice b i, y ≠ 0 → gsLen b i ≤ ‖y‖ := by
      intro y hy hy0; rw [hred.1 i]; exact lambdaOne_le _ _ hy hy0
    obtain ⟨V, hS, hfr, hcount⟩ := count_translates n K τ p hK b hb hlat i _ hδ hsep
    refine ⟨V, hS, by rw [hfr]; omega, by rw [hfr]; omega, le_trans hcount ?_⟩
    rw [hfr]
    have hx : 0 ≤ (2 * (n : ℝ) + gsLen b i) / gsLen b i := by positivity
    have h1 := Nat.floor_le (pow_nonneg hx (n - (i : ℕ)))
    have h2 := pow_le_pow_left₀ hx hq (n - (i : ℕ))
    have h3 : (⌊((2 * (n : ℝ) + gsLen b i) / gsLen b i) ^ (n - (i : ℕ))⌋₊ : ℝ) ≤
        ((n ^ (2 * (n - (i : ℕ))) : ℕ) : ℝ) := by
      push_cast; rw [pow_mul]; linarith
    exact_mod_cast h3
