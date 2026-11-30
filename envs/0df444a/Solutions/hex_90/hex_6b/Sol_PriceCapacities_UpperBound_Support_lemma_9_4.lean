-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.lemma_9_4
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:52:45.937108+00:00
-- url     : https://prove2.me/submissions/34952b0b-1ef7-4859-bd46-61f4d856d4a8

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_b8.hex_58.Thm_PriceCapacities_UpperBound_Support_lemma_9_3
import Theorems.hex_78.hex_18.Thm_PriceCapacities_UpperBound_Support_lemma_6_6_gen
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_9_3)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_6_6_gen)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

end wsum

lemma wsum_fadd (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x + g x) = wsum W f + wsum W g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) :
    ∃ i ∈ tight D β x, assignL D β x = D x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (tight_nonempty D β x) fun i => D x i
  exact ⟨i, hi, h⟩

lemma assignL_nonneg {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) (β : ι → ℝ) (x : X) :
    0 ≤ assignL D β x := by
  obtain ⟨i, -, h⟩ := exists_assignL D β x
  rw [h]; exact hD x i

end CapCoreset
end

section
namespace CapCoreset

open Finset

lemma add_pow_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (u + v) ^ n ≤ 2 ^ n * (u ^ n + v ^ n) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ n ≤ (2 * v) ^ n := by gcongr; linarith
      _ = 2 ^ n * v ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hu n]
  · calc (u + v) ^ n ≤ (2 * u) ^ n := by gcongr; linarith
      _ = 2 ^ n * u ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hv n]

section pairs

variable {X : Type*}

variable [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]

end pairs

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_sub_starProjection_le (U : Submodule ℝ E) [U.HasOrthogonalProjection] (y x : E)
    (hx : x ∈ U) : ‖y - U.starProjection y‖ ≤ ‖y - x‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨x, hx⟩ : U)

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

theorem projection_lemma (S : Finset E) (c y : E) (hy : y ∈ S) (V₀ : Submodule ℝ E)
    [FiniteDimensional ℝ V₀] {τ : ℝ} (hτ : 0 < τ) :
    ∃ T ⊆ S, y ∈ T ∧ (T.card : ℝ) ≤ 1 + (τ⁻¹) ^ 2 ∧
      ∀ x ∈ S, |⟪x - (genSub V₀ T).starProjection x, c - (genSub V₀ T).starProjection c⟫| ≤
        τ * ‖x - (genSub V₀ T).starProjection x‖ * ‖c - y‖ := by
  classical
  set d := ‖c - y‖ with hd
  have hyT : ∀ T : Finset E, y ∈ T → y ∈ genSub V₀ T := fun T h =>
    Submodule.mem_sup_right (Submodule.subset_span (by exact_mod_cast h))
  rcases (norm_nonneg (c - y)).lt_or_eq with hdpos | hd0
  swap
  ·
    refine ⟨{y}, by simpa using hy, Finset.mem_singleton_self y, ?_, fun x _ => ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]; nlinarith [sq_nonneg τ⁻¹]
    · have hcy : c = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      have hc : (genSub V₀ {y}).starProjection c = c :=
        (Submodule.starProjection_eq_self_iff).mpr (hcy ▸ hyT {y} (Finset.mem_singleton_self y))
      rw [hc, sub_self, inner_zero_right, abs_zero]
      exact mul_nonneg (mul_nonneg hτ.le (norm_nonneg _)) (norm_nonneg _)
  set pot : Finset E → ℝ := fun T => ‖c - (genSub V₀ T).starProjection c‖ ^ 2 with hpot
  let good : Finset E → Prop := fun T =>
    y ∈ T ∧ pot T ≤ d ^ 2 - ((T.card : ℝ) - 1) * τ ^ 2 * d ^ 2
  let G := S.powerset.filter good
  have hyG : {y} ∈ G := by
    refine Finset.mem_filter.mpr ⟨by simpa using hy, Finset.mem_singleton_self y, ?_⟩
    simp only [hpot, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_starProjection_le _ c y (hyT {y} (Finset.mem_singleton_self y))) 2
  obtain ⟨T, hTG, hTmax⟩ := Finset.exists_max_image G Finset.card ⟨{y}, hyG⟩
  obtain ⟨hTS, hyT', hpotT⟩ := Finset.mem_filter.mp hTG
  have hTS : T ⊆ S := Finset.mem_powerset.mp hTS
  refine ⟨T, hTS, hyT', ?_, ?_⟩
  ·
    have h0 : 0 ≤ pot T := sq_nonneg _
    have hd2 : 0 < d ^ 2 := by positivity
    have : ((T.card : ℝ) - 1) * τ ^ 2 ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hτ2 : 0 < τ ^ 2 := by positivity
    rw [inv_pow, ← one_div]
    have := (le_div_iff₀ hτ2).mpr this
    linarith
  · intro x hxS
    by_contra hviol
    push Not at hviol
    set V := genSub V₀ T
    set u := x - V.starProjection x with hu
    set w := c - V.starProjection c with hw
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left, abs_zero, norm_zero, mul_zero, zero_mul] at hviol
      exact lt_irrefl _ hviol
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hxT : x ∉ T := by
      intro hx
      apply hu0
      rw [hu, sub_eq_zero]
      exact ((Submodule.starProjection_eq_self_iff).mpr
        (Submodule.mem_sup_right (Submodule.subset_span (by exact_mod_cast hx)))).symm
    set T' := insert x T
    have hVV' : V ≤ genSub V₀ T' :=
      sup_le_sup_left (Submodule.span_mono (by simp [T', Finset.coe_insert])) _
    have hxV' : x ∈ genSub V₀ T' :=
      Submodule.mem_sup_right (Submodule.subset_span (by simp [T']))
    set t := ⟪u, w⟫ / ‖u‖ ^ 2 with ht
    have hpmem : V.starProjection c + t • u ∈ genSub V₀ T' := by
      refine Submodule.add_mem _ (hVV' (Submodule.starProjection_apply_mem V c)) ?_
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ hxV' ?_)
      exact hVV' (Submodule.starProjection_apply_mem V x)
    have hpot' : pot T' ≤ pot T - ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
      have hle := norm_sub_starProjection_le (genSub V₀ T') c _ hpmem
      have e : c - (V.starProjection c + t • u) = w - t • u := by rw [hw]; abel
      rw [e] at hle
      have hsq : ‖w - t • u‖ ^ 2 = pot T - ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, real_inner_comm, ht]
        simp only [hpot]
        rw [← hw]
        field_simp
        ring
      calc pot T' = ‖c - (genSub V₀ T').starProjection c‖ ^ 2 := rfl
        _ ≤ ‖w - t • u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = _ := hsq
    have hgain : τ ^ 2 * d ^ 2 < ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : τ * ‖u‖ * d < |⟪u, w⟫| := hviol
      have h2 : 0 ≤ τ * ‖u‖ * d := by positivity
      have := mul_lt_mul'' h1 h1 h2 h2
      rw [← sq_abs ⟪u, w⟫]
      nlinarith
    have hT'G : T' ∈ G := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxS hTS),
        Finset.mem_insert_of_mem hyT', ?_⟩
      rw [Finset.card_insert_of_notMem hxT]
      push_cast
      linarith
    have := hTmax T' hT'G
    rw [Finset.card_insert_of_notMem hxT] at this
    omega

theorem projected_distance_sq (V : Submodule ℝ E) [V.HasOrthogonalProjection] (x c : E)
    {τ D : ℝ} (hcross : |⟪x - V.starProjection x, c - V.starProjection c⟫| ≤
      τ * ‖x - V.starProjection x‖ * D) (hD : D ≤ ‖x - c‖) (hτ : 0 ≤ τ) :
    |(‖V.starProjection x - V.starProjection c‖ ^ 2 + ‖x - V.starProjection x‖ ^ 2 +
        ‖c - V.starProjection c‖ ^ 2) - ‖x - c‖ ^ 2| ≤
      2 * τ * ‖x - V.starProjection x‖ * ‖x - c‖ := by
  set px := V.starProjection x
  set pc := V.starProjection c
  have hdec : x - c = (px - pc) + ((x - px) - (c - pc)) := by abel
  have horth1 : ⟪px - pc, x - px⟫ = 0 := by
    have hmem : px - pc ∈ V := Submodule.sub_mem _ (Submodule.starProjection_apply_mem V x)
      (Submodule.starProjection_apply_mem V c)
    exact Submodule.inner_right_of_mem_orthogonal hmem
      (Submodule.sub_starProjection_mem_orthogonal x)
  have horth2 : ⟪px - pc, c - pc⟫ = 0 := by
    have hmem : px - pc ∈ V := Submodule.sub_mem _ (Submodule.starProjection_apply_mem V x)
      (Submodule.starProjection_apply_mem V c)
    exact Submodule.inner_right_of_mem_orthogonal hmem
      (Submodule.sub_starProjection_mem_orthogonal c)
  have hnorm : ‖x - c‖ ^ 2 = ‖px - pc‖ ^ 2 + ‖x - px‖ ^ 2 + ‖c - pc‖ ^ 2 -
      2 * ⟪x - px, c - pc⟫ := by
    have e1 := norm_add_sq_real (px - pc) ((x - px) - (c - pc))
    have e2 : ⟪px - pc, (x - px) - (c - pc)⟫ = 0 := by
      rw [inner_sub_right, horth1, horth2, sub_zero]
    have e3 := norm_sub_sq_real (x - px) (c - pc)
    rw [hdec, e1, e2, e3]; ring
  rw [hnorm]
  have : |2 * ⟪x - px, c - pc⟫| ≤ 2 * τ * ‖x - px‖ * ‖x - c‖ := by
    rw [abs_mul, abs_two]
    have h3 : τ * ‖x - px‖ * D ≤ τ * ‖x - px‖ * ‖x - c‖ :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    linarith
  calc _ = |2 * ⟪x - px, c - pc⟫| := by congr 1; ring
    _ ≤ _ := this

end CapCoreset
end

section
namespace CapCoreset

open Finset

noncomputable def clip (a t : ℝ) : ℝ := max (-a) (min a t)

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

lemma sum_choose_le (N q : ℕ) : ∑ k ∈ Iic q, N.choose k ≤ (2 * (N + 1)) ^ q := by
  calc ∑ k ∈ Iic q, N.choose k ≤ ∑ _k ∈ Iic q, (N + 1) ^ q :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k ≤ q := Finset.mem_Iic.mp hk
          calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
            _ ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
            _ ≤ (N + 1) ^ q := Nat.pow_le_pow_right (by omega) hk'
    _ = (q + 1) * (N + 1) ^ q := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]
    _ ≤ 2 ^ q * (N + 1) ^ q := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = (2 * (N + 1)) ^ q := (mul_pow _ _ _).symm

end PD83

section proj
variable {d : ℕ}

noncomputable def projPt (V : Submodule ℝ (Euc d)) (x : Euc d) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ V) ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim ((stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x)).ofLp
    ![‖x - V.starProjection x‖, 0])

noncomputable def projCtr (V : Submodule ℝ (Euc d)) (c : Euc d) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ V) ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim ((stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto c)).ofLp
    ![0, ‖c - V.starProjection c‖])

lemma dist_projPt_sq (V : Submodule ℝ (Euc d)) (x c : Euc d) :
    dist (projPt V x) (projCtr V c) ^ 2 = ‖V.starProjection x - V.starProjection c‖ ^ 2 +
      ‖x - V.starProjection x‖ ^ 2 + ‖c - V.starProjection c‖ ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [projPt, projCtr, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, sub_zero, zero_sub,
    neg_sq]
  have h1 : ∑ i, ((stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x) i -
      (stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto c) i) ^ 2 =
      ‖V.starProjection x - V.starProjection c‖ ^ 2 := by
    rw [← map_sub (V.starProjection), Submodule.starProjection_apply]
    have : ‖((V.orthogonalProjectionOnto (x - c) : V) : Euc d)‖ =
        ‖(stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto (x - c))‖ := by
      rw [LinearIsometryEquiv.norm_map]; rfl
    rw [this, EuclideanSpace.norm_sq_eq, map_sub, map_sub]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1]; ring

lemma finrank_genSub_le (V₀ : Submodule ℝ (Euc d)) (T : Finset (Euc d)) :
    Module.finrank ℝ (genSub V₀ T) ≤ Module.finrank ℝ V₀ + T.card :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (finrank_span_finset_le_card T) _)

lemma proj_family (S : Finset (Euc d)) (hS : S.Nonempty) (V₀ : Submodule ℝ (Euc d))
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∃ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      Real.log 𝓑.card ≤ (1 + τ⁻¹ ^ 2) * Real.log (2 * (S.card + 1)) +
        5 * (Real.log (S.card + 1) + (Module.finrank ℝ V₀ + τ⁻¹ ^ 2 + 4) * Real.log (2 / ρ)) ∧
      ∀ c : Euc d, ∃ be ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∃ T ⊆ S,
        (∃ y ∈ T, ∀ x ∈ S, ‖c - y‖ ≤ ‖c - x‖) ∧
        ∀ x ∈ S, 0 ≤ max u (be.1 x) + be.2 x - ‖x - c‖ ∧
          max u (be.1 x) + be.2 x - ‖x - c‖ ≤
            ρ * ‖x - c‖ + 5 * τ * ‖x - (genSub V₀ T).starProjection x‖ := by
  classical
  set m := S.card with hm
  set L : ℕ := ⌊1 + τ⁻¹ ^ 2⌋₊ with hL
  set 𝒯 : Finset (Finset (Euc d)) := (Iic L).biUnion fun j => S.powersetCard j with h𝒯def
  have h𝒯 : (𝒯.card : ℝ) ≤ (2 * (m + 1)) ^ L := by
    have : 𝒯.card ≤ ∑ j ∈ Iic L, m.choose j :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => (Finset.card_powersetCard j S).le)
    exact_mod_cast this.trans (PD83.sum_choose_le m L)
  choose 𝓑' h𝓑'0 h𝓑'log h𝓑' using fun T : Finset (Euc d) =>
    lemma_6_6_gen (S.image (projPt (genSub V₀ T))) hρ0 hρ
  set Bmax : ℝ := 5 * (Real.log (m + 1) + (Module.finrank ℝ V₀ + τ⁻¹ ^ 2 + 4) * Real.log (2 / ρ))
  have hlogρ : 0 ≤ Real.log (2 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  have hlogm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  have hlog2m : 0 ≤ Real.log (2 * ((m : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  have hL1 : (L : ℝ) ≤ 1 + τ⁻¹ ^ 2 := Nat.floor_le (by positivity)
  have hBT : ∀ T ∈ 𝒯, ((𝓑' T).card : ℝ) ≤ Real.exp Bmax := by
    intro T hT
    obtain ⟨j, hj, hTj⟩ := Finset.mem_biUnion.mp hT
    rw [Finset.mem_powersetCard] at hTj
    have hTc : (T.card : ℝ) ≤ 1 + τ⁻¹ ^ 2 := by
      rw [hTj.2]; exact (Nat.cast_le.mpr (Finset.mem_Iic.mp hj)).trans hL1
    have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (genSub V₀ T)) ⊕ Fin 2)) : ℕ) : ℝ) + 1 ≤
        Module.finrank ℝ V₀ + τ⁻¹ ^ 2 + 4 := by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have := finrank_genSub_le V₀ T
      have : (Module.finrank ℝ (genSub V₀ T) : ℝ) ≤ Module.finrank ℝ V₀ + T.card := by
        exact_mod_cast this
      push_cast; linarith
    have himg : ((S.image (projPt (genSub V₀ T))).card : ℝ) + 1 ≤ m + 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (Finset.card_image_le (s := S) (f := projPt (genSub V₀ T)))
      linarith
    have hb : Real.log (𝓑' T).card ≤ Bmax := by
      refine (h𝓑'log T).trans ?_
      have l1 : Real.log (((S.image (projPt (genSub V₀ T))).card : ℝ) + 1) ≤ Real.log (m + 1) :=
        Real.log_le_log (by positivity) himg
      have l2 := mul_le_mul_of_nonneg_right hdim hlogρ
      simp only [Bmax]; linarith
    rcases Nat.eq_zero_or_pos (𝓑' T).card with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp hb
  refine ⟨𝒯.biUnion fun T => (𝓑' T).image fun b' =>
    ((fun x => b' (projPt (genSub V₀ T) x)),
      fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖), ?_, ?_⟩
  · have hRHS : 0 ≤ (1 + τ⁻¹ ^ 2) * Real.log (2 * (m + 1)) + Bmax := by positivity
    rcases Nat.eq_zero_or_pos (𝒯.biUnion fun T => (𝓑' T).image fun b' =>
      ((fun x => b' (projPt (genSub V₀ T) x)),
        fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖)).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS
    have hc : ((𝒯.biUnion fun T => (𝓑' T).image fun b' =>
        ((fun x => b' (projPt (genSub V₀ T) x)),
          fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖)).card : ℝ) ≤
        𝒯.card * Real.exp Bmax := by
      calc _ ≤ ∑ T ∈ 𝒯, (((𝓑' T).image fun b' =>
            ((fun x => b' (projPt (genSub V₀ T) x)),
              fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ 𝒯, Real.exp Bmax := Finset.sum_le_sum fun T hT =>
            (Nat.cast_le.mpr Finset.card_image_le).trans (hBT T hT)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h𝒯pos : 0 < 𝒯.card := by
      obtain ⟨_, hz⟩ := Finset.card_pos.mp hpos
      obtain ⟨T, hT, -⟩ := Finset.mem_biUnion.mp hz
      exact Finset.card_pos.mpr ⟨T, hT⟩
    calc Real.log _ ≤ Real.log (𝒯.card * Real.exp Bmax) :=
          Real.log_le_log (by exact_mod_cast hpos) hc
      _ = Real.log 𝒯.card + Bmax := by
          rw [Real.log_mul (by exact_mod_cast h𝒯pos.ne') (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ L * Real.log (2 * (m + 1)) + Bmax := by
          have := Real.log_le_log (by exact_mod_cast h𝒯pos) h𝒯
          rw [Real.log_pow] at this; linarith
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hL1 hlog2m; linarith
  · intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => ‖c - y‖) hS
    obtain ⟨T, hTS, hyT, hTcard, hcross⟩ := projection_lemma S c y hyS V₀ hτ
    have hT𝒯 : T ∈ 𝒯 := Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_Iic.mpr (Nat.le_floor hTcard),
      Finset.mem_powersetCard.mpr ⟨hTS, rfl⟩⟩
    obtain ⟨b', hb', u, hu, hbu⟩ := h𝓑' T (projCtr (genSub V₀ T) c)
    refine ⟨_, Finset.mem_biUnion.mpr ⟨T, hT𝒯, Finset.mem_image_of_mem _ hb'⟩, u, hu, T, hTS,
      ⟨y, hyT, fun x hx => hy x hx⟩, fun x hx => ?_⟩
    obtain ⟨l1, l2⟩ := hbu (projPt (genSub V₀ T) x) (Finset.mem_image_of_mem _ hx)
    have hD : ‖c - y‖ ≤ ‖x - c‖ := by rw [norm_sub_rev x c]; exact hy x hx
    have hpd := projected_distance_sq (genSub V₀ T) x c (hcross x hx) hD hτ.le
    rw [← dist_projPt_sq] at hpd
    set n := ‖x - c‖
    set pp := ‖x - (genSub V₀ T).starProjection x‖
    set dV := dist (projPt (genSub V₀ T) x) (projCtr (genSub V₀ T) c)
    have hn0 : 0 ≤ n := norm_nonneg _
    have hp0 : 0 ≤ pp := norm_nonneg _
    have hd0 : 0 ≤ dV := dist_nonneg
    obtain ⟨k1, k2⟩ := abs_le.mp hpd
    have hτp : 0 ≤ 2 * τ * pp := by positivity
    have hup : dV ≤ n + 2 * τ * pp := by
      by_contra h; push Not at h
      have : (n + 2 * τ * pp) * (n + 2 * τ * pp) < dV * dV := mul_self_lt_mul_self (by positivity) h
      nlinarith
    have hlo : n ≤ dV + 2 * τ * pp := by
      by_contra h; push Not at h
      have : (dV + 2 * τ * pp) * (dV + 2 * τ * pp) < n * n := mul_self_lt_mul_self (by positivity) h
      nlinarith
    show 0 ≤ max u (b' (projPt (genSub V₀ T) x)) + 2 * τ * pp - n ∧
      max u (b' (projPt (genSub V₀ T) x)) + 2 * τ * pp - n ≤ ρ * n + 5 * τ * pp
    constructor
    · linarith
    · have a1 : (1 + ρ) * dV ≤ (1 + ρ) * (n + 2 * τ * pp) :=
        mul_le_mul_of_nonneg_left hup (by linarith)
      have a2 : 0 ≤ τ * pp := by positivity
      nlinarith

end proj

open Classical in

lemma affine_patterns_card {ιp : Type*} [Fintype ιp] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → (ιp → ℝ) →ᵃ[ℝ] ℝ) :
    ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤
      (2 * (Fintype.card ι + 1)) ^ (Fintype.card ιp + 1) := by
  classical
  set 𝒜 : Finset (Finset ι) :=
    (univ : Finset (Finset ι)).filter fun A => ∃ θ, A = univ.filter (fun i => 0 ≤ F i θ) with h𝒜
  have hinj : ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤ 𝒜.card := by
    refine Finset.card_le_card_of_injOn (fun β => univ.filter (fun i => β i = true)) ?_ ?_
    · intro β hβ
      obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hβ).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, θ, ?_⟩
      ext i; simp [hθ i]
    · intro β _ β' _ h
      funext i
      have := congrArg (fun A : Finset ι => i ∈ A) h
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
      cases hb : β i <;> cases hb' : β' i <;> simp_all
  have hdim : Module.finrank ℝ (Module.Dual ℝ (ιp → ℝ) × ℝ) = Fintype.card ιp + 1 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have hvc : 𝒜.vcDim ≤ Fintype.card ιp + 1 := by
    refine Finset.sup_le fun t ht => ?_
    have hsh := Finset.mem_shatterer.mp ht
    by_contra hlt
    push Not at hlt
    let v : t → Module.Dual ℝ (ιp → ℝ) × ℝ := fun i => ((F i).linear, F i 0)
    have hnli : ¬ LinearIndependent ℝ v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [hdim, Fintype.card_coe] at this
      omega
    obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.mp hnli
    obtain ⟨c, hc, i0, hci0⟩ : ∃ c : t → ℝ, ∑ i, c i • v i = 0 ∧ ∃ i0, 0 < c i0 := by
      rcases lt_or_gt_of_ne hi1 with h | h
      · refine ⟨-g, ?_, i1, by simp [h]⟩
        have e : ∑ i, (-g) i • v i = (-1 : ℝ) • ∑ i, g i • v i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]; congr 1; simp
        rw [e, hg, smul_zero]
      · exact ⟨g, hg, i1, h⟩
    set t' : Finset ι := t.filter fun i => ∃ h : i ∈ t, c ⟨i, h⟩ < 0
    obtain ⟨u, hu, htu⟩ := hsh (show t' ⊆ t from Finset.filter_subset _ _)
    obtain ⟨θ, rfl⟩ := (Finset.mem_filter.mp hu).2
    have key : ∀ i : t, (0 ≤ F i θ ↔ c i < 0) := by
      intro i
      have h1 := congrArg (fun A : Finset ι => (i : ι) ∈ A) htu
      simp only [t', mem_inter, mem_filter, mem_univ, true_and, eq_iff_iff] at h1
      constructor
      · intro h; obtain ⟨-, _, h'⟩ := h1.mp ⟨i.2, h⟩; exact h'
      · intro h; exact (h1.mpr ⟨i.2, i.2, h⟩).2
    have hnp : ∀ i : t, c i * F i θ ≤ 0 := by
      intro i
      rcases lt_trichotomy (c i) 0 with h | h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le ((key i).mpr h)
      · simp [h]
      · have : F i θ < 0 := by
          by_contra h'; push Not at h'; have := (key i).mp h'; linarith
        exact (mul_neg_of_pos_of_neg h this).le
    have hneg0 : c i0 * F i0 θ < 0 := by
      have : F i0 θ < 0 := by
        by_contra h'; push Not at h'; have := (key i0).mp h'; linarith
      exact mul_neg_of_pos_of_neg hci0 this
    have hsum : ∑ i, c i * F i θ = 0 := by
      have h1 := congrArg (fun w : Module.Dual ℝ (ιp → ℝ) × ℝ => w.1 θ + w.2) hc
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        LinearMap.zero_apply, add_zero, v] at h1
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : F i θ = (F i).linear θ + F i 0 := by
        simpa using congrFun (AffineMap.decomp (F i)) θ
      rw [e]; ring
    have := Finset.single_le_sum (f := fun i => -(c i * F i θ)) (fun i _ => by
      have := hnp i; show 0 ≤ -(c i * F i θ); linarith) (mem_univ i0)
    simp only [Finset.sum_neg_distrib, hsum, neg_zero] at this
    linarith
  calc _ ≤ 𝒜.card := hinj
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card ι).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic (Fintype.card ιp + 1), (Fintype.card ι).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ _ := PD83.sum_choose_le _ _

lemma euc_norm_sq {J : Type*} [Fintype J] (x : EuclideanSpace ℝ J) : ‖x‖ ^ 2 = ∑ s, x s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma grid_net (D : ℕ) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin D)), (G.card : ℝ) ≤ (2 * R * (D + 1) / α + 3) ^ D ∧
      ∀ y : EuclideanSpace ℝ (Fin D), ‖y‖ ≤ R → ∃ u ∈ G, ‖y - u‖ ≤ α := by
  classical
  set δ : ℝ := α / (D + 1) with hδ
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hα hD1
  set n : ℕ := ⌈R / δ⌉₊ with hn
  let pt : (Fin D → Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin D) :=
    fun j => WithLp.toLp 2 (fun i => δ * (((j i : ℕ) : ℝ) - n))
  refine ⟨(univ : Finset (Fin D → Fin (2 * n + 1))).image pt, ?_, ?_⟩
  · have h1 : (((univ : Finset (Fin D → Fin (2 * n + 1))).image pt).card : ℝ) ≤
        ((2 * n + 1 : ℕ) : ℝ) ^ D := by
      have := Finset.card_image_le (s := (univ : Finset (Fin D → Fin (2 * n + 1)))) (f := pt)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ D)
    have hc : (n : ℝ) < R / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hR hδ0.le)
    have e : R / δ = R * (D + 1) / α := by rw [hδ]; field_simp
    push_cast
    rw [e] at hc
    have : 2 * R * (D + 1) / α = 2 * (R * (D + 1) / α) := by ring
    linarith
  · intro y hy
    have hyi : ∀ i, |y i| ≤ R := by
      intro i
      have h1 : y i ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [euc_norm_sq]
        exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      have h2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      exact abs_le_of_sq_le_sq' (h1.trans h2) hR |> fun h => abs_le.mpr h
    have hRn : R / δ ≤ n := Nat.le_ceil _
    have hfl : ∀ i, -(n : ℤ) ≤ ⌊y i / δ⌋ ∧ ⌊y i / δ⌋ ≤ n := by
      intro i
      have hb := abs_le.mp (hyi i)
      have h1 : -(R / δ) ≤ y i / δ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hb.1 hδ0.le
      have h2 : y i / δ ≤ R / δ := div_le_div_of_nonneg_right hb.2 hδ0.le
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · have := Int.floor_le (y i / δ)
        have : (⌊y i / δ⌋ : ℝ) ≤ n := by linarith
        exact_mod_cast this
    let j : Fin D → Fin (2 * n + 1) := fun i =>
      ⟨(⌊y i / δ⌋ + n).toNat, by have := hfl i; omega⟩
    refine ⟨pt j, Finset.mem_image_of_mem _ (mem_univ _), ?_⟩
    have hpt : ∀ i, (pt j) i = δ * ⌊y i / δ⌋ := by
      intro i
      show δ * ((((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) - n) = _
      have h0 : 0 ≤ ⌊y i / δ⌋ + n := by have := hfl i; omega
      have : (((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) = ((⌊y i / δ⌋ + n : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [this]; push_cast; ring
    have herr : ∀ i, (y i - (pt j) i) ^ 2 ≤ δ ^ 2 := by
      intro i
      rw [hpt]
      have h1 := Int.floor_le (y i / δ)
      have h2 := Int.lt_floor_add_one (y i / δ)
      have e1 : y i = δ * (y i / δ) := by field_simp
      have a1 : 0 ≤ y i - δ * ⌊y i / δ⌋ := by
        have := mul_le_mul_of_nonneg_left h1 hδ0.le; linarith
      have a2 : y i - δ * ⌊y i / δ⌋ ≤ δ := by
        have := mul_le_mul_of_nonneg_left h2.le hδ0.le; nlinarith
      exact pow_le_pow_left₀ a1 a2 2
    have hsq : ‖y - pt j‖ ^ 2 ≤ α ^ 2 := by
      rw [euc_norm_sq]
      calc ∑ s, (y - pt j) s ^ 2 ≤ ∑ _s : Fin D, δ ^ 2 :=
            Finset.sum_le_sum fun s _ => by simpa using herr s
        _ = D * δ ^ 2 := by simp
        _ ≤ α ^ 2 := by
          rw [hδ, div_pow]
          have : (D : ℝ) ≤ (D + 1) ^ 2 := by nlinarith
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg α]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hα.le two_ne_zero).mp hsq

lemma subspace_net {J : Type*} [Fintype J] (V : Submodule ℝ (J → ℝ)) {D : ℕ}
    (hD : Module.finrank ℝ V ≤ D) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ), (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ D ∧
      ∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 := by
  classical
  let e : (J → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ J := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm
  have he : ∀ x, ‖e x‖ ^ 2 = ∑ s, x s ^ 2 := fun x => by rw [euc_norm_sq]; rfl
  let V' : Submodule ℝ (EuclideanSpace ℝ J) := V.map (e : (J → ℝ) →ₗ[ℝ] _)
  have hD' : Module.finrank ℝ V' = Module.finrank ℝ V := LinearEquiv.finrank_map_eq e V
  let b := stdOrthonormalBasis ℝ V'
  obtain ⟨G, hG, hGnet⟩ := grid_net (Module.finrank ℝ V') hR hα
  refine ⟨G.image (fun y => e.symm ((b.repr.symm y : V') : EuclideanSpace ℝ J)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hG.trans ?_)
    have hVN : Module.finrank ℝ V ≤ Fintype.card J := by
      have := Submodule.finrank_le V; rwa [Module.finrank_fintype_fun_eq_card] at this
    have hb1 : (1 : ℝ) ≤ 2 * R * (Fintype.card J + 1) / α + 3 := by
      have : 0 ≤ 2 * R * (Fintype.card J + 1) / α := by positivity
      linarith
    calc (2 * R * (Module.finrank ℝ V' + 1) / α + 3) ^ Module.finrank ℝ V'
        ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ Module.finrank ℝ V' := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : (Module.finrank ℝ V' : ℝ) ≤ Fintype.card J := by rw [hD']; exact_mod_cast hVN
          have : 2 * R * (Module.finrank ℝ V' + 1) ≤ 2 * R * (Fintype.card J + 1) := by
            have := mul_le_mul_of_nonneg_left (show (Module.finrank ℝ V' : ℝ) + 1 ≤ Fintype.card J + 1 by
              linarith) (show 0 ≤ 2 * R by linarith)
            linarith
          have := div_le_div_of_nonneg_right this hα.le
          linarith
      _ ≤ _ := pow_le_pow_right₀ hb1 (by rw [hD']; exact hD)
  · intro v hv hvR
    let w : V' := ⟨e v, Submodule.mem_map_of_mem hv⟩
    have hw : ‖b.repr w‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]
      have h1 : ‖w‖ ^ 2 ≤ R ^ 2 := by
        show ‖e v‖ ^ 2 ≤ R ^ 2
        rw [he]; exact hvR
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp h1
    obtain ⟨u, hu, hyu⟩ := hGnet _ hw
    refine ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩
    have h2 : ∑ s, (v s - (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) s) ^ 2 =
        ‖b.repr w - u‖ ^ 2 := by
      have : ‖b.repr w - u‖ = ‖w - b.repr.symm u‖ := by
        rw [← LinearIsometryEquiv.norm_map b.repr.symm, map_sub,
          LinearIsometryEquiv.symm_apply_apply]
      have h3 : ‖w - b.repr.symm u‖ =
          ‖e v - ((b.repr.symm u : V') : EuclideanSpace ℝ J)‖ := rfl
      have hz : ((b.repr.symm u : V') : EuclideanSpace ℝ J) =
          e (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) :=
        (e.apply_symm_apply _).symm
      rw [this, h3, hz, ← map_sub, he]
      rfl
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) hyu 2

lemma affine_cone_sub {ιp J : Type*} [Fintype ιp] [Fintype J] (W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ)) :
    Module.finrank ℝ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} :
      Submodule ℝ (J → ℝ)) ≤ Fintype.card ιp + 1 ∧
    ∀ (θ : ιp → ℝ) (lam : ℝ), lam • W θ ∈
      (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)) := by
  constructor
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
    · have := LinearMap.finrank_range_le W.linear
      rwa [Module.finrank_fintype_fun_eq_card] at this
    · exact (finrank_span_le_card ({W 0} : Set (J → ℝ))).trans (by simp)
  · intro θ lam
    have e : W θ = W.linear θ + W 0 := by simpa using congrFun (AffineMap.decomp W) θ
    rw [e, smul_add, ← map_smul]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

lemma piecewise_net {ιp J : Type*} [Fintype ιp] [Fintype J] (w : (ιp → ℝ) → (J → ℝ))
    (𝒦 : Finset ((ιp → ℝ) →ᵃ[ℝ] (J → ℝ))) (h𝒦 : ∀ θ, ∃ W ∈ 𝒦, w θ = W θ)
    {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ), v = lam • w θ} α 𝒩 ∧
      (𝒩.card : ℝ) ≤ 𝒦.card * (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by
  classical
  have hW : ∀ W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ), ∃ 𝒩 : Finset (J → ℝ),
      (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) ∧
      ∀ v ∈ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)),
        ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 :=
    fun W => subspace_net _ (affine_cone_sub W).1 hR hα
  choose net hnet using hW
  refine ⟨𝒦.biUnion net, ?_, ?_⟩
  · rintro v ⟨hvR, θ, lam, rfl⟩
    obtain ⟨W, hW𝒦, hWθ⟩ := h𝒦 θ
    obtain ⟨u, hu, hd⟩ := (hnet W).2 _ (hWθ ▸ (affine_cone_sub W).2 θ lam) hvR
    exact ⟨u, Finset.mem_biUnion.mpr ⟨W, hW𝒦, hu⟩, hd⟩
  · calc ((𝒦.biUnion net).card : ℝ) ≤ ∑ W ∈ 𝒦, ((net W).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ 𝒦, (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) :=
          Finset.sum_le_sum fun W _ => (hnet W).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def sgnOf (b1 b2 : Bool) : SignType := if b1 then (if b2 then 0 else 1) else -1

lemma sign_eq_sgnOf (t : ℝ) : SignType.sign t = sgnOf (decide (0 ≤ t)) (decide (0 ≤ -t)) := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : ¬ 0 ≤ t := not_le.mpr h
    simp [sgnOf, h1, sign_neg h]
  · simp [sgnOf, h]
  · have h2 : ¬ 0 ≤ -t := by linarith
    simp [sgnOf, h.le, h2, sign_pos h]

lemma clip_eq_cases (a t : ℝ) :
    clip a t = if 0 ≤ t - a then max (-a) a else if 0 ≤ t + a then t else -a := by
  unfold clip
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma bound_65 {p M K N H : ℕ} {R α : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (n : ℕ)
    (hn : (n : ℝ) ≤ (2 * (2 * H + 1)) ^ (p + 1) * (2 * (2 * N + 1)) ^ (p + 1) *
      (2 * R * (N + 1) / α + 3) ^ (p + 1)) :
    Real.log n ≤ 9 * (p + 1) * Real.log ((H + M + N + 2) * (K + 1) * (1 + R / α)) := by
  set X : ℝ := H + M + N + 2
  set Q : ℝ := X * (K + 1) * (1 + R / α) with hQ
  have hRα : 0 ≤ R / α := div_nonneg hR hα.le
  have hYZ : 1 ≤ ((K : ℝ) + 1) * (1 + R / α) := by
    have : (1 : ℝ) ≤ K + 1 := by have := (K.cast_nonneg : (0 : ℝ) ≤ K); linarith
    nlinarith
  have hXQ : X ≤ Q := by
    rw [hQ, mul_assoc]; have : 0 ≤ X := by positivity
    nlinarith
  have hX2 : 2 ≤ X := by
    have : (0 : ℝ) ≤ H + M + N := by positivity
    simp only [X]; linarith
  have hQ2 : 2 ≤ Q := hX2.trans hXQ
  have hH : (H : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ M + N := by positivity
    simp only [X]; linarith
  have hN : (N : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ H + M := by positivity
    simp only [X]; linarith
  have h1 : 2 * (2 * (H : ℝ) + 1) ≤ 4 * Q := by linarith
  have h2 : 2 * (2 * (N : ℝ) + 1) ≤ 4 * Q := by linarith
  have h3 : 2 * R * (N + 1) / α + 3 ≤ 4 * Q := by
    have e : 2 * R * (N + 1) / α = 2 * (N + 1) * (R / α) := by ring
    have a1 : (N + 1 : ℝ) * (1 + R / α) ≤ X * ((K + 1) * (1 + R / α)) :=
      mul_le_mul hN (by have : (0 : ℝ) ≤ K := K.cast_nonneg; nlinarith) (by linarith) (by positivity)
    have a2 : 0 ≤ (N : ℝ) * (R / α) := by positivity
    rw [e, hQ, mul_assoc]; nlinarith
  have hc : (n : ℝ) ≤ (4 * Q) ^ (3 * (p + 1)) := by
    have b1 : (0 : ℝ) ≤ 2 * (2 * H + 1) := by positivity
    have b2 : (0 : ℝ) ≤ 2 * (2 * N + 1) := by positivity
    have b3 : (0 : ℝ) ≤ 2 * R * (N + 1) / α + 3 := by positivity
    calc (n : ℝ) ≤ _ := hn
      _ = (2 * (2 * H + 1) * (2 * (2 * N + 1)) * (2 * R * (N + 1) / α + 3)) ^ (p + 1) := by
          rw [mul_pow (2 * (2 * (H : ℝ) + 1) * (2 * (2 * N + 1))), mul_pow (2 * (2 * (H : ℝ) + 1))]
      _ ≤ (4 * Q * (4 * Q) * (4 * Q)) ^ (p + 1) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul (mul_le_mul h1 h2 b2 (by linarith)) h3 b3 (by positivity)) _
      _ = (4 * Q) ^ (3 * (p + 1)) := by rw [pow_mul]; ring
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log Q := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_log (by norm_num) hQ2
    linarith
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · have := Real.log_le_log (by exact_mod_cast hpos) hc
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
    push_cast at this
    nlinarith

theorem lemma_6_5_gen {ιp ιM ιK ιH J : Type*} [Fintype ιp] [Fintype ιM] [Fintype ιK]
    [Fintype ιH] [Fintype J]
    (g : ιM → ιK → (ιp → ℝ) →ᵃ[ℝ] ℝ) (tests : ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ)
    (sel : (ιH → SignType) → ιM → ιK) (Λ : (ιM → ℝ) →ₗ[ℝ] (J → ℝ))
    (cap : Option (J → ℝ)) (R α : ℝ) (hα : 0 < α) (hR : 0 ≤ R) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ),
          v = lam • (fun s => match cap with
            | none => Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x) θ) s
            | some a => clip (a s) (Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x)
                θ) s))} α 𝒩 ∧
      Real.log 𝒩.card ≤ 9 * (Fintype.card ιp + 1) * Real.log ((Fintype.card ιH +
        Fintype.card ιM + Fintype.card J + 2) * (Fintype.card ιK + 1) * (1 + R / α)) := by
  classical
  let F1 : Bool × ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun bh =>
    if bh.1 then tests bh.2 else -tests bh.2
  let P1 := (univ : Finset (Bool × ιH → Bool)).filter
    (fun β : Bool × ιH → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F1 i θ))
  have hP1 : (P1.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
    have := affine_patterns_card F1
    have hc : Fintype.card (Bool × ιH) = 2 * Fintype.card ιH := by simp [Fintype.card_prod]
    rw [hc] at this
    exact_mod_cast this
  let β1 : (ιp → ℝ) → (Bool × ιH → Bool) := fun θ i => decide (0 ≤ F1 i θ)
  have hβ1 : ∀ θ, β1 θ ∈ P1 := fun θ =>
    Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩
  let σOf : (Bool × ιH → Bool) → ιH → SignType := fun β h =>
    sgnOf (β (true, h)) (β (false, h))
  have hσ : ∀ θ, σOf (β1 θ) = fun h => SignType.sign (tests h θ) := by
    intro θ; funext h
    simp [σOf, β1, F1, sign_eq_sgnOf]
  let ψ : (ιH → SignType) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) := fun σ =>
    (Λ.toAffineMap).comp (AffineMap.pi fun x => g x (sel σ x))
  have hψ : ∀ σ θ, ψ σ θ = Λ (fun x => g x (sel σ x) θ) := fun _ _ => rfl
  have hA2 : (1 : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) :=
    one_le_pow₀ (by have := ((Fintype.card J).cast_nonneg : (0 : ℝ) ≤ Fintype.card J); linarith)
  have hA3 : (0 : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by positivity
  cases cap with
  | none =>
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ => ψ (σOf (β1 θ)) θ)
      (P1.image fun β => ψ (σOf β)) (fun θ => ⟨_, Finset.mem_image_of_mem _ (hβ1 θ), rfl⟩) hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have : ((P1.image fun β => ψ (σOf β)).card : ℝ) ≤ P1.card := by
        exact_mod_cast Finset.card_image_le
      have h0 : (0 : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (this.trans hP1) hA3
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 hA2) hA3
      linarith
  | some a =>
    let coord : J → (J → ℝ) →ᵃ[ℝ] ℝ := fun s => (LinearMap.proj s).toAffineMap
    let F2 : (ιH → SignType) → Bool × J → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun σ bs =>
      if bs.1 then (coord bs.2).comp (ψ σ) - AffineMap.const ℝ (ιp → ℝ) (a bs.2)
      else (coord bs.2).comp (ψ σ) + AffineMap.const ℝ (ιp → ℝ) (a bs.2)
    let P2 := fun σ => (univ : Finset (Bool × J → Bool)).filter
      (fun β : Bool × J → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F2 σ i θ))
    have hP2 : ∀ σ, ((P2 σ).card : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
      intro σ
      have := affine_patterns_card (F2 σ)
      have hc : Fintype.card (Bool × J) = 2 * Fintype.card J := by simp [Fintype.card_prod]
      rw [hc] at this
      exact_mod_cast this
    let Wc : (ιH → SignType) → (Bool × J → Bool) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) :=
      fun σ β => AffineMap.pi fun s =>
        if β (true, s) then AffineMap.const ℝ (ιp → ℝ) (max (-a s) (a s))
        else if β (false, s) then (coord s).comp (ψ σ)
        else AffineMap.const ℝ (ιp → ℝ) (-a s)
    let 𝒦 := P1.biUnion fun β => (P2 (σOf β)).image (Wc (σOf β))
    have h𝒦 : ∀ θ, ∃ W ∈ 𝒦, (fun s => clip (a s) (ψ (σOf (β1 θ)) θ s)) = W θ := by
      intro θ
      set σ := σOf (β1 θ)
      let β2 : Bool × J → Bool := fun i => decide (0 ≤ F2 σ i θ)
      refine ⟨Wc σ β2, Finset.mem_biUnion.mpr ⟨β1 θ, hβ1 θ, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩)⟩, ?_⟩
      funext s
      rw [clip_eq_cases]
      simp [Wc, β2, F2, coord]
      split_ifs <;> rfl
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ s => clip (a s) (ψ (σOf (β1 θ)) θ s))
      𝒦 h𝒦 hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have hK : (𝒦.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
        calc (𝒦.card : ℝ) ≤ ∑ β ∈ P1, (((P2 (σOf β)).image (Wc (σOf β))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _β ∈ P1, ((2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) : ℝ) := Finset.sum_le_sum fun β _ =>
              (Nat.cast_le.mpr Finset.card_image_le).trans (hP2 _)
          _ = P1.card * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hP1 (by positivity)
      exact mul_le_mul_of_nonneg_right hK hA3

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

lemma sum_pair_wsum (T : ℝ) (ω : A.Ω T) (f : X → ℝ) :
    ∑ s, wsum (A.pair T ω s) f = wsum (A.sample T ω) f - wsum A.retained f := by
  rw [sample, wsum_add, wsum_finset_sum, Fintype.sum_sigma]
  simp only [pair, clusterSample, wsum_smul, wsum_finset_sum, Finset.mul_sum]
  ring

lemma pair_balanced (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    IsBalancedPair (A.part s.1) (A.rz s.1) (A.Φ s.1 / mass (A.part s.1))
      (A.B s.1 (ω s.1 s.2)) :=
  (A.selected_spec s.1).2.1 _

lemma pair_nonneg (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : IsNonneg (A.pair T ω s) := fun x => by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (mass_nonneg (A.nonneg _)) (Nat.cast_nonneg _))
    ((A.pair_balanced T ω s).nonneg x)

lemma pair_cost (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    wsum (A.pair T ω s) (fun x => dist x (A.center s.1) ^ z) = A.Φ s.1 / A.m T s.1 := by
  rw [pair, wsum_smul]
  change mass (A.part s.1) / A.m T s.1 * wsum _ (A.rz s.1) = _
  rw [(A.pair_balanced T ω s).cost_eq]
  have := A.mass_pos s.1
  field_simp

lemma pair_support (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support ⊆ (A.part s.1).support :=
  (Finsupp.support_smul).trans (A.pair_balanced T ω s).supp_sub

lemma m_pos (T : ℝ) (s : A.Pairs T) : 0 < (A.m T s.1 : ℝ) := by
  have := s.2.pos; exact_mod_cast this

lemma cost_div_m_le (T : ℝ) (hT : 0 < T) (j : Fin A.κ) (hm : 0 < (A.m T j : ℝ)) :
    A.Φ j / A.m T j ≤ A.Φtot / T := by
  have hΦ := A.Φ_pos j
  have hΦt := A.Φtot_pos_of j
  have hle : T * A.Φ j / A.Φtot ≤ A.m T j := Nat.le_ceil _
  rw [div_le_div_iff₀ hm hT]
  rw [div_le_iff₀ hΦt] at hle
  nlinarith

lemma sum_cost_div_m_le (T : ℝ) : ∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (A.m T j) with h | h
  · rw [h]; simp; exact (A.Φ_pos j).le
  · have : (0 : ℝ) < A.m T j := by exact_mod_cast h
    rw [mul_div_cancel₀ _ this.ne']

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma pair_support_card (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support.card ≤ 2 :=
  (Finset.card_le_card Finsupp.support_smul).trans (A.pair_balanced T ω s).card_le

lemma card_pairs_le (T : ℝ) (hT : 0 ≤ T) : (Fintype.card (A.Pairs T) : ℝ) ≤ T + k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  push_cast
  rcases Nat.eq_zero_or_pos A.κ with h0 | hpos
  · have : IsEmpty (Fin A.κ) := by rw [h0]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hΦt := A.Φtot_pos_of ⟨0, hpos⟩
    have h1 : ∀ j, (A.m T j : ℝ) ≤ T * A.Φ j / A.Φtot + 1 := fun j =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT (A.Φ_pos j).le) hΦt.le)).le
    calc ∑ j, (A.m T j : ℝ) ≤ ∑ j, (T * A.Φ j / A.Φtot + 1) := Finset.sum_le_sum fun j _ => h1 j
      _ = T + A.κ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
          have : ∑ j, A.Φ j = A.Φtot := rfl
          rw [this, mul_div_assoc, div_self hΦt.ne', mul_one]
          simp
      _ ≤ T + k := by
          have : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
          linarith

noncomputable def pairPts (T : ℝ) (ω ω' : A.Ω T) : Finset X := by
  classical exact univ.biUnion fun s : A.Pairs T => (A.pair T ω s).support ∪ (A.pair T ω' s).support

lemma mem_pairPts (T : ℝ) (ω ω' : A.Ω T) (x : X)
    (hx : ∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) :
    x ∈ A.pairPts T ω ω' := by
  classical
  obtain ⟨s, hs⟩ := hx
  unfold pairPts
  exact Finset.mem_biUnion.mpr ⟨s, mem_univ _, Finset.mem_union.mpr hs⟩

lemma pairPts_card (T : ℝ) (ω ω' : A.Ω T) (hT : 0 ≤ T) :
    ((A.pairPts T ω ω').card : ℝ) ≤ 4 * (T + k) := by
  classical
  have h1 : (A.pairPts T ω ω').card ≤ ∑ s : A.Pairs T,
      ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card := by
    unfold pairPts; exact Finset.card_biUnion_le
  have h2 : ∀ s : A.Pairs T, ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card ≤ 4 :=
    fun s => (Finset.card_union_le _ _).trans (by
      have := A.pair_support_card T ω s; have := A.pair_support_card T ω' s; omega)
  have h3 : (A.pairPts T ω ω').card ≤ 4 * Fintype.card (A.Pairs T) := by
    refine h1.trans ?_
    calc _ ≤ ∑ _s : A.Pairs T, 4 := Finset.sum_le_sum fun s _ => h2 s
      _ = 4 * Fintype.card (A.Pairs T) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h4 := A.card_pairs_le T hT
  have : ((A.pairPts T ω ω').card : ℝ) ≤ 4 * Fintype.card (A.Pairs T) := by exact_mod_cast h3
  linarith
end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

lemma sign_ne_neg_one {t : ℝ} : SignType.sign t ≠ -1 ↔ 0 ≤ t := by
  rw [Ne, sign_eq_neg_one_iff, not_lt]

end L72

lemma RefClustering.exists_of_mem_pairPts {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (T : ℝ) (ω ω' : A.Ω T) {x : X}
    (hx : x ∈ A.pairPts T ω ω') :
    ∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support := by
  classical
  unfold RefClustering.pairPts at hx
  obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp hx
  exact ⟨s, Finset.mem_union.mp hs⟩

lemma wsum_sq_le_of_pointwise {X : Type*} {W : WSet X} (hW : IsNonneg W) {h ρ q : X → ℝ}
    (h0 : ∀ x ∈ W.support, 0 ≤ h x) (hρ : ∀ x ∈ W.support, 0 ≤ ρ x)
    (hq : ∀ x ∈ W.support, 0 ≤ q x) (hhq : ∀ x ∈ W.support, h x ^ 2 ≤ ρ x * q x) :
    wsum W h ^ 2 ≤ wsum W ρ * wsum W q := by
  have key : wsum W h ≤ ∑ x ∈ W.support, Real.sqrt (W x * ρ x) * Real.sqrt (W x * q x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Real.sqrt_mul (mul_nonneg (hW x) (hρ x hx)), Real.le_sqrt
      (mul_nonneg (hW x) (h0 x hx)) (mul_nonneg (mul_nonneg (hW x) (hρ x hx))
        (mul_nonneg (hW x) (hq x hx)))]
    have := mul_le_mul_of_nonneg_left (hhq x hx) (sq_nonneg (W x))
    nlinarith
  have h0' : 0 ≤ wsum W h := wsum_nonneg hW h0
  calc wsum W h ^ 2 ≤ (∑ x ∈ W.support, Real.sqrt (W x * ρ x) * Real.sqrt (W x * q x)) ^ 2 :=
        pow_le_pow_left₀ h0' key 2
    _ ≤ (∑ x ∈ W.support, Real.sqrt (W x * ρ x) ^ 2) *
          ∑ x ∈ W.support, Real.sqrt (W x * q x) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = wsum W ρ * wsum W q := by
        unfold wsum
        congr 1 <;> refine Finset.sum_congr rfl fun x hx => Real.sq_sqrt ?_
        · exact mul_nonneg (hW x) (hρ x hx)
        · exact mul_nonneg (hW x) (hq x hx)

lemma pow_est_bound (m : ℕ) {r D d dh η γ : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hη0 : 0 < η) (hη : η < 1 / 2) (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (htri : d ≤ r + D)
    (hnear : η ^ (m + 2) * D ^ (m + 2) ≤ r ^ (m + 2)) (h1 : 0 ≤ dh - d)
    (h2 : dh - d ≤ γ * r + η * γ * d) :
    0 ≤ dh ^ (m + 2) - d ^ (m + 2) ∧
      η ^ m * (dh ^ (m + 2) - d ^ (m + 2)) ^ 2 ≤
        9 * ((m : ℝ) + 2) ^ 2 * 3 ^ m * 4 ^ (m + 2) * γ ^ 2 * r ^ (m + 2) *
          (r ^ (m + 2) + d ^ (m + 2)) := by
  have hdh : d ≤ dh := by linarith
  have hdh0 : 0 ≤ dh := by linarith
  refine ⟨sub_nonneg.2 (pow_le_pow_left₀ hd hdh _), ?_⟩
  have hηD : η * D ≤ r := by
    rw [← mul_pow] at hnear
    exact (pow_le_pow_iff_left₀ (by positivity) hr (by omega)).mp hnear
  have hηd : η * d ≤ 2 * r := by nlinarith
  have he : dh - d ≤ 3 * γ * r := by nlinarith
  have hdh2 : dh ≤ d + 2 * r := by nlinarith
  have key := abs_pow_sub_pow_le dh d (m + 2)
  rw [abs_of_nonneg hdh0, abs_of_nonneg hd, max_eq_left hdh, abs_of_nonneg h1,
    show m + 2 - 1 = m + 1 by omega] at key
  rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hd hdh _))] at key
  set s := d + 2 * r with hs
  have hs0 : 0 ≤ s := by positivity
  have hz : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring

  have hb : dh ^ (m + 2) - d ^ (m + 2) ≤ 3 * γ * r * ((m : ℝ) + 2) * s ^ (m + 1) := by
    calc dh ^ (m + 2) - d ^ (m + 2) ≤ (dh - d) * ((m + 2 : ℕ) : ℝ) * dh ^ (m + 1) := key
      _ ≤ (3 * γ * r) * ((m + 2 : ℕ) : ℝ) * s ^ (m + 1) := by gcongr
      _ = _ := by rw [hcast]
  have hb0 : 0 ≤ dh ^ (m + 2) - d ^ (m + 2) := sub_nonneg.2 (pow_le_pow_left₀ hd hdh _)
  have hsq : (dh ^ (m + 2) - d ^ (m + 2)) ^ 2 ≤
      9 * ((m : ℝ) + 2) ^ 2 * γ ^ 2 * r ^ 2 * (s ^ m * s ^ (m + 2)) := by
    calc (dh ^ (m + 2) - d ^ (m + 2)) ^ 2 ≤ (3 * γ * r * ((m : ℝ) + 2) * s ^ (m + 1)) ^ 2 :=
          pow_le_pow_left₀ hb0 hb 2
      _ = _ := by ring

  have hηs : η * s ≤ 3 * r := by simp only [hs]; nlinarith
  have hsm : η ^ m * s ^ m ≤ 3 ^ m * r ^ m := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hηs m

  have hsz : s ^ (m + 2) ≤ 4 ^ (m + 2) * (r ^ (m + 2) + d ^ (m + 2)) := by
    calc s ^ (m + 2) ≤ 2 ^ (m + 2) * (d ^ (m + 2) + (2 * r) ^ (m + 2)) :=
          add_pow_le_two_pow hd (by positivity) _
      _ = 2 ^ (m + 2) * d ^ (m + 2) + 4 ^ (m + 2) * r ^ (m + 2) := by
          rw [mul_pow, mul_add, ← mul_assoc, ← mul_pow]; norm_num
          left; rw [← mul_pow]; norm_num
      _ ≤ 4 ^ (m + 2) * d ^ (m + 2) + 4 ^ (m + 2) * r ^ (m + 2) := by
          gcongr; norm_num
      _ = _ := by ring
  calc η ^ m * (dh ^ (m + 2) - d ^ (m + 2)) ^ 2
      ≤ η ^ m * (9 * ((m : ℝ) + 2) ^ 2 * γ ^ 2 * r ^ 2 * (s ^ m * s ^ (m + 2))) := by gcongr
    _ = 9 * ((m : ℝ) + 2) ^ 2 * γ ^ 2 * r ^ 2 * ((η ^ m * s ^ m) * s ^ (m + 2)) := by ring
    _ ≤ 9 * ((m : ℝ) + 2) ^ 2 * γ ^ 2 * r ^ 2 *
          ((3 ^ m * r ^ m) * (4 ^ (m + 2) * (r ^ (m + 2) + d ^ (m + 2)))) := by gcongr
    _ = _ := by ring

lemma wsum_congr_supp {X : Type*} {W : WSet X} {f g : X → ℝ}
    (h : ∀ x ∈ W.support, f x = g x) : wsum W f = wsum W g :=
  Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem lemma_9_7_metric (m : ℕ) {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k (m + 2) P αref) (T η γ : ℝ) (ω ω' : A.Ω T)
    (cs : Fin k → X) (β : Fin k → ℝ) (dhat : X → Fin k → ℝ) (Lhat : X → Fin k → ℝ)
    (hT : 1 ≤ T) (hη0 : 0 < η) (hη : η < 1 / 2) (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    (hd : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → ∀ i,
      0 ≤ dhat x i - dist x (cs i) ∧
        dhat x i - dist x (cs i) ≤ γ * dist x (A.refc x) + η * γ * dist x (cs i))
    (hLhat : ∀ x i, Lhat x i =
      if η ^ (m + 2) * dist (A.refc x) (cs i) ^ (m + 2) ≤ dist x (A.refc x) ^ (m + 2) then
        dhat x i ^ (m + 2) else dist (A.refc x) (cs i) ^ (m + 2)) :
    ∑ s, ((wsum (A.pair T ω s) (dualF Lhat β) - wsum (A.pair T ω' s) (dualF Lhat β)) /
        Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (A.modMat η cs) β) +
          wsum (A.sample T ω') (assignL (A.modMat η cs) β)) / (T * η ^ (m + 2 - 2))) -
        A.errVec T η ω ω' (A.modMat η cs) β s) ^ 2 ≤
      2 * (9 * ((m : ℝ) + 2) ^ 2 * 3 ^ m * 4 ^ (m + 2)) * γ ^ 2 := by
  set K : ℝ := 9 * ((m : ℝ) + 2) ^ 2 * 3 ^ m * 4 ^ (m + 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set L := A.modMat η cs
  set F := dualF L β
  set Fh := dualF Lhat β
  set ℓ := assignL L β
  set S := A.sample T ω
  set S' := A.sample T ω'
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / (T * η ^ (m + 2 - 2))
  set ρ : X → ℝ := fun x => dist x (A.refc x) ^ (m + 2)
  set M : ℝ := K * γ ^ 2 / η ^ m
  have hT0 : 0 < T := by linarith
  have hηm : 0 < η ^ m := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hLnn : ∀ x i, 0 ≤ L x i := fun x i => by
    simp only [L, RefClustering.modMat, modCost]; split_ifs <;> positivity
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hLnn β

  have hpt : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
      0 ≤ Fh x - F x ∧ (Fh x - F x) ^ 2 ≤ ρ x * (M * (ρ x + ℓ x)) := by
    intro x hx
    have hLL : ∀ i, L x i ≤ Lhat x i := by
      intro i
      rw [hLhat]
      simp only [L, RefClustering.modMat, modCost]
      split_ifs
      · exact pow_le_pow_left₀ dist_nonneg (by linarith [(hd x hx i).1]) _
      · exact le_rfl
    have h0 : 0 ≤ Fh x - F x := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
        fun i => Lhat x i + β i
      have e1 : Fh x = Lhat x j + β j := hj
      have e2 : F x ≤ L x j + β j := dualF_le L β x j
      linarith [hLL j]
    refine ⟨h0, ?_⟩
    obtain ⟨i, hi, hℓi⟩ := exists_assignL L β x
    have e1 : Fh x ≤ Lhat x i + β i := dualF_le Lhat β x i
    have e2 : L x i + β i = F x := mem_tight.mp hi
    have hup : Fh x - F x ≤ Lhat x i - L x i := by linarith
    have hρ0 : 0 ≤ ρ x := by positivity
    have hR0 : 0 ≤ ρ x * (M * (ρ x + ℓ x)) := by have := hℓ x; positivity
    by_cases hnear : η ^ (m + 2) * dist (A.refc x) (cs i) ^ (m + 2) ≤ dist x (A.refc x) ^ (m + 2)
    · have hLi : L x i = dist x (cs i) ^ (m + 2) := by
        simp only [L, RefClustering.modMat, modCost, if_pos hnear]
      have hLhi : Lhat x i = dhat x i ^ (m + 2) := by rw [hLhat, if_pos hnear]
      obtain ⟨-, hb⟩ := pow_est_bound m dist_nonneg dist_nonneg dist_nonneg hη0 hη hγ0 hγ
        (dist_triangle x (A.refc x) (cs i)) hnear (hd x hx i).1 (hd x hx i).2
      rw [hLi, hLhi] at hup
      have hsq : (Fh x - F x) ^ 2 ≤ (dhat x i ^ (m + 2) - dist x (cs i) ^ (m + 2)) ^ 2 :=
        pow_le_pow_left₀ h0 hup 2
      have hℓx : ℓ x = dist x (cs i) ^ (m + 2) := hℓi.trans hLi
      rw [hℓx]
      have e : ρ x * (M * (ρ x + dist x (cs i) ^ (m + 2))) =
          K * γ ^ 2 * dist x (A.refc x) ^ (m + 2) *
            (dist x (A.refc x) ^ (m + 2) + dist x (cs i) ^ (m + 2)) / η ^ m := by
        simp only [ρ, M]; ring
      rw [e, le_div_iff₀ hηm]
      calc (Fh x - F x) ^ 2 * η ^ m ≤ η ^ m * (dhat x i ^ (m + 2) - dist x (cs i) ^ (m + 2)) ^ 2 := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq hηm.le
        _ ≤ _ := hb.trans (le_of_eq (by rw [hK]))
    · have hLi : L x i = dist (A.refc x) (cs i) ^ (m + 2) := by
        simp only [L, RefClustering.modMat, modCost, if_neg hnear]
      have hLhi : Lhat x i = dist (A.refc x) (cs i) ^ (m + 2) := by rw [hLhat, if_neg hnear]
      rw [hLi, hLhi, sub_self] at hup
      have : Fh x - F x = 0 := le_antisymm hup h0
      rw [this]; simpa using hR0
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity
  set cs' : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  set ls : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ
  have hc0 : ∀ s, 0 ≤ cs' s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
  have hcT : ∀ s, cs' s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hls : ∀ s, 0 ≤ ls s := fun s =>
    add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
      (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
  have hsumc : ∑ s, cs' s ≤ A.Φtot := A.sum_cost_div_m_le T
  have hsuml : ∑ s, ls s = wsum S ℓ + wsum S' ℓ - 2 * wsum A.retained ℓ := by
    simp only [ls]; rw [Finset.sum_add_distrib, e1, e2]; ring

  have side : ∀ (w : A.Ω T) s, (∀ x ∈ (A.pair T w s).support,
      ∃ s', x ∈ (A.pair T ω s').support ∨ x ∈ (A.pair T ω' s').support) →
      0 ≤ wsum (A.pair T w s) (fun x => Fh x - F x) ∧
        wsum (A.pair T w s) (fun x => Fh x - F x) ^ 2 ≤
          M * cs' s * (cs' s + wsum (A.pair T w s) ℓ) := by
    intro w s hw
    have hR := A.pair_nonneg T w s
    have hρc : wsum (A.pair T w s) ρ = cs' s := by
      show wsum (A.pair T w s) ρ = A.Φ s.1 / A.m T s.1
      rw [← A.pair_cost T w s]
      exact wsum_congr_supp fun x hx => by
        simp only [ρ, A.refc_spec s.1 x (A.pair_support T w s hx)]
    refine ⟨wsum_nonneg hR fun x hx => (hpt x (hw x hx)).1, ?_⟩
    have cs := wsum_sq_le_of_pointwise hR (fun x hx => (hpt x (hw x hx)).1)
      (fun x _ => by positivity) (fun x _ => by have := hℓ x; positivity)
      (fun x hx => (hpt x (hw x hx)).2)
    refine cs.trans (le_of_eq ?_)
    rw [wsum_fsmul, wsum_fadd, hρc]; ring
  have hEs : ∀ s, ((wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)) ^ 2 ≤
        2 * M * (A.Φtot / T) * (cs' s + ls s) := by
    intro s
    obtain ⟨a0, a1⟩ := side ω s fun x hx => ⟨s, Or.inl hx⟩
    obtain ⟨b0, b1⟩ := side ω' s fun x hx => ⟨s, Or.inr hx⟩
    have e : (wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
        (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F) =
        wsum (A.pair T ω s) (fun x => Fh x - F x) - wsum (A.pair T ω' s) (fun x => Fh x - F x) := by
      rw [wsum_fsub, wsum_fsub]; ring
    rw [e]
    have hab := mul_nonneg a0 b0
    have hcc : cs' s * (cs' s + ls s) ≤ A.Φtot / T * (cs' s + ls s) :=
      mul_le_mul_of_nonneg_right (hcT s) (by linarith [hc0 s, hls s])
    have : M * cs' s * (cs' s + wsum (A.pair T ω s) ℓ) + M * cs' s * (cs' s + wsum (A.pair T ω' s) ℓ)
        ≤ 2 * M * (cs' s * (cs' s + ls s)) := by
      simp only [ls]
      have := mul_nonneg hM0 (hc0 s)
      have l1 := wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
      have l2 := wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
      nlinarith [mul_nonneg this l1, mul_nonneg this l2]
    have := mul_le_mul_of_nonneg_left hcc (by positivity : (0 : ℝ) ≤ 2 * M)
    nlinarith
  have hsumE : ∑ s, ((wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)) ^ 2 ≤ 2 * K * γ ^ 2 * Den := by
    calc _ ≤ ∑ s, 2 * M * (A.Φtot / T) * (cs' s + ls s) := Finset.sum_le_sum fun s _ => hEs s
      _ = 2 * M * (A.Φtot / T) * (∑ s, cs' s + ∑ s, ls s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * M * (A.Φtot / T) * (A.Φtot + wsum S ℓ + wsum S' ℓ) :=
          mul_le_mul_of_nonneg_left (by rw [hsuml]; linarith) (by positivity)
      _ = 2 * K * γ ^ 2 * Den := by
          simp only [Den, M, Nat.add_sub_cancel]
          field_simp
  have hsq : ∀ y : ℝ, (y / Real.sqrt Den) ^ 2 = y ^ 2 / Den := fun y => by
    rw [div_pow, Real.sq_sqrt hDen.le]
  have hv : ∀ s, A.errVec T η ω ω' L β s =
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F) / Real.sqrt Den := fun s => rfl
  calc _ = (∑ s, ((wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
        (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)) ^ 2) / Den := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hv, div_sub_div_same, hsq]
    _ ≤ 2 * K * γ ^ 2 := by rw [div_le_iff₀ hDen]; exact hsumE

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

abbrev Par (k κ z : ℕ) := Fin k ⊕ (Fin k × Fin κ) ⊕ (Fin k × Fin z)

def mkθ (β : Fin k → ℝ) (Am : Fin k → Fin κ → ℝ) (u : Fin k → ℝ) : Par k κ z → ℝ :=
  Sum.elim β (Sum.elim (fun p => Am p.1 p.2) fun p => u p.1 ^ (p.2.val + 1))

noncomputable def prj (p : Par k κ z) : (Par k κ z → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Par k κ z => ℝ) p).toAffineMap

@[simp] lemma prj_apply (p : Par k κ z) (θ : Par k κ z → ℝ) : prj p θ = θ p := rfl

noncomputable def gAff (z : ℕ) (jx : ιM → Fin κ) (bval eval : Fin k → ιM → ℝ) (x : ιM)
    (c : Fin k × Fin 3) : (Par k κ z → ℝ) →ᵃ[ℝ] ℝ :=
  if c.2 = 0 then prj (Sum.inr (Sum.inl (c.1, jx x))) + prj (Sum.inl c.1)
  else if c.2 = 1 then prj (Sum.inl c.1) + AffineMap.const ℝ _ ((bval c.1 x + eval c.1 x) ^ z)
  else prj (Sum.inl c.1) + AffineMap.const ℝ _ (eval c.1 x ^ z) +
    (∑ q : Fin z, ((z.choose (q.val + 1) : ℝ) * eval c.1 x ^ (z - (q.val + 1))) •
      LinearMap.proj (R := ℝ) (φ := fun _ : Par k κ z => ℝ) (Sum.inr (Sum.inr (c.1, q)))).toAffineMap

lemma gAff_apply (z : ℕ) (jx : ιM → Fin κ) (bval eval : Fin k → ιM → ℝ) (x : ιM)
    (c : Fin k × Fin 3) (θ : Par k κ z → ℝ) :
    gAff z jx bval eval x c θ =
      if c.2 = 0 then θ (Sum.inr (Sum.inl (c.1, jx x))) + θ (Sum.inl c.1)
      else if c.2 = 1 then θ (Sum.inl c.1) + (bval c.1 x + eval c.1 x) ^ z
      else θ (Sum.inl c.1) + eval c.1 x ^ z + ∑ q : Fin z,
        (z.choose (q.val + 1) : ℝ) * eval c.1 x ^ (z - (q.val + 1)) *
          θ (Sum.inr (Sum.inr (c.1, q))) := by
  unfold gAff
  split_ifs <;> simp [LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]

lemma binom_expand (z : ℕ) (u e : ℝ) :
    e ^ z + ∑ q : Fin z, (z.choose (q.val + 1) : ℝ) * e ^ (z - (q.val + 1)) * u ^ (q.val + 1) =
      (u + e) ^ z := by
  rw [add_pow, Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
    (fun q => (z.choose (q + 1) : ℝ) * e ^ (z - (q + 1)) * u ^ (q + 1))]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ => by ring

abbrev Tst (k : ℕ) (ιM : Type*) :=
  (ιM × Fin k) ⊕ (ιM × Fin k) ⊕ (ιM × (Fin k × Fin 3) × (Fin k × Fin 3))

noncomputable def tests [NeZero z] (η : ℝ) (jx : ιM → Fin κ) (rz : ιM → ℝ)
    (bval eval : Fin k → ιM → ℝ) : Tst k ιM → (Par k κ z → ℝ) →ᵃ[ℝ] ℝ
  | Sum.inl (x, i) => ((η ^ z) • LinearMap.proj (R := ℝ) (φ := fun _ : Par k κ z => ℝ)
      (Sum.inr (Sum.inl (i, jx x)))).toAffineMap - AffineMap.const ℝ _ (rz x)
  | Sum.inr (Sum.inl (x, i)) => AffineMap.const ℝ _ (bval i x) - prj (Sum.inr (Sum.inr (i, 0)))
  | Sum.inr (Sum.inr (x, c, c')) => gAff z jx bval eval x c - gAff z jx bval eval x c'

def cand (σ : Tst k ιM → SignType) (x : ιM) (i : Fin k) : Fin k × Fin 3 :=
  if σ (Sum.inl (x, i)) ≠ 1 then (if σ (Sum.inr (Sum.inl (x, i))) ≠ -1 then (i, 1) else (i, 2))
  else (i, 0)

open Classical in
noncomputable def sel [NeZero k] (σ : Tst k ιM → SignType) (x : ιM) : Fin k × Fin 3 :=
  cand σ x (if h : ∃ i0, ∀ i, σ (Sum.inr (Sum.inr (x, cand σ x i, cand σ x i0))) ≠ -1
    then h.choose else 0)

noncomputable def Lv (η : ℝ) (jx : ιM → Fin κ) (rz : ιM → ℝ) (bval eval : Fin k → ιM → ℝ)
    (Am : Fin k → Fin κ → ℝ) (u : Fin k → ℝ) (x : ιM) (i : Fin k) : ℝ :=
  if η ^ z * Am i (jx x) ≤ rz x then (max (u i) (bval i x) + eval i x) ^ z else Am i (jx x)

lemma sign_ne_one {t : ℝ} : SignType.sign t ≠ 1 ↔ t ≤ 0 := by
  rw [Ne, sign_eq_one_iff, not_lt]

lemma cand_val [NeZero z] (η : ℝ) (jx : ιM → Fin κ) (rz : ιM → ℝ) (bval eval : Fin k → ιM → ℝ)
    (β : Fin k → ℝ) (Am : Fin k → Fin κ → ℝ) (u : Fin k → ℝ) (x : ιM) (i : Fin k) :
    gAff z jx bval eval x (cand (fun h => SignType.sign
        (tests (z := z) η jx rz bval eval h (mkθ β Am u))) x i) (mkθ β Am u) =
      Lv (z := z) η jx rz bval eval Am u x i + β i := by
  set θ : Par k κ z → ℝ := mkθ β Am u
  have e0 : gAff z jx bval eval x (i, 0) θ = Am i (jx x) + β i := by
    rw [gAff_apply]; simp [θ, mkθ]
  have e1 : gAff z jx bval eval x (i, 1) θ = β i + (bval i x + eval i x) ^ z := by
    rw [gAff_apply]; simp [θ, mkθ]
  have e2 : gAff z jx bval eval x (i, 2) θ = β i + (u i + eval i x) ^ z := by
    rw [gAff_apply, ← binom_expand z (u i) (eval i x)]
    simp only [θ, mkθ, Sum.elim_inl, Sum.elim_inr, if_neg (show (2 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    ring
  have hs1 : SignType.sign (tests (z := z) η jx rz bval eval (Sum.inl (x, i)) θ) ≠ 1 ↔
      η ^ z * Am i (jx x) ≤ rz x := by
    rw [sign_ne_one]
    simp [tests, θ, mkθ, sub_nonpos]
  have hs2 : SignType.sign (tests (z := z) η jx rz bval eval (Sum.inr (Sum.inl (x, i))) θ) ≠ -1 ↔
      u i ≤ bval i x := by
    rw [L72.sign_ne_neg_one]
    simp [tests, θ, mkθ, sub_nonneg]
  unfold cand Lv
  by_cases h1 : η ^ z * Am i (jx x) ≤ rz x
  · rw [if_pos (hs1.mpr h1), if_pos h1]
    by_cases h2 : u i ≤ bval i x
    · rw [if_pos (hs2.mpr h2), e1, max_eq_right h2]; ring
    · rw [if_neg (fun h => h2 (hs2.mp h)), e2, max_eq_left (le_of_not_ge h2)]; ring
  · rw [if_neg (fun h => h1 (hs1.mp (by simpa using h))), if_neg h1, e0]

lemma sel_val [NeZero z] [NeZero k] (η : ℝ) (jx : ιM → Fin κ) (rz : ιM → ℝ)
    (bval eval : Fin k → ιM → ℝ) (β : Fin k → ℝ) (Am : Fin k → Fin κ → ℝ) (u : Fin k → ℝ)
    (x : ιM) :
    gAff z jx bval eval x (sel (fun h => SignType.sign
        (tests (z := z) η jx rz bval eval h (mkθ β Am u))) x) (mkθ β Am u) =
      univ.inf' univ_nonempty fun i => Lv (z := z) η jx rz bval eval Am u x i + β i := by
  classical
  set σ := fun h => SignType.sign (tests (z := z) η jx rz bval eval h (mkθ β Am u))
  set mv := fun i => Lv (z := z) η jx rz bval eval Am u x i + β i
  have key : ∀ i i0, σ (Sum.inr (Sum.inr (x, cand σ x i, cand σ x i0))) ≠ -1 ↔ mv i0 ≤ mv i := by
    intro i i0
    have := cand_val (z := z) η jx rz bval eval β Am u x i
    have h0 := cand_val (z := z) η jx rz bval eval β Am u x i0
    simp only [σ, tests, AffineMap.coe_sub, Pi.sub_apply, L72.sign_ne_neg_one] at this h0 ⊢
    rw [this, h0, sub_nonneg]
  have hex : ∃ i0, ∀ i, σ (Sum.inr (Sum.inr (x, cand σ x i, cand σ x i0))) ≠ -1 := by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ mv univ_nonempty
    exact ⟨i0, fun i => (key i i0).mpr (hi0 i (mem_univ i))⟩
  unfold sel
  rw [dif_pos hex, cand_val]
  have hc := hex.choose_spec
  exact le_antisymm (Finset.le_inf' _ _ fun i _ => (key i _).mp (hc i))
    (Finset.inf'_le _ (mem_univ _))

end L94
lemma log_le_poly {w c Y : ℝ} (e : ℕ) (hY : 4 ≤ Y) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hw : w ≤ c * Y ^ e) : Real.log w ≤ (c + e) * plog Y := by
  have hP1 : 1 ≤ plog Y := by
    have : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hYP : Real.log Y ≤ plog Y := Real.log_le_log (by linarith) (by linarith)
  have h1 : Real.log w ≤ Real.log c + e * Real.log Y := by
    rw [← Real.log_pow, ← Real.log_mul (by linarith) (by positivity)]
    exact Real.log_le_log hw0 hw
  have h2 : Real.log c ≤ c := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h3 : c ≤ c * plog Y := le_mul_of_one_le_right (by linarith) hP1
  have h4 : (e : ℝ) * Real.log Y ≤ e * plog Y := mul_le_mul_of_nonneg_left hYP (by positivity)
  nlinarith

namespace A94

lemma sum_sq_triangle {ι : Type*} [Fintype ι] (w u vt : ι → ℝ) {α : ℝ}
    (h1 : ∑ s, (vt s - w s) ^ 2 ≤ α ^ 2 / 8) (h2 : ∑ s, (vt s - u s) ^ 2 ≤ (α / 2) ^ 2) :
    ∑ s, (w s - u s) ^ 2 ≤ α ^ 2 := by
  have : ∑ s, (w s - u s) ^ 2 ≤ ∑ s, (2 * (vt s - w s) ^ 2 + 2 * (vt s - u s) ^ 2) :=
    Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg ((vt s - u s) + (vt s - w s))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  nlinarith [sq_nonneg α]

lemma sum_sq_bound {ι : Type*} [Fintype ι] (w vt : ι → ℝ) {α C : ℝ} (hα1 : α ≤ 1)
    (hα0 : 0 < α) (hC : 0 ≤ C) (h1 : ∑ s, (vt s - w s) ^ 2 ≤ α ^ 2 / 8)
    (h2 : ∑ s, w s ^ 2 ≤ C) : ∑ s, vt s ^ 2 ≤ (2 + 2 * C) ^ 2 := by
  have : ∑ s, vt s ^ 2 ≤ ∑ s, (2 * (vt s - w s) ^ 2 + 2 * w s ^ 2) :=
    Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg (vt s - 2 * w s)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  have : α ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma two_K_gamma {K α : ℝ} (hK0 : 0 ≤ K) :
    2 * K * (α / (4 * K + 4)) ^ 2 ≤ α ^ 2 / 8 := by
  have hG : 0 < 4 * K + 4 := by linarith
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 0 ≤ α ^ 2 := sq_nonneg α
  have h : 2 * K * 8 ≤ (4 * K + 4) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h this]

lemma cp_bound {k κ m : ℕ} (hk : 1 ≤ k) (hκ : κ ≤ k) :
    ((k : ℝ) + (k * κ + k * (m + 2))) + 1 ≤ (m + 5) * k ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ' : (κ : ℝ) ≤ k := by exact_mod_cast hκ
  have h3 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have h1 : (k : ℝ) * κ ≤ k ^ 2 := by nlinarith
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (k : ℝ) * (m + 2) ≤ (m + 2) * k ^ 2 := by nlinarith
  nlinarith

lemma cH_bound {k : ℕ} {nS nJ T : ℝ} (hk : 1 ≤ (k : ℝ)) (hT : 1 ≤ T) (hS0 : 0 ≤ nS)
    (hS : nS ≤ 4 * (T + k)) (hJ : nJ ≤ T + k) :
    nS * k + (nS * k + nS * (k * 3 * (k * 3))) + nS + nJ + 2 ≤ 50 * k ^ 2 * (T + k) := by
  have hk2 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ hk
  have hTk0 : 0 ≤ T + k := by linarith
  have h1 : (2 * (k : ℝ) + 9 * k ^ 2) ≤ 11 * k ^ 2 := by nlinarith
  have h2 : nS * (2 * k + 9 * k ^ 2) ≤ 4 * (T + k) * (11 * k ^ 2) :=
    mul_le_mul hS h1 (by positivity) (by positivity)
  have h3 : T + k ≤ k ^ 2 * (T + k) := le_mul_of_one_le_left hTk0 hk2
  have e : nS * k + (nS * k + nS * (k * 3 * (k * 3))) = nS * (2 * k + 9 * k ^ 2) := by ring
  rw [e]; nlinarith

set_option maxHeartbeats 1000000 in

lemma count_94 {k m : ℕ} {T α η R cp cH cM cJ cK : ℝ} (hk1 : 1 ≤ (k : ℝ)) (hT : 1 ≤ T)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη0 : 0 < η) (hη : η < 1 / 2) (hR0 : 0 ≤ R)
    (hcp : cp + 1 ≤ (m + 5) * k ^ 2) (hF1 : cH + cM + cJ + 2 ≤ 50 * k ^ 2 * (T + k))
    (hH0 : 0 ≤ cH) (hM0 : 0 ≤ cM) (hJ0 : 0 ≤ cJ) (hcK : cK = k * 3) :
    9 * (cp + 1) * Real.log ((cH + cM + cJ + 2) * (cK + 1) * (1 + R / (α / 2))) ≤
      9 * (m + 5) * (204 * (1 + 2 * R) + 3) * k ^ 2 * plog ((T + k) * k / (α * η)) := by
  set w : ℝ := 1 / (α * η) with hw
  have hαη : 0 < α * η := by positivity
  have hw2 : 2 ≤ w := by
    rw [hw, le_div_iff₀ hαη]
    have : α * η ≤ 1 * (1 / 2) := mul_le_mul hα1 hη.le hη0.le (by norm_num)
    linarith
  set Y : ℝ := (T + k) * k / (α * η) with hY
  have eY : Y = (T + k) * k * w := by rw [hY, hw]; ring
  have hTk0 : 0 ≤ T + k := by linarith
  have hY4 : 4 ≤ Y := by
    rw [eY]
    have h1 : (2 : ℝ) ≤ (T + k) * k := by nlinarith
    nlinarith
  have hF2 : cK + 1 ≤ 4 * k := by rw [hcK]; linarith
  have hα1' : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hF3 : 1 + R / (α / 2) ≤ (1 + 2 * R) * (1 / α) := by
    have e : R / (α / 2) = 2 * R * (1 / α) := by field_simp
    rw [e]; nlinarith
  have hwα : 1 / α ≤ w := by
    rw [hw]; exact one_div_le_one_div_of_le hαη (by nlinarith)
  have hcube : (k : ℝ) ^ 3 * (T + k) * (1 / α) ≤ Y ^ 3 := by
    rw [eY]
    have h1 : (k : ℝ) ^ 3 * (T + k) * (1 / α) ≤ k ^ 3 * (T + k) * w :=
      mul_le_mul_of_nonneg_left hwα (by positivity)
    have h2 : 1 ≤ (T + k) ^ 2 * w ^ 2 := one_le_mul_of_one_le_of_one_le (by nlinarith)
      (by nlinarith)
    have e : ((T + k) * k * w) ^ 3 = (k ^ 3 * (T + k) * w) * ((T + k) ^ 2 * w ^ 2) := by ring
    rw [e]
    have : 0 ≤ (k : ℝ) ^ 3 * (T + k) * w := by positivity
    nlinarith
  set Q : ℝ := (cH + cM + cJ + 2) * (cK + 1) * (1 + R / (α / 2)) with hQ
  have hQle : Q ≤ (200 * (1 + 2 * R)) * Y ^ 3 := by
    calc Q ≤ (50 * k ^ 2 * (T + k)) * (4 * k) * ((1 + 2 * R) * (1 / α)) :=
          mul_le_mul (mul_le_mul hF1 hF2 (by rw [hcK]; positivity) (by positivity)) hF3
            (by positivity) (by positivity)
      _ = (200 * (1 + 2 * R)) * ((k : ℝ) ^ 3 * (T + k) * (1 / α)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcube (by positivity)
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ cH + cM + cJ + 2 := by linarith
    have h2 : 1 ≤ cK + 1 := by rw [hcK]; linarith
    have h3 : 1 ≤ 1 + R / (α / 2) := by
      have : 0 ≤ R / (α / 2) := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hlogQ : Real.log Q ≤ (200 * (1 + 2 * R) + 3) * plog Y := by
    have := log_le_poly (c := 200 * (1 + 2 * R)) 3 hY4 (by nlinarith) (by linarith) hQle
    simpa using this
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hP0 : 0 ≤ plog Y := Real.log_nonneg (by linarith)
  have h1 : 9 * (cp + 1) * Real.log Q ≤ 9 * ((m + 5) * k ^ 2) * Real.log Q :=
    mul_le_mul_of_nonneg_right (by linarith) hlogQ0
  have h2 : 9 * ((m + 5) * k ^ 2) * Real.log Q ≤
      9 * ((m + 5) * k ^ 2) * ((200 * (1 + 2 * R) + 3) * plog Y) :=
    mul_le_mul_of_nonneg_left hlogQ (by positivity)
  have h3 : (200 * (1 + 2 * R) + 3) * plog Y ≤ (204 * (1 + 2 * R) + 3) * plog Y :=
    mul_le_mul_of_nonneg_right (by nlinarith) hP0
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 9 * ((m + 5) * k ^ 2))
  have e : 9 * (m + 5) * (204 * (1 + 2 * R) + 3) * k ^ 2 * plog Y =
      9 * ((m + 5) * k ^ 2) * ((204 * (1 + 2 * R) + 3) * plog Y) := by ring
  rw [e]; linarith

lemma fam_94 {k : ℕ} {G B Pl fr lB l1 l2 l3 : ℝ} (hk : 0 ≤ (k : ℝ)) (hG1 : 1 ≤ G)
    (hB1 : 1 ≤ B) (hP1 : 1 ≤ Pl) (hfr0 : 0 ≤ fr) (hfr : fr ≤ k)
    (hl1 : l1 ≤ 11 * Pl) (hl2 : l2 ≤ 11 * Pl) (hl3 : l3 ≤ (2 * G + 1) * Pl) (hl30 : 0 ≤ l3)
    (h : lB ≤ (1 + 25 * G ^ 2 * B) * l1 + 5 * (l2 + (fr + 25 * G ^ 2 * B + 4) * l3)) :
    lB ≤ (286 * G ^ 2 + 55 + 145 * G ^ 2 * (2 * G + 1)) * (k + B) * Pl := by
  have hGB : 1 ≤ G ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG1) hB1
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG1
  have hP0 : 0 ≤ Pl := by linarith
  have t1 := mul_le_mul_of_nonneg_left hl1 (by positivity : (0 : ℝ) ≤ 1 + 25 * G ^ 2 * B)
  have t2 : (fr + 25 * G ^ 2 * B + 4) * l3 ≤ (k + 25 * G ^ 2 * B + 4) * ((2 * G + 1) * Pl) :=
    mul_le_mul (by linarith) hl3 hl30 (by positivity)
  have s1 : (1 + 25 * G ^ 2 * B) * 11 ≤ 286 * G ^ 2 * (k + B) := by nlinarith
  have s3 : (k + 25 * G ^ 2 * B + 4 : ℝ) ≤ 29 * G ^ 2 * (k + B) := by nlinarith
  have u1 := mul_le_mul_of_nonneg_right s1 hP0
  have u3 := mul_le_mul_of_nonneg_right s3 (by positivity : (0 : ℝ) ≤ 5 * ((2 * G + 1) * Pl))
  have u2 : 55 * Pl ≤ 55 * (k + B) * Pl := by nlinarith
  have e2 : (286 * G ^ 2 + 55 + 145 * G ^ 2 * (2 * G + 1)) * (k + B) * Pl =
      286 * G ^ 2 * (k + B) * Pl + 55 * (k + B) * Pl +
        29 * G ^ 2 * (k + B) * (5 * ((2 * G + 1) * Pl)) := by ring
  rw [e2]
  nlinarith

lemma final_94 {k : ℕ} {lB BN c₁ c₂ B Pl : ℝ} (hk : 0 ≤ (k : ℝ)) (hB : 0 ≤ B) (hP1 : 1 ≤ Pl)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h1 : lB ≤ c₁ * (k + B) * Pl) (h2 : BN ≤ c₂ * k ^ 2 * Pl) :
    k * lB + BN ≤ (c₁ + c₂ + 1) * (k ^ 2 + k * B) * Pl ^ (c₁ + c₂ + 1) := by
  have hPC : Pl ≤ Pl ^ (c₁ + c₂ + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP1 (show (1 : ℝ) ≤ c₁ + c₂ + 1 by linarith)
  have hW0 : 0 ≤ (k ^ 2 + k * B) * Pl := by have : 0 ≤ Pl := by linarith
                                            positivity
  have a1 : (k : ℝ) * lB ≤ c₁ * ((k ^ 2 + k * B) * Pl) := by
    have := mul_le_mul_of_nonneg_left h1 hk
    calc _ ≤ _ := this
      _ = c₁ * ((k ^ 2 + k * B) * Pl) := by ring
  have a2 : BN ≤ c₂ * ((k ^ 2 + k * B) * Pl) := by
    refine h2.trans ?_
    have : (k : ℝ) ^ 2 * Pl ≤ (k ^ 2 + k * B) * Pl :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this hc₂
    linarith
  have a3 : (k ^ 2 + k * B) * Pl ≤ (k ^ 2 + k * B) * Pl ^ (c₁ + c₂ + 1) :=
    mul_le_mul_of_nonneg_left hPC (by positivity)
  have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ c₁ + c₂ + 1)
  have a5 : (c₁ + c₂) * ((k ^ 2 + k * B) * Pl) ≤ (c₁ + c₂ + 1) * ((k ^ 2 + k * B) * Pl) :=
    mul_le_mul_of_nonneg_right (by linarith) hW0
  have e : (c₁ + c₂ + 1) * (k ^ 2 + k * B) * Pl ^ (c₁ + c₂ + 1) =
      (c₁ + c₂ + 1) * ((k ^ 2 + k * B) * Pl ^ (c₁ + c₂ + 1)) := by ring
  rw [e]; linarith

end A94

set_option maxHeartbeats 1000000 in

theorem lemma_9_4 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)) (αref : ℝ)
      (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 →
      0 < η → η < 1 / 2 →
      ∃ 𝒩, IsNet (A.modErrVecs T η ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ Cz * (k ^ 2 + k * α⁻¹ ^ 2) * plog ((T + k) * k / (α * η)) ^ Cz := by
  obtain ⟨C93, hC93, h93⟩ := lemma_9_3 z hz
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 2 := ⟨z - 2, by omega⟩
  set K : ℝ := 9 * ((m : ℝ) + 2) ^ 2 * 3 ^ m * 4 ^ (m + 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set G : ℝ := 4 * K + 4 with hG
  have hG1 : 1 ≤ G := by linarith
  set R : ℝ := 2 + 2 * C93 with hR
  have hR0 : 0 ≤ R := by positivity
  set c₁ : ℝ := 286 * G ^ 2 + 55 + 145 * G ^ 2 * (2 * G + 1) with hc₁
  set c₂ : ℝ := 9 * (m + 5) * (204 * (1 + 2 * R) + 3) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨c₁ + c₂ + 1, by positivity, ?_⟩
  intro d k _ P αref A T η ω ω' α hT hα0 hα1 hη0 hη
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set S : Finset (Euc d) := A.pairPts T ω ω' with hS
  have hmemS : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → x ∈ S :=
    A.mem_pairPts T ω ω'
  have hSω : ∀ s, (A.pair T ω s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inl hx⟩
  have hSω' : ∀ s, (A.pair T ω' s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inr hx⟩
  have hPcard := A.card_pairs_le T (by linarith)
  have hScard : (S.card : ℝ) ≤ 4 * (T + k) := A.pairPts_card T ω ω' (by linarith)
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _

  set w : ℝ := 1 / (α * η) with hw
  have hαη : 0 < α * η := by positivity
  have hw2 : 2 ≤ w := by
    rw [hw, le_div_iff₀ hαη]
    have : α * η ≤ 1 * (1 / 2) := mul_le_mul hα1 hη.le hη0.le (by norm_num)
    linarith
  set Y : ℝ := (T + k) * k / (α * η) with hY
  have eY : Y = (T + k) * k * w := by rw [hY, hw]; ring
  have hTkk : T + k ≤ (T + k) * k := le_mul_of_one_le_right (by linarith) hk1
  have hY1 : 2 * (T + k) ≤ Y := by
    rw [eY]
    have := mul_le_mul hTkk hw2 (by norm_num) (by positivity)
    linarith
  have hYw : 2 * w ≤ Y := by
    rw [eY]
    have : (2 : ℝ) ≤ (T + k) * k := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hY4 : 4 ≤ Y := by linarith
  set Pl := plog Y with hPl
  have hP1 : 1 ≤ Pl := by
    have : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    rw [hPl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  set γ : ℝ := α / G with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ14 : γ ≤ 1 / 4 := by
    rw [hγ, div_le_iff₀ (by linarith)]; linarith
  have hγ12 : γ < 1 / 2 := by linarith
  have hηγ : η * γ < 1 / 2 := by
    have := mul_le_mul hη.le hγ14 hγ0.le (by norm_num); linarith
  have hB1 : 1 ≤ α⁻¹ ^ 2 := one_le_pow₀ (by rw [le_inv_comm₀ (by norm_num) hα0]; simpa using hα1)
  let a : Fin k → Euc d := fun i => if h : i.val < A.κ then A.center ⟨i.val, h⟩ else 0
  have hproj : ∀ x ∈ S,
      ‖x - (Submodule.span ℝ (Set.range a)).starProjection x‖ ≤ ‖x - A.refc x‖ := by
    intro x hx
    obtain ⟨s, hs⟩ := A.exists_of_mem_pairPts T ω ω' hx
    have hxp : x ∈ (A.part s.1).support := by
      rcases hs with h | h
      · exact A.pair_support T ω s h
      · exact A.pair_support T ω' s h
    rw [A.refc_spec s.1 x hxp]
    refine norm_sub_starProjection_le _ x _ (Submodule.subset_span
      ⟨⟨s.1.val, lt_of_lt_of_le s.1.2 A.hκ⟩, ?_⟩)
    simp [a, s.1.2]

  obtain ⟨𝓑, h𝓑log, h𝓑⟩ : ∃ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      Real.log 𝓑.card ≤ c₁ * (k + α⁻¹ ^ 2) * Pl ∧
      ∀ c : Euc d, ∃ be ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        0 ≤ max u (be.1 x) + be.2 x - dist x c ∧
          max u (be.1 x) + be.2 x - dist x c ≤ γ * dist x (A.refc x) + η * γ * dist x c := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨{(0, 0)}, ?_, fun c => ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hSe]⟩⟩
      simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    obtain ⟨𝓑, hlog, hcorr⟩ := proj_family S hSne (Submodule.span ℝ (Set.range a))
      (τ := γ / 5) (ρ := η * γ) (by positivity) (by positivity) hηγ
    refine ⟨𝓑, ?_, fun c => ?_⟩
    · have e1 : (γ / 5)⁻¹ ^ 2 = 25 * G ^ 2 * α⁻¹ ^ 2 := by
        rw [hγ]; field_simp; norm_num
      rw [e1] at hlog
      have hV : (Module.finrank ℝ (Submodule.span ℝ (Set.range a)) : ℝ) ≤ k := by
        have := finrank_range_le_card (R := ℝ) (b := a)
        rw [Fintype.card_fin] at this; exact_mod_cast this
      have l1 : Real.log (2 * ((S.card : ℝ) + 1)) ≤ 11 * Pl := by
        have := log_le_poly (c := 10) 1 hY4 (by norm_num) (by positivity)
          (show 2 * ((S.card : ℝ) + 1) ≤ 10 * Y ^ 1 by rw [pow_one]; linarith)
        norm_num at this; linarith
      have l2 : Real.log ((S.card : ℝ) + 1) ≤ 11 * Pl := by
        have := log_le_poly (c := 10) 1 hY4 (by norm_num) (by positivity)
          (show (S.card : ℝ) + 1 ≤ 10 * Y ^ 1 by rw [pow_one]; linarith)
        norm_num at this; linarith
      have e : 2 / (η * γ) = 2 * G * w := by rw [hγ, hw]; field_simp
      have l3 : Real.log (2 / (η * γ)) ≤ (2 * G + 1) * Pl := by
        have := log_le_poly (c := 2 * G) 1 hY4 (by linarith) (by positivity)
          (show 2 / (η * γ) ≤ 2 * G * Y ^ 1 by
            rw [e, pow_one]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        simpa using this
      have l3' : 0 ≤ Real.log (2 / (η * γ)) := Real.log_nonneg (by
        rw [e]; nlinarith)
      exact A94.fam_94 (by positivity) hG1 hB1 hP1 (Nat.cast_nonneg _) hV l1 l2
        l3 l3' hlog
    · obtain ⟨be, hbe, u, hu, T', -, -, hest⟩ := hcorr c
      refine ⟨be, hbe, u, hu, fun x hx => ?_⟩
      obtain ⟨l1, l2⟩ := hest x hx
      set V₀ := Submodule.span ℝ (Set.range a)
      have hmem : V₀.starProjection x ∈ genSub V₀ T' :=
        Submodule.mem_sup_left (Submodule.starProjection_apply_mem V₀ x)
      have hpp : ‖x - (genSub V₀ T').starProjection x‖ ≤ ‖x - A.refc x‖ :=
        (norm_sub_starProjection_le _ x _ hmem).trans (hproj x hx)
      have h1 := mul_le_mul_of_nonneg_left hpp hγ0.le
      rw [dist_eq_norm, dist_eq_norm]
      exact ⟨l1, by linarith⟩

  have hjex : ∀ x : {x // x ∈ S}, ∃ j, x.1 ∈ (A.part j).support := by
    intro x
    obtain ⟨s, hs⟩ := A.exists_of_mem_pairPts T ω ω' x.2
    rcases hs with h | h
    · exact ⟨s.1, A.pair_support T ω s h⟩
    · exact ⟨s.1, A.pair_support T ω' s h⟩
  choose jx hjx using hjex
  have hrefc : ∀ x : {x // x ∈ S}, A.refc x.1 = A.center (jx x) := fun x =>
    A.refc_spec _ _ (hjx x)
  let rz : {x // x ∈ S} → ℝ := fun x => dist x.1 (A.refc x.1) ^ (m + 2)
  let Λ : ({x // x ∈ S} → ℝ) →ₗ[ℝ] (A.Pairs T → ℝ) :=
    Matrix.mulVecLin (fun s (x : {x // x ∈ S}) => A.pair T ω s x - A.pair T ω' s x)
  have hΛ : ∀ (f : Euc d → ℝ) s, Λ (fun x => f x) s =
      wsum (A.pair T ω s) f - wsum (A.pair T ω' s) f := by
    intro f s
    rw [wsum_eq_sum_of_subset _ f (hSω s), wsum_eq_sum_of_subset _ f (hSω' s),
      ← Finset.sum_sub_distrib]
    simp only [Λ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => by ring
  let bval : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1.1 x
  let eval : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1.2 x
  haveI : NeZero (m + 2) := ⟨by omega⟩
  choose 𝒩b h𝒩b using fun bv : Fin k → 𝓑 =>
    lemma_6_5_gen (ιp := L94.Par k A.κ (m + 2)) (L94.gAff (m + 2) jx (bval bv) (eval bv))
      (L94.tests (z := m + 2) η jx rz (bval bv) (eval bv)) L94.sel Λ none R (α / 2)
      (by positivity) hR0
  refine ⟨univ.biUnion 𝒩b, ?_, ?_⟩
  · rintro v ⟨C, β, rfl⟩
    choose bsel hbsel usel husel using fun i => h𝓑 (C i)
    let bv : Fin k → 𝓑 := fun i => ⟨bsel i, hbsel i⟩
    let dhat : Euc d → Fin k → ℝ := fun x i => max (usel i) ((bsel i).1 x) + (bsel i).2 x
    let Lhat : Euc d → Fin k → ℝ := fun x i =>
      if η ^ (m + 2) * dist (A.refc x) (C i) ^ (m + 2) ≤ dist x (A.refc x) ^ (m + 2) then
        dhat x i ^ (m + 2) else dist (A.refc x) (C i) ^ (m + 2)
    have h97 := lemma_9_7_metric m A T η γ ω ω' C β dhat Lhat hT hη0 hη hγ0 hγ12
      (fun x hx i => (husel i).2 x (hmemS x hx)) (fun x i => rfl)
    set Den : ℝ := A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (A.modMat η C) β) +
      wsum (A.sample T ω') (assignL (A.modMat η C) β)) / (T * η ^ (m + 2 - 2)) with hDen
    let vt : A.Pairs T → ℝ := fun s => (wsum (A.pair T ω s) (dualF Lhat β) -
      wsum (A.pair T ω' s) (dualF Lhat β)) / Real.sqrt Den
    set wv := A.errVec T η ω ω' (A.modMat η C) β
    have h97' : ∑ s, (vt s - wv s) ^ 2 ≤ α ^ 2 / 8 :=
      (show ∑ s, (vt s - wv s) ^ 2 ≤ 2 * K * γ ^ 2 from h97).trans (A94.two_K_gamma hK0)
    have hv93 : ∑ s, wv s ^ 2 ≤ C93 := h93 (Euc d) k P αref A T η ω ω' hT hη0 hη _ ⟨C, β, rfl⟩
    have hvt2 : ∑ s, vt s ^ 2 ≤ R ^ 2 := A94.sum_sq_bound wv vt hα1 hα0 hC93.le h97' hv93
    let Am : Fin k → Fin A.κ → ℝ := fun i j => dist (A.center j) (C i) ^ (m + 2)
    let θ : L94.Par k A.κ (m + 2) → ℝ := L94.mkθ β Am usel
    have hsel : (fun x : {x // x ∈ S} => L94.gAff (m + 2) jx (bval bv) (eval bv) x
        (L94.sel (fun h => SignType.sign (L94.tests (z := m + 2) η jx rz (bval bv) (eval bv) h θ)) x)
          θ) = fun x : {x // x ∈ S} => dualF Lhat β x := by
      funext x
      rw [L94.sel_val]
      unfold dualF
      congr 1; funext i
      simp only [L94.Lv, Lhat, Am, rz, dhat, bval, eval, bv, hrefc x]
    obtain ⟨u, hu, hvu⟩ := (h𝒩b bv).1 vt ⟨hvt2, θ, (Real.sqrt Den)⁻¹, by
      funext s
      show vt s = (Real.sqrt Den)⁻¹ * Λ (fun x => L94.gAff (m + 2) jx (bval bv) (eval bv) x
        (L94.sel (fun h => SignType.sign (L94.tests (z := m + 2) η jx rz (bval bv) (eval bv) h θ)) x)
          θ) s
      rw [hsel, hΛ (dualF Lhat β) s]
      exact div_eq_inv_mul _ _⟩
    exact ⟨u, Finset.mem_biUnion.mpr ⟨bv, mem_univ _, hu⟩, A94.sum_sq_triangle wv u vt h97' hvu⟩
  · set cp : ℝ := (Fintype.card (L94.Par k A.κ (m + 2)) : ℝ) with hcp
    set cH : ℝ := (Fintype.card (L94.Tst k {x // x ∈ S}) : ℝ) with hcH
    set cM : ℝ := (Fintype.card {x // x ∈ S} : ℝ) with hcM
    set cJ : ℝ := (Fintype.card (A.Pairs T) : ℝ) with hcJ
    set cK : ℝ := (Fintype.card (Fin k × Fin 3) : ℝ) with hcK
    set BN : ℝ := 9 * (cp + 1) * Real.log ((cH + cM + cJ + 2) * (cK + 1) * (1 + R / (α / 2)))
      with hBNdef
    have hBN : ∀ bv, Real.log (𝒩b bv).card ≤ BN := fun bv => (h𝒩b bv).2
    have ecp : cp = k + (k * A.κ + k * (m + 2)) := by
      simp only [hcp, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have ecH : cH = S.card * k + (S.card * k + S.card * (k * 3 * (k * 3))) := by
      simp only [hcH, L94.Tst, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_coe]; push_cast; ring
    have ecM : cM = S.card := by simp only [hcM, Fintype.card_coe]
    have ecK : cK = k * 3 := by
      simp only [hcK, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have hcp1 : cp + 1 ≤ (m + 5) * k ^ 2 := by rw [ecp]; exact A94.cp_bound hk A.hκ
    have hF1 : cH + cM + cJ + 2 ≤ 50 * k ^ 2 * (T + k) := by
      rw [ecH, ecM]; exact A94.cH_bound hk1 hT hS0 hScard hPcard
    have hBNle : BN ≤ c₂ * k ^ 2 * Pl :=
      A94.count_94 hk1 hT hα0 hα1 hη0 hη hR0 hcp1 hF1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) ecK
    have hcardb : ∀ bv, ((𝒩b bv).card : ℝ) ≤ Real.exp BN := fun bv => by
      rcases Nat.eq_zero_or_pos (𝒩b bv).card with h0 | hpos
      · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
      · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp (hBN bv)
    have hfinal := A94.final_94 (k := k) (by positivity) (by positivity : (0 : ℝ) ≤ α⁻¹ ^ 2)
      hP1 hc₁0 hc₂0 h𝓑log hBNle
    have hRHS0 : 0 ≤ (c₁ + c₂ + 1) * (k ^ 2 + k * α⁻¹ ^ 2) * Pl ^ (c₁ + c₂ + 1) := by positivity
    rcases Nat.eq_zero_or_pos (univ.biUnion 𝒩b).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS0
    have hB1' : 1 ≤ 𝓑.card := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨bv0, -, -⟩ := Finset.mem_biUnion.mp hu
      exact Finset.card_pos.mpr ⟨_, (bv0 0).2⟩
    have h1 : ((univ.biUnion 𝒩b).card : ℝ) ≤ (𝓑.card : ℝ) ^ k * Real.exp BN := by
      calc ((univ.biUnion 𝒩b).card : ℝ) ≤ ∑ bv, ((𝒩b bv).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _bv : Fin k → 𝓑, Real.exp BN := Finset.sum_le_sum fun bv _ => hcardb bv
        _ = (𝓑.card : ℝ) ^ k * Real.exp BN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hBpos : (0 : ℝ) < 𝓑.card := by exact_mod_cast hB1'
    calc Real.log (univ.biUnion 𝒩b).card ≤ Real.log ((𝓑.card : ℝ) ^ k * Real.exp BN) :=
          Real.log_le_log (by exact_mod_cast hpos) h1
      _ = k * Real.log 𝓑.card + BN := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      _ ≤ _ := hfinal

end CapCoreset
end

open CapCoreset
theorem solution (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)) (αref : ℝ)
      (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 →
      0 < η → η < 1 / 2 →
      ∃ 𝒩, IsNet (A.modErrVecs T η ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ Cz * (k ^ 2 + k * α⁻¹ ^ 2) * plog ((T + k) * k / (α * η)) ^ Cz := by
  exact CapCoreset.lemma_9_4 z hz
