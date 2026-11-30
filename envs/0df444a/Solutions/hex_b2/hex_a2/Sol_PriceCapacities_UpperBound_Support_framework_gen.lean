-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.framework_gen
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:20:29.63635+00:00
-- url     : https://prove2.me/submissions/fb4b1fab-3a90-4af9-b51c-fca488cedc24

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_70.hex_76.Thm_PriceCapacities_UpperBound_Support_transfer_lemma
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (transfer_lemma)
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

lemma mass_add (W₁ W₂ : WSet X) : mass (W₁ + W₂) = mass W₁ + mass W₂ := wsum_add _ _ _

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

lemma mass_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) :
    mass (∑ a ∈ s, W a) = ∑ a ∈ s, mass (W a) := wsum_finset_sum _ _ _

end wsum

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

noncomputable def dualObj (W : WSet X) (D : X → ι → ℝ) (h β : ι → ℝ) : ℝ :=
  wsum W (dualF D β) - ∑ i, h i * β i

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
open scoped Pointwise

variable {X : Type*} {ι : Type*} [Fintype ι]

section feasibility

lemma eq_zero_of_mass_eq_zero {W : WSet X} (hW : IsNonneg W) (hm : mass W = 0) (x : X) :
    W x = 0 := by
  by_cases hx : x ∈ W.support
  · rw [mass_eq_sum] at hm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hW y).mp hm x hx
  · exact Finsupp.notMem_support_iff.mp hx

lemma exists_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h) :
    ∃ a, IsAssignment W h a := by
  refine ⟨fun x i => W x * h i / mass W, ?_, ?_, ?_⟩
  · intro x i; exact div_nonneg (mul_nonneg (hW x) (hh.1 i)) (mass_nonneg hW)
  · intro x
    by_cases hm : mass W = 0
    · simp [eq_zero_of_mass_eq_zero hW hm x]
    · rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]; field_simp
  · intro i
    by_cases hm : mass W = 0
    · have : h i = 0 := by
        have := Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
        rw [hh.2, hm] at this
        exact le_antisymm this (hh.1 i)
      simp [this]
    · rw [← Finset.sum_div, ← Finset.sum_mul, ← mass_eq_sum]; field_simp

end feasibility

section weak

variable [Nonempty ι]

lemma assignCost_sub_dualObj {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    assignCost W D a - dualObj W D h β =
      ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) := by
  have h1 : wsum W (dualF D β) = ∑ x ∈ W.support, ∑ i, a x i * dualF D β x := by
    unfold wsum; refine sum_congr rfl fun x _ => ?_; rw [← ha.row x, Finset.sum_mul]
  have h2 : ∑ i, h i * β i = ∑ x ∈ W.support, ∑ i, a x i * β i := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [← ha.col i, Finset.sum_mul]
  unfold dualObj assignCost
  rw [h1, h2]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

lemma weak_duality {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    dualObj W D h β ≤ assignCost W D a := by
  have := assignCost_sub_dualObj ha D β
  have hnn : 0 ≤ ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha.nonneg x i) (by linarith [dualF_le D β x i])
  linarith

lemma dualObj_le_capCost {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) (β : ι → ℝ) : dualObj W D h β ≤ capCost W D h := by
  obtain ⟨a, ha⟩ := exists_assignment hW hh
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact weak_duality ha' D β)

end weak

section primal

end primal

section strong

variable [Nonempty ι]

end strong

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*} [PseudoMetricSpace X]

theorem markov_finite {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω) {a : ℝ} (ha : 0 < a) :
    ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Z ω), p ω ≤ (∑ ω, p ω * Z ω) / a := by
  classical
  rw [le_div_iff₀ ha, Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Z ω), p ω * a
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Z ω), p ω * Z ω :=
        Finset.sum_le_sum fun ω hω =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hp ω)
    _ ≤ ∑ ω, p ω * Z ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun ω _ _ => mul_nonneg (hp ω) (hZ ω)

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*}

noncomputable def expect {L m : ℕ} (p : Fin L → ℝ) (F : (Fin m → Fin L) → WSet X) :
    WSet X :=
  ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) • F ω

lemma prod_sum_single {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1) (g : Fin L → ℝ)
    (b0 : Fin m) :
    ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) * g (ω b0) = ∑ i, p i * g i := by
  classical
  have : ∀ ω : Fin m → Fin L, (∏ b, p (ω b)) * g (ω b0) =
      ∏ b, p (ω b) * (if b = b0 then g (ω b) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ b0]
    simp
  simp_rw [this]
  have hpu := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin L)))
    (fun b i => p i * if b = b0 then g i else 1)
  rw [Fintype.piFinset_univ] at hpu
  rw [← hpu]
  have e : ∀ b, ∑ i, p i * (if b = b0 then g i else 1) =
      if b = b0 then ∑ i, p i * g i else 1 := by
    intro b; split_ifs <;> simp [hp]
  simp_rw [e]
  rw [Finset.prod_ite_eq' Finset.univ b0]
  simp

lemma prod_sum_one {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1) :
    ∑ ω : Fin m → Fin L, ∏ b, p (ω b) = 1 := by
  have hpu := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin L)))
    (fun _ i => p i)
  rw [Fintype.piFinset_univ] at hpu
  rw [← hpu]
  simp [hp]

lemma expect_sum_draws {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1)
    (G : Fin L → WSet X) :
    expect (m := m) p (fun ω => ∑ b, G (ω b)) = (m : ℝ) • ∑ i, p i • G i := by
  classical
  ext x
  simp only [expect, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prod_sum_single p hp (fun i => G i x)]
  simp [Finset.mul_sum]

theorem prop_4_3 (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ)
    {L : ℕ} (t : Fin L → ℝ) (B : Fin L → WSet X) (ht : ∀ s, 0 ≤ t s)
    (hB : ∀ s, IsBalancedPair C r (wsum C r / mass C) (B s))
    (hsum : ∑ s, t s = mass C) (hdec : ∑ s, t s • B s = C) {m : ℕ} (hm : 0 < m) :
    (∀ ω : Fin m → Fin L,
        IsNonneg (clusterSample C B ω) ∧
        mass (clusterSample C B ω) = mass C ∧
        wsum (clusterSample C B ω) r = wsum C r ∧
        (clusterSample C B ω).support ⊆ C.support ∧
        (clusterSample C B ω).support.card ≤ 2 * m) ∧
      expect (fun s => t s / mass C) (clusterSample (m := m) C B) = C := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun ω => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hn.le hm'.le)
      (Finset.sum_nonneg fun b _ => (hB (ω b)).nonneg x)
  · rw [clusterSample, mass_smul, mass_finset_sum]
    simp only [(hB _).mass_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
  · rw [clusterSample, wsum_smul, wsum_finset_sum]
    simp only [(hB _).cost_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · intro x hx
    by_contra hxC
    apply Finsupp.mem_support_iff.mp hx
    simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun b _ => Finsupp.notMem_support_iff.mp
      fun h => hxC ((hB (ω b)).supp_sub h), mul_zero]
  · calc (clusterSample C B ω).support.card
        ≤ (Finset.univ.biUnion fun b => (B (ω b)).support).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_biUnion]
          by_contra hno
          push Not at hno
          apply Finsupp.mem_support_iff.mp hx
          simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
            Finset.sum_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero fun b _ => Finsupp.notMem_support_iff.mp (hno b
            (Finset.mem_univ b)), mul_zero]
      _ ≤ ∑ b, (B (ω b)).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin m, 2 := Finset.sum_le_sum fun b _ => (hB (ω b)).card_le
      _ = 2 * m := by simp [mul_comm]
  · have hp : ∑ s, t s / mass C = 1 := by rw [← Finset.sum_div, hsum, div_self hn.ne']
    have : expect (fun s => t s / mass C) (clusterSample (m := m) C B) =
        (mass C / m) • expect (m := m) (fun s => t s / mass C) (fun ω => ∑ b, B (ω b)) := by
      simp only [expect, clusterSample, Finset.smul_sum, smul_smul, mul_comm]
    rw [this, expect_sum_draws _ hp, smul_smul]
    have e : mass C / m * m = mass C := by field_simp
    rw [e, Finset.smul_sum]
    conv_rhs => rw [← hdec]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1; field_simp

theorem claim_5_1 {L m : ℕ} (p : Fin L → ℝ) (Qω : (Fin m → Fin L) → WSet X)
    (f : X → ℝ) :
    ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) * wsum (Qω ω) f = wsum (expect p Qω) f := by
  rw [expect, wsum_finset_sum]
  simp [wsum_smul]

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

section lipschitz

variable [PseudoMetricSpace X]

end lipschitz

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

end PD83

section proj
variable {d : ℕ}

end proj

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

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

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

end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

end L72

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94

namespace A94

end A94

end CapCoreset
end

section
namespace CapCoreset
open Finset

namespace T55

lemma sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (g : ∀ i, κ i → ℝ) :
    ∑ ω : (∀ i, κ i), ∏ i, g i (ω i) = ∏ i, ∑ w, g i w := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma marg_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (q : ∀ i, κ i → ℝ) (hq : ∀ i, ∑ w, q i w = 1) (j0 : ι) (F : κ j0 → ℝ) :
    ∑ ω : (∀ i, κ i), (∏ i, q i (ω i)) * F (ω j0) = ∑ w, q j0 w * F w := by
  set g : ∀ i, κ i → ℝ := Function.update q j0 (fun w => q j0 w * F w) with hg
  have h1 : ∀ ω : (∀ i, κ i), (∏ i, q i (ω i)) * F (ω j0) = ∏ i, g i (ω i) := by
    intro ω
    have : ∀ i, g i (ω i) = q i (ω i) * (if i = j0 then F (ω j0) else 1) := by
      intro i
      by_cases hi : i = j0
      · subst hi; simp [g]
      · simp [g, Function.update_of_ne hi, hi]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib,
      Finset.prod_ite_eq']
    simp
  have h2 : ∀ i, ∑ w, g i w = if i = j0 then ∑ w, q j0 w * F w else 1 := by
    intro i
    by_cases hi : i = j0
    · subst hi; simp [g]
    · simp [g, Function.update_of_ne hi, hi, hq i]
  simp_rw [h1]
  rw [sum_pi_prod, Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_ite_eq']
  simp

lemma weighted_cs {ι : Type*} (s : Finset ι) (p a w : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hw : ∀ i ∈ s, 0 < w i) (hS : 0 < ∑ i ∈ s, p i * w i) :
    (∑ i ∈ s, p i * a i) ^ 2 ≤ (∑ i ∈ s, p i * w i) * ∑ i ∈ s, p i * (a i ^ 2 / w i) := by
  set S := ∑ i ∈ s, p i * w i
  set X := ∑ i ∈ s, p i * a i
  set c := X / S
  have h0 : 0 ≤ ∑ i ∈ s, p i * ((a i - c * w i) ^ 2 / w i) :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) (div_nonneg (sq_nonneg _) (hw i hi).le)
  have hexp : ∑ i ∈ s, p i * ((a i - c * w i) ^ 2 / w i) =
      ∑ i ∈ s, p i * (a i ^ 2 / w i) - 2 * c * X + c ^ 2 * S := by
    rw [show X = ∑ i ∈ s, p i * a i from rfl, show S = ∑ i ∈ s, p i * w i from rfl,
      mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := (hw i hi).ne'
    field_simp
    ring
  rw [hexp] at h0
  have hc : c * S = X := by simp only [c]; field_simp
  nlinarith

end T55

open T55 in

theorem dudley_fintype (hD : DudleyInequality) : ∃ C : ℝ, 0 < C ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Set (J → ℝ)) (R : ℝ), 0 < R →
      (∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2) → ∀ (L : ℕ) (nets : ℕ → Finset (J → ℝ)),
      (∀ j ≤ L, IsNet V (R / 2 ^ j) (nets j)) →
      radSupSq V ≤ C * (Fintype.card J * (R / 2 ^ L) ^ 2 +
        (∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))) ^ 2) := by
  obtain ⟨C, hC, hDud⟩ := hD
  refine ⟨C, hC, ?_⟩
  intro J _ _ V R hR hV L nets hnets
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let tr : (J → ℝ) → (Fin (Fintype.card J) → ℝ) := fun v => v ∘ e.symm
  have hfull : ∀ j, ∃ M : Finset (J → ℝ), IsNet V (R / 2 ^ j) M ∧ (j ≤ L → M = nets j) := by
    intro j
    by_cases hj : j ≤ L
    · exact ⟨nets j, hnets j hj, fun _ => rfl⟩
    · obtain ⟨M, -, hM⟩ := subspace_net (⊤ : Submodule ℝ (J → ℝ)) (D := Fintype.card J)
        (by simp) hR.le (α := R / 2 ^ j) (by positivity)
      exact ⟨M, fun v hv => hM v trivial (hV v hv), fun h => absurd h hj⟩
  choose M hM hMeq using hfull
  set V' : Set (Fin (Fintype.card J) → ℝ) := tr '' V with hV'def
  have hV' : ∀ v ∈ V', ∑ i, v i ^ 2 ≤ R ^ 2 := by
    rintro _ ⟨v, hv, rfl⟩
    calc ∑ i, tr v i ^ 2 = ∑ s, v s ^ 2 := e.symm.sum_comp (fun s => v s ^ 2)
      _ ≤ R ^ 2 := hV v hv
  have hM' : ∀ j, IsNet V' (R / 2 ^ j) ((M j).image tr) := by
    rintro j _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hvu⟩ := hM j v hv
    refine ⟨tr u, mem_image_of_mem _ hu, ?_⟩
    calc ∑ i, (tr v i - tr u i) ^ 2 = ∑ s, (v s - u s) ^ 2 :=
          e.symm.sum_comp (fun s => (v s - u s) ^ 2)
      _ ≤ _ := hvu
  have hmain := hDud (Fintype.card J) V' R hR hV' (fun j => (M j).image tr) hM' L
  have hrad : radSupSq V = radSupSq V' := by
    unfold radSupSq
    let E2 : (J → Bool) ≃ (Fin (Fintype.card J) → Bool) := e.arrowCongr (Equiv.refl Bool)
    have hcard : (Fintype.card (J → Bool) : ℝ) = Fintype.card (Fin (Fintype.card J) → Bool) := by
      exact_mod_cast Fintype.card_congr E2
    rw [hcard, ← E2.sum_comp]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [hV'def, Set.image_image]
    congr 2
    funext v
    congr 1
    exact (e.symm.sum_comp (fun s => sgn (σ s) * v s)).symm
  have hterm : ∀ j ∈ range (L + 1),
      R / 2 ^ j * Real.sqrt (Real.log (2 * ((M j).image tr).card)) ≤
        R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [← hMeq j hjL]
    have hc : (((M j).image tr).card : ℝ) ≤ (M j).card := by exact_mod_cast card_image_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    rcases Nat.eq_zero_or_pos ((M j).image tr).card with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
      have : (2 : ℝ) * (M j).card = ((2 * (M j).card : ℕ) : ℝ) := by push_cast; ring
      rw [this]; exact Real.log_natCast_nonneg _
    · have : (0 : ℝ) < ((M j).image tr).card := by exact_mod_cast hpos
      exact Real.log_le_log (by positivity) (by linarith)
  have hS1 : 0 ≤ ∑ j ∈ range (L + 1),
      R / 2 ^ j * Real.sqrt (Real.log (2 * ((M j).image tr).card)) :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ hS1 (sum_le_sum hterm) 2
  rw [hrad]
  refine hmain.trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma t_nonneg (j : Fin A.κ) (l : Fin (A.L j)) : 0 ≤ A.t j l :=
  (A.selected_spec j).1 l

lemma t_sum (j : Fin A.κ) : ∑ l, A.t j l = mass (A.part j) :=
  (A.selected_spec j).2.2.1

lemma dec_sum (j : Fin A.κ) : ∑ l, A.t j l • A.B j l = A.part j := by
  have h := (A.selected_spec j).2.2.2
  have hn := (A.mass_pos j).ne'
  have h2 := congrArg (fun W => mass (A.part j) • W) h
  simp only [smul_sum, smul_smul] at h2
  rw [mul_inv_cancel₀ hn, one_smul] at h2
  rw [← h2]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  change A.t j l = mass (A.part j) * (A.t j l / mass (A.part j))
  field_simp

lemma q_sum (T : ℝ) (j : Fin A.κ) :
    ∑ w : Fin (A.m T j) → Fin (A.L j), ∏ b, A.t j (w b) / mass (A.part j) = 1 :=
  prod_sum_one _ (by rw [← sum_div, A.t_sum, div_self (A.mass_pos j).ne'])

lemma prob_nonneg (T : ℝ) (ω : A.Ω T) : 0 ≤ A.prob T ω :=
  prod_nonneg fun j _ => prod_nonneg fun _ _ => div_nonneg (A.t_nonneg _ _) (A.mass_pos j).le

lemma sum_prob (T : ℝ) : ∑ ω, A.prob T ω = 1 := by
  calc ∑ ω, A.prob T ω = ∏ j, ∑ w : Fin (A.m T j) → Fin (A.L j),
        ∏ b, A.t j (w b) / mass (A.part j) :=
        T55.sum_pi_prod (fun j (w : Fin (A.m T j) → Fin (A.L j)) =>
          ∏ b, A.t j (w b) / mass (A.part j))
    _ = 1 := prod_eq_one fun j _ => A.q_sum T j

lemma marg_cluster (T : ℝ) (j0 : Fin A.κ) (F : (Fin (A.m T j0) → Fin (A.L j0)) → ℝ) :
    ∑ ω, A.prob T ω * F (ω j0) =
      ∑ w, (∏ b, A.t j0 (w b) / mass (A.part j0)) * F w :=
  T55.marg_pi (fun j (w : Fin (A.m T j) → Fin (A.L j)) => ∏ b, A.t j (w b) / mass (A.part j))
    (A.q_sum T) j0 F

lemma m_pos' {T : ℝ} (hT : 0 < T) (j : Fin A.κ) : 0 < A.m T j :=
  Nat.ceil_pos.2 (div_pos (mul_pos hT (A.Φ_pos j)) (A.Φtot_pos_of j))

lemma cluster_props {T : ℝ} (hT : 0 < T) (j : Fin A.κ) :
    (∀ ω : Fin (A.m T j) → Fin (A.L j),
        IsNonneg (clusterSample (A.part j) (A.B j) ω) ∧
        mass (clusterSample (A.part j) (A.B j) ω) = mass (A.part j) ∧
        wsum (clusterSample (A.part j) (A.B j) ω) (A.rz j) = wsum (A.part j) (A.rz j) ∧
        (clusterSample (A.part j) (A.B j) ω).support ⊆ (A.part j).support ∧
        (clusterSample (A.part j) (A.B j) ω).support.card ≤ 2 * A.m T j) ∧
      expect (fun s => A.t j s / mass (A.part j))
        (clusterSample (m := A.m T j) (A.part j) (A.B j)) = A.part j :=
  prop_4_3 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j) (A.t j) (A.B j) (A.t_nonneg j)
    (fun l => (A.selected_spec j).2.1 l) (A.t_sum j) (A.dec_sum j)
    (A.m_pos' hT j)

lemma sample_nonneg {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : IsNonneg (A.sample T ω) := fun x => by
  simp only [sample, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact add_nonneg (A.retained_nonneg x)
    (sum_nonneg fun j _ => ((A.cluster_props hT j).1 (ω j)).1 x)

lemma sample_mass {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : mass (A.sample T ω) = mass P := by
  conv_rhs => rw [← A.sum_eq]
  rw [sample, mass_add, mass_add, mass_finset_sum, mass_finset_sum]
  congr 1
  exact sum_congr rfl fun j _ => ((A.cluster_props hT j).1 (ω j)).2.1

lemma unbiased {T : ℝ} (hT : 0 < T) (g : X → ℝ) :
    ∑ ω, A.prob T ω * wsum (A.sample T ω) g = wsum P g := by
  have hc : ∀ j, ∑ w : Fin (A.m T j) → Fin (A.L j), (∏ b, A.t j (w b) / mass (A.part j)) *
      wsum (clusterSample (A.part j) (A.B j) w) g = wsum (A.part j) g := fun j => by
    rw [claim_5_1 (fun l => A.t j l / mass (A.part j)), (A.cluster_props hT j).2]
  calc ∑ ω, A.prob T ω * wsum (A.sample T ω) g
      = ∑ ω, (A.prob T ω * wsum A.retained g +
          ∑ j, A.prob T ω * wsum (clusterSample (A.part j) (A.B j) (ω j)) g) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [sample, wsum_add, wsum_finset_sum, mul_add, mul_sum]
    _ = wsum A.retained g + ∑ j, wsum (A.part j) g := by
        rw [sum_add_distrib, ← sum_mul, A.sum_prob, one_mul, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [A.marg_cluster T j (fun w => wsum (clusterSample (A.part j) (A.B j) w) g)]
        exact hc j
    _ = wsum P g := by
        conv_rhs => rw [← A.sum_eq]
        rw [wsum_add, wsum_finset_sum]

def sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) : A.Ω T :=
  fun j b => if σ ⟨j, b⟩ then ω j b else ω' j b

lemma sw_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    A.sw T σ (A.sw T σ ω ω') (A.sw T σ ω' ω) = ω := by
  funext j b
  simp only [sw]
  split_ifs <;> rfl

lemma pair_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) (s : A.Pairs T) :
    A.pair T (A.sw T σ ω ω') s = if σ s then A.pair T ω s else A.pair T ω' s := by
  obtain ⟨j, b⟩ := s
  by_cases h : σ ⟨j, b⟩ <;> simp [pair, sw, h]

lemma prob_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    A.prob T (A.sw T σ ω ω') * A.prob T (A.sw T σ ω' ω) = A.prob T ω * A.prob T ω' := by
  simp only [prob, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => prod_congr rfl fun b _ => ?_
  simp only [sw]
  split_ifs <;> ring

lemma wsum_sample_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) (g : X → ℝ) :
    wsum (A.sample T (A.sw T σ ω ω')) g + wsum (A.sample T (A.sw T σ ω' ω)) g =
      wsum (A.sample T ω) g + wsum (A.sample T ω') g := by
  have e := fun x => A.sum_pair_wsum T x g
  have h1 := e (A.sw T σ ω ω')
  have h2 := e (A.sw T σ ω' ω)
  have h3 := e ω
  have h4 := e ω'
  have hs : ∑ s, wsum (A.pair T (A.sw T σ ω ω') s) g + ∑ s, wsum (A.pair T (A.sw T σ ω' ω) s) g
      = ∑ s, wsum (A.pair T ω s) g + ∑ s, wsum (A.pair T ω' s) g := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [A.pair_sw, A.pair_sw]
    split_ifs <;> ring
  linarith

lemma errVec_sw {ι : Type*} [Fintype ι] [Nonempty ι] (T η : ℝ) (σ : A.Pairs T → Bool)
    (ω ω' : A.Ω T) (D : X → ι → ℝ) (β : ι → ℝ) (s : A.Pairs T) :
    A.errVec T η (A.sw T σ ω ω') (A.sw T σ ω' ω) D β s = sgn (σ s) * A.errVec T η ω ω' D β s := by
  have hden : A.Φtot + wsum (A.sample T (A.sw T σ ω ω')) (assignL D β) +
      wsum (A.sample T (A.sw T σ ω' ω)) (assignL D β) =
      A.Φtot + wsum (A.sample T ω) (assignL D β) + wsum (A.sample T ω') (assignL D β) := by
    rw [add_assoc, A.wsum_sample_sw, ← add_assoc]
  simp only [errVec]
  rw [hden, A.pair_sw, A.pair_sw]
  by_cases h : σ s <;> simp [h, sgn] <;> ring

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k 1 P αref)

lemma sq_signed_le {J : Type*} [Fintype J] (σ : J → Bool) (v : J → ℝ) :
    (∑ s, sgn (σ s) * v s) ^ 2 ≤ Fintype.card J * ∑ s, v s ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun s => sgn (σ s)) v
  have h1 : ∑ s, sgn (σ s) ^ 2 = Fintype.card J := by
    simp only [sq, sgn_mul_self, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rwa [h1] at h

lemma sgn_true : sgn true = 1 := by simp [sgn]

end RefClustering

namespace T55

lemma log4_gt : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma log3_gt : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma log16_lt : Real.log 16 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← h3]
  norm_num at h2 ⊢
  linarith

lemma plog_ge_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ plog T := by
  have : Real.log 3 ≤ plog T := Real.log_le_log (by norm_num) (by linarith)
  linarith [log3_gt]

lemma L_bound (L : ℕ) {T : ℝ} (hT : 1 ≤ T) (hL : (4 : ℝ) ^ L ≤ 16 * T) :
    (L : ℝ) + 1 ≤ 5 * plog T := by
  have h1 : (L : ℝ) * Real.log 4 ≤ Real.log 16 + Real.log T := by
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) hL
  have h2 : Real.log T ≤ plog T := Real.log_le_log (by linarith) (by linarith)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h3 : (L : ℝ) ≤ L * Real.log 4 := by nlinarith [log4_gt]
  linarith [log16_lt, plog_ge_one hT]

end T55

namespace T55

lemma markov_arith {K B pl ε αr T : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hpl : 0 ≤ pl) (hT0 : 0 < T)
    (hε : 0 < ε) (hαr : 1 ≤ αr) (hTm : 128 * K * αr ^ 2 * B * ε⁻¹ ^ 2 * pl ≤ T) :
    1 / T * (K * B * pl) ≤ 1 / 2 * (ε / (8 * αr)) ^ 2 := by
  have h1 : 128 * K * αr ^ 2 * B * pl ≤ T * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right hTm (sq_nonneg ε)
    have e : 128 * K * αr ^ 2 * B * ε⁻¹ ^ 2 * pl * ε ^ 2 = 128 * K * αr ^ 2 * B * pl := by
      field_simp
    linarith
  have hαr0 : 0 < αr := by linarith
  have e2 : 1 / 2 * (ε / (8 * αr)) ^ 2 = ε ^ 2 / (128 * αr ^ 2) := by field_simp; ring
  rw [e2, one_div_mul_eq_div, div_le_div_iff₀ hT0 (by positivity)]
  linarith

lemma dual_arith {d Z θ Φ O lP lQ αr e : ℝ} (hd : d ^ 2 ≤ Z * (Φ * (Φ + lP + lQ)))
    (hZ : Z < θ) (hθ : θ = (e / (8 * αr)) ^ 2) (hΦ : 0 < Φ) (hO : 0 < O) (hΦO : Φ ≤ αr * O)
    (hαr : 1 ≤ αr) (hlP : 0 ≤ lP) (hlQ : 0 ≤ lQ) (he : 0 < e) :
    |d| ≤ e / 8 * Real.sqrt (O * (O + lP + lQ)) := by
  have hαr0 : 0 < αr := by linarith
  have hpos : 0 ≤ Φ * (Φ + lP + lQ) := by positivity
  have h1 : Φ * (Φ + lP + lQ) ≤ αr ^ 2 * (O * (O + lP + lQ)) := by
    have ha : Φ + lP + lQ ≤ αr * (O + lP + lQ) := by nlinarith
    calc Φ * (Φ + lP + lQ) ≤ (αr * O) * (αr * (O + lP + lQ)) :=
          mul_le_mul hΦO ha (by positivity) (by positivity)
      _ = αr ^ 2 * (O * (O + lP + lQ)) := by ring
  have h2 : d ^ 2 ≤ (e / 8) ^ 2 * (O * (O + lP + lQ)) := by
    have h3 : Z * (Φ * (Φ + lP + lQ)) ≤ θ * (Φ * (Φ + lP + lQ)) :=
      mul_le_mul_of_nonneg_right hZ.le hpos
    have h4 : θ * (Φ * (Φ + lP + lQ)) ≤ θ * (αr ^ 2 * (O * (O + lP + lQ))) :=
      mul_le_mul_of_nonneg_left h1 (by rw [hθ]; positivity)
    have e5 : θ * (αr ^ 2 * (O * (O + lP + lQ))) = (e / 8) ^ 2 * (O * (O + lP + lQ)) := by
      rw [hθ]; field_simp
    linarith
  calc |d| ≤ Real.sqrt ((e / 8) ^ 2 * (O * (O + lP + lQ))) := Real.abs_le_sqrt h2
    _ = e / 8 * Real.sqrt (O * (O + lP + lQ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end T55

end CapCoreset
end

section
namespace CapCoreset

open Finset

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

noncomputable def gY (T η : ℝ) (D : (Fin k → X) → X → Fin k → ℝ) (σ : A.Pairs T → Bool)
    (ω ω' : A.Ω T) : ℝ :=
  sSup ((fun v : A.Pairs T → ℝ => (∑ s, sgn (σ s) * v s) ^ 2) '' A.gVecs T η D ω ω')

variable {T η : ℝ} {D : (Fin k → X) → X → Fin k → ℝ}

lemma gY_bdd {R : ℝ} (hR : ∀ ω ω' C β, ∑ s, (A.errVec T η ω ω' (D C) β s) ^ 2 ≤ R)
    (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    BddAbove ((fun v : A.Pairs T → ℝ => (∑ s, sgn (σ s) * v s) ^ 2) '' A.gVecs T η D ω ω') := by
  refine ⟨Fintype.card (A.Pairs T) * R, ?_⟩
  rintro _ ⟨v, ⟨C, β, rfl⟩, rfl⟩
  exact (sq_signed_le σ _).trans (mul_le_mul_of_nonneg_left (hR ω ω' C β) (Nat.cast_nonneg _))

lemma le_gY {R : ℝ} (hR : ∀ ω ω' C β, ∑ s, (A.errVec T η ω ω' (D C) β s) ^ 2 ≤ R)
    (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) (C : Fin k → X) (β : Fin k → ℝ) :
    (∑ s, sgn (σ s) * A.errVec T η ω ω' (D C) β s) ^ 2 ≤ A.gY T η D σ ω ω' :=
  le_csSup (A.gY_bdd hR σ ω ω') ⟨_, ⟨C, β, rfl⟩, rfl⟩

lemma gY_nonneg (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) : 0 ≤ A.gY T η D σ ω ω' :=
  Real.sSup_nonneg (by rintro _ ⟨v, _, rfl⟩; positivity)

lemma gY_sw (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    A.gY T η D (fun _ => true) (A.sw T σ ω ω') (A.sw T σ ω' ω) = A.gY T η D σ ω ω' := by
  have hset : A.gVecs T η D (A.sw T σ ω ω') (A.sw T σ ω' ω) =
      (fun v s => sgn (σ s) * v s) '' A.gVecs T η D ω ω' := by
    ext v
    constructor
    · rintro ⟨C, β, rfl⟩
      exact ⟨_, ⟨C, β, rfl⟩, funext fun s => (A.errVec_sw T η σ ω ω' _ β s).symm⟩
    · rintro ⟨_, ⟨C, β, rfl⟩, rfl⟩
      exact ⟨C, β, funext fun s => (A.errVec_sw T η σ ω ω' _ β s).symm⟩
  unfold gY
  rw [hset, Set.image_image]
  congr 2
  funext v
  simp only [sgn_true, one_mul]

lemma g_sym_sum (σ : A.Pairs T → Bool) :
    ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.gY T η D (fun _ => true) x.1 x.2 =
      ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.gY T η D σ x.1 x.2 := by
  let e : Equiv.Perm (A.Ω T × A.Ω T) :=
    Function.Involutive.toPerm (fun x => (A.sw T σ x.1 x.2, A.sw T σ x.2 x.1))
      (fun x => Prod.ext (A.sw_sw T σ x.1 x.2) (A.sw_sw T σ x.2 x.1))
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  change A.prob T (A.sw T σ x.1 x.2) * A.prob T (A.sw T σ x.2 x.1) * A.gY T η D (fun _ => true) (A.sw T σ x.1 x.2) (A.sw T σ x.2 x.1) = _
  rw [A.gY_sw, A.prob_sw]

lemma g_sum_eq_rad :
    ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.gY T η D (fun _ => true) x.1 x.2 =
      ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * radSupSq (A.gVecs T η D x.1 x.2) := by
  have hr : ∀ x : A.Ω T × A.Ω T, radSupSq (A.gVecs T η D x.1 x.2) =
      (∑ σ, A.gY T η D σ x.1 x.2) / (Fintype.card (A.Pairs T → Bool) : ℝ) := fun x => rfl
  have hc : (0 : ℝ) < Fintype.card (A.Pairs T → Bool) := by exact_mod_cast Fintype.card_pos
  simp_rw [hr]
  calc ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.gY T η D (fun _ => true) x.1 x.2
      = (∑ σ : A.Pairs T → Bool, ∑ x : A.Ω T × A.Ω T,
          A.prob T x.1 * A.prob T x.2 * A.gY T η D (fun _ => true) x.1 x.2) /
            (Fintype.card (A.Pairs T → Bool) : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
    _ = (∑ σ : A.Pairs T → Bool, ∑ x : A.Ω T × A.Ω T,
          A.prob T x.1 * A.prob T x.2 * A.gY T η D σ x.1 x.2) /
            (Fintype.card (A.Pairs T → Bool) : ℝ) := by
        rw [sum_congr rfl fun σ _ => A.g_sym_sum σ]
    _ = _ := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, mul_div_assoc]

lemma g_errVec_sum (ω ω' : A.Ω T) (E : X → Fin k → ℝ) (β : Fin k → ℝ) :
    ∑ s, A.errVec T η ω ω' E β s =
      (wsum (A.sample T ω) (dualF E β) - wsum (A.sample T ω') (dualF E β)) /
      Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL E β) +
        wsum (A.sample T ω') (assignL E β)) / (T * η ^ (z - 2))) := by
  simp only [errVec]
  rw [← sum_div, sum_sub_distrib, A.sum_pair_wsum, A.sum_pair_wsum]
  ring

lemma g_ratio_le (hT : 0 < T) (hη : 0 < η) (hΦ : 0 < A.Φtot) (ω : A.Ω T)
    (E : X → Fin k → ℝ) (hE : ∀ x i, 0 ≤ E x i) (β : Fin k → ℝ) :
    (wsum (A.sample T ω) (dualF E β) - wsum P (dualF E β)) ^ 2 ≤
      (1 / (T * η ^ (z - 2)) * ∑ ω', A.prob T ω' * (∑ s, A.errVec T η ω ω' E β s) ^ 2) *
        (A.Φtot * (A.Φtot + wsum P (assignL E β) + wsum (A.sample T ω) (assignL E β))) := by
  set F := dualF E β with hF
  set ℓ := assignL E β with hℓ
  set Te := T * η ^ (z - 2) with hTe
  have hTe0 : 0 < Te := by positivity
  have hS' : ∀ ω', 0 ≤ wsum (A.sample T ω') ℓ := fun ω' =>
    wsum_nonneg (A.sample_nonneg hT ω') fun x _ => assignL_nonneg hE β x
  have hS := hS' ω
  have hw : ∀ ω' ∈ (univ : Finset (A.Ω T)),
      0 < A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ :=
    fun ω' _ => by linarith [hS' ω']
  have hsp := A.sum_prob T
  have hPℓ : wsum P ℓ = ∑ ω', A.prob T ω' * wsum (A.sample T ω') ℓ := (A.unbiased hT ℓ).symm
  have hPF : wsum P F = ∑ ω', A.prob T ω' * wsum (A.sample T ω') F := (A.unbiased hT F).symm
  have hsum_w : ∑ ω', A.prob T ω' * (A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ)
      = A.Φtot + wsum (A.sample T ω) ℓ + wsum P ℓ := by
    rw [hPℓ]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hsp, one_mul]
  have hsum_a : ∑ ω', A.prob T ω' * (wsum (A.sample T ω) F - wsum (A.sample T ω') F)
      = wsum (A.sample T ω) F - wsum P F := by
    rw [hPF]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsp, one_mul]
  have hPl0 : 0 ≤ wsum P ℓ := by
    rw [hPℓ]; exact sum_nonneg fun ω' _ => mul_nonneg (A.prob_nonneg T ω') (hS' ω')
  have hpos : 0 < ∑ ω', A.prob T ω' *
      (A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ) := by
    rw [hsum_w]; linarith
  have hcs := T55.weighted_cs univ (A.prob T)
    (fun ω' => wsum (A.sample T ω) F - wsum (A.sample T ω') F)
    (fun ω' => A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ)
    (fun ω' _ => A.prob_nonneg T ω') hw hpos
  try simp only at hcs
  rw [hsum_a, hsum_w] at hcs
  have hterm : ∀ ω', 1 / Te * (A.prob T ω' * (∑ s, A.errVec T η ω ω' E β s) ^ 2) =
      A.prob T ω' * ((wsum (A.sample T ω) F - wsum (A.sample T ω') F) ^ 2 /
        (A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ)) / A.Φtot := by
    intro ω'
    have hw' := hw ω' (mem_univ _)
    rw [A.g_errVec_sum, div_pow, Real.sq_sqrt (by positivity)]
    simp only [← hF, ← hℓ, ← hTe]
    field_simp
  rw [mul_sum, sum_congr rfl fun ω' _ => hterm ω', ← sum_div]
  rw [div_mul_eq_mul_div, le_div_iff₀ hΦ]
  nlinarith

end RefClustering

namespace T55

lemma isNet_mono {J : Type*} [Fintype J] {V : Set (J → ℝ)} {a b : ℝ} {N : Finset (J → ℝ)}
    (h : IsNet V a N) (hab : a ^ 2 ≤ b ^ 2) : IsNet V b N := fun v hv => by
  obtain ⟨u, hu, hd⟩ := h v hv
  exact ⟨u, hu, hd.trans hab⟩

lemma term_bound' {α B : ℝ} {c : ℕ} (hα : 0 < α) (hB : 1 ≤ B) (hα2 : α ≤ 2 * Real.sqrt B)
    (hc : Real.log c ≤ B / α ^ 2) : α * Real.sqrt (Real.log (2 * c)) ≤ 3 * Real.sqrt B := by
  have hlog : Real.log (2 * c) ≤ 1 + B / α ^ 2 := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero, Real.log_zero]; positivity
    · have : (0 : ℝ) < c := by exact_mod_cast hpos
      rw [Real.log_mul (by norm_num) this.ne']
      linarith [Real.log_two_lt_d9]
  have hsB : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB
  have e : (1 + Real.sqrt B / α) ^ 2 = 1 + 2 * (Real.sqrt B / α) + B / α ^ 2 := by
    rw [add_sq, div_pow, Real.sq_sqrt (by linarith)]; ring
  have hsq : Real.sqrt (Real.log (2 * c)) ≤ 1 + Real.sqrt B / α := by
    calc Real.sqrt (Real.log (2 * c)) ≤ Real.sqrt ((1 + Real.sqrt B / α) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [e]
          have : 0 ≤ Real.sqrt B / α := by positivity
          linarith
      _ = 1 + Real.sqrt B / α := Real.sqrt_sq (by positivity)
  calc α * Real.sqrt (Real.log (2 * c)) ≤ α * (1 + Real.sqrt B / α) :=
        mul_le_mul_of_nonneg_left hsq hα.le
    _ = α + Real.sqrt B := by field_simp
    _ ≤ 3 * Real.sqrt B := by linarith

end T55

open T55 in

theorem rad_bound_gen (hD : DudleyInequality) :
    ∃ K : ℝ, 0 < K ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Set (J → ℝ))
      (R b Λ T : ℝ), 1 ≤ R → 1 ≤ b → 1 ≤ Λ → 1 ≤ T → (Fintype.card J : ℝ) ≤ 2 * T →
      (∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2) →
      (∀ α : ℝ, 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
        ∃ N : Finset (J → ℝ), IsNet V α N ∧ Real.log N.card ≤ b * Λ / α ^ 2) →
      radSupSq V ≤ K * (R ^ 2 * (b * Λ)) * plog T ^ 2 := by
  obtain ⟨K0, hK0, hDud⟩ := dudley_fintype hD
  refine ⟨227 * K0, by positivity, ?_⟩
  intro J _ _ V R b Λ T hR hb hΛ hT1 hcard hV hcov
  have hT0 : 0 < T := by linarith
  have hbΛ : 1 ≤ b * Λ := one_le_mul_of_one_le_of_one_le hb hΛ
  set B : ℝ := R ^ 2 * (b * Λ) with hBdef
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hR2 hbΛ
  have hRB : R ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith only [hR2, hbΛ]
  set L := Nat.log 4 ⌊4 * T⌋₊ with hLdef
  have hfl : ⌊4 * T⌋₊ ≠ 0 := (Nat.floor_pos.2 (by linarith)).ne'
  have h4L : (4 : ℝ) ^ L ≤ 4 * T := by
    have := Nat.pow_log_le_self 4 hfl
    calc (4 : ℝ) ^ L = ((4 ^ L : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊4 * T⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ 4 * T := Nat.floor_le (by positivity)
  have h4L' : T < (4 : ℝ) ^ L := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) ⌊4 * T⌋₊
    have h2 : ((⌊4 * T⌋₊ : ℕ) : ℝ) + 1 ≤ ((4 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast this
    have h3 := Nat.lt_floor_add_one (4 * T)
    push_cast at h2
    rw [pow_succ] at h2
    linarith
  have hsq4 : ∀ j : ℕ, (R / 2 ^ j) ^ 2 = R ^ 2 / 4 ^ j := fun j => by
    rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  have hnets : ∀ j, ∃ N : Finset (J → ℝ), j ≤ L →
      IsNet V (R / 2 ^ j) N ∧ Real.log N.card ≤ B / (R / 2 ^ j) ^ 2 := by
    intro j
    by_cases hjL : j ≤ L
    · have hαj0 : 0 < R / 2 ^ j := by positivity
      have hαjR : R / 2 ^ j ≤ R := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      have hαR2 : (R / 2 ^ j) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hαj0.le hαjR 2
      rcases le_or_gt (R / 2 ^ j) 1 with h1 | h1
      · have hα2 : (4 * T)⁻¹ ≤ (R / 2 ^ j) ^ 2 := by
          rw [hsq4]
          calc (4 * T)⁻¹ = 1 / (4 * T) := by ring
            _ ≤ 1 / 4 ^ L := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4L
            _ ≤ 1 / 4 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (pow_le_pow_right₀ (by norm_num) hjL)
            _ ≤ R ^ 2 / 4 ^ j := div_le_div_of_nonneg_right hR2 (by positivity)
        obtain ⟨N, hN1, hN2⟩ := hcov (R / 2 ^ j) hαj0 hα2 h1
        refine ⟨N, fun _ => ⟨hN1, hN2.trans ?_⟩⟩
        exact div_le_div_of_nonneg_right (by nlinarith only [hR2, hbΛ]) (by positivity)
      · have hα2 : (4 * T)⁻¹ ≤ (1 : ℝ) ^ 2 := by
          rw [one_pow, inv_le_one₀ (by positivity)]; linarith
        obtain ⟨N, hN1, hN2⟩ := hcov 1 one_pos hα2 le_rfl
        refine ⟨N, fun _ => ⟨isNet_mono hN1 (by nlinarith only [h1]), hN2.trans ?_⟩⟩
        rw [one_pow, div_one, le_div_iff₀ (by positivity)]
        calc b * Λ * (R / 2 ^ j) ^ 2 ≤ b * Λ * R ^ 2 :=
              mul_le_mul_of_nonneg_left hαR2 (by linarith)
          _ = B := by rw [hBdef]; ring
    · exact ⟨∅, fun h => absurd h hjL⟩
  choose nets hnets using hnets
  have hDd := hDud J V R (by linarith) hV L nets (fun j hj => (hnets j hj).1)
  have hterm : ∀ j ∈ range (L + 1),
      R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) ≤ 3 * Real.sqrt B := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hαjR : R / 2 ^ j ≤ R := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    exact term_bound' (by positivity) hB (by linarith [Real.sqrt_nonneg B]) (hnets j hjL).2
  have hsum : ∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))
      ≤ ((L : ℝ) + 1) * (3 * Real.sqrt B) := by
    have := sum_le_sum hterm
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have hS0 : 0 ≤ ∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hfirst : (Fintype.card J : ℝ) * (R / 2 ^ L) ^ 2 ≤ 2 * B := by
    rw [hsq4]
    have h4 : (0 : ℝ) < 4 ^ L := by positivity
    rw [mul_div_assoc', div_le_iff₀ h4]
    have : (Fintype.card J : ℝ) * R ^ 2 ≤ 2 * T * R ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : 2 * T * R ^ 2 ≤ 2 * B * 4 ^ L := by
      have : R ^ 2 ≤ B := by rw [hBdef]; nlinarith only [hR2, hbΛ]
      nlinarith only [this, h4L', hT0, hR2]
    linarith
  have hLb := L_bound L hT1 (by linarith)
  have hpl := plog_ge_one hT1
  have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
  have hS2 : (∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))) ^ 2
      ≤ (((L : ℝ) + 1) * (3 * Real.sqrt B)) ^ 2 := pow_le_pow_left₀ hS0 hsum 2
  have e : (((L : ℝ) + 1) * (3 * Real.sqrt B)) ^ 2 = 9 * ((L : ℝ) + 1) ^ 2 * B := by
    rw [mul_pow, mul_pow, hsB]; ring
  have hL0 : (0:ℝ) ≤ (L : ℝ) + 1 := by positivity
  have hL2 : ((L : ℝ) + 1) ^ 2 ≤ 25 * plog T ^ 2 := by nlinarith only [hLb, hL0]
  have hp2 : 1 ≤ plog T ^ 2 := one_le_pow₀ hpl
  have htot : (Fintype.card J : ℝ) * (R / 2 ^ L) ^ 2 +
      (∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))) ^ 2 ≤
      227 * B * plog T ^ 2 := by
    have : 9 * ((L : ℝ) + 1) ^ 2 * B ≤ 225 * plog T ^ 2 * B :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2B : 2 * B ≤ 2 * B * plog T ^ 2 := le_mul_of_one_le_right (by linarith) hp2
    nlinarith only [this, h2B, hfirst, hS2, e]
  calc radSupSq V ≤ K0 * ((Fintype.card J : ℝ) * (R / 2 ^ L) ^ 2 +
        (∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))) ^ 2) := hDd
    _ ≤ K0 * (227 * B * plog T ^ 2) := mul_le_mul_of_nonneg_left htot hK0.le
    _ = 227 * K0 * B * plog T ^ 2 := by ring

lemma capCost_nonneg_g {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι] {W : WSet X}
    (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h) {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) :
    0 ≤ capCost W D h := by
  refine le_trans ?_ (dualObj_le_capCost hW hh D 0)
  unfold dualObj
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
  refine wsum_nonneg hW fun x _ => ?_
  unfold dualF
  exact (le_inf'_iff _ _).2 fun i _ => by simpa using hD x i

open Classical T55 in
set_option maxHeartbeats 1000000 in

theorem framework_gen (hDudley : DudleyInequality) (αM : ℝ) (hαM : 1 ≤ αM) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [PseudoMetricSpace X] (k z : ℕ) [NeZero k] (P : WSet X) (αref : ℝ)
      (A : RefClustering k z P αref) (D : (Fin k → X) → X → Fin k → ℝ)
      (R b Λ ε η T OPT : ℝ),
      IsNonneg P → (∀ C x i, 0 ≤ D C x i) → 1 ≤ R → 1 ≤ b → 1 ≤ Λ → 0 < ε → ε < 1 / 2 →
      0 < η → 0 < OPT → (∀ C, OPT ≤ uncCost P (D C)) → A.Φtot ≤ αM * OPT →
      1 ≤ T → (k : ℝ) ≤ T →
      C * R ^ 2 * (b * Λ) * ε⁻¹ ^ 2 * plog T ^ 2 ≤ T * η ^ (z - 2) →
      (∀ ω ω' C β, ∑ s, (A.errVec T η ω ω' (D C) β s) ^ 2 ≤ R ^ 2) →
      (∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
        ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.gVecs T η D ω ω') α N ∧
          Real.log N.card ≤ b * Λ / α ^ 2) →
      1 / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∀ (C : Fin k → X) (h : Fin k → ℝ),
          IsLoad P h →
          |capCost (A.sample T ω) (D C) h - capCost P (D C) h| ≤ ε * capCost P (D C) h),
        A.prob T ω := by
  obtain ⟨K, hK, hrad⟩ := rad_bound_gen hDudley
  refine ⟨128 * K * αM ^ 2, by positivity, ?_⟩
  intro X _ k z _ P αref A D R b Λ ε η T OPT hP hD hR hb hΛ hε hε2 hη hOPT hOPTle hΦle hT1
    hTk hT hRv hcov
  have hT0 : 0 < T := by linarith
  have hB : 1 ≤ b * Λ := one_le_mul_of_one_le_of_one_le hb hΛ
  set Te : ℝ := T * η ^ (z - 2) with hTedef
  have hTe : 0 < Te := by positivity

  by_cases hκ : A.κ = 0
  · haveI : IsEmpty (Fin A.κ) := ⟨fun j => by have := j.isLt; omega⟩
    have hsP : ∀ ω, A.sample T ω = P := by
      intro ω
      conv_rhs => rw [← A.sum_eq]
      simp [RefClustering.sample]
    have hcore : ∀ ω, ∀ (C : Fin k → X) (h : Fin k → ℝ), IsLoad P h →
        |capCost (A.sample T ω) (D C) h - capCost P (D C) h| ≤ ε * capCost P (D C) h := by
      intro ω C h hh
      rw [hsP ω, sub_self, abs_zero]
      exact mul_nonneg hε.le (capCost_nonneg_g hP hh (hD C))
    rw [filter_true_of_mem (fun ω _ => hcore ω), A.sum_prob]
    norm_num
  have hκpos : 0 < A.κ := Nat.pos_of_ne_zero hκ
  have hΦ := A.Φtot_pos_of ⟨0, hκpos⟩
  set Z2 : A.Ω T → ℝ := fun ω =>
    1 / Te * ∑ ω', A.prob T ω' * A.gY T η D (fun _ => true) ω ω' with hZ2
  have hZ2nn : ∀ ω, 0 ≤ Z2 ω := fun ω => mul_nonneg (by positivity)
    (sum_nonneg fun ω' _ => mul_nonneg (A.prob_nonneg T ω') (A.gY_nonneg _ ω ω'))
  have hratio : ∀ ω (C : Fin k → X) (β : Fin k → ℝ),
      (wsum (A.sample T ω) (dualF (D C) β) - wsum P (dualF (D C) β)) ^ 2 ≤
        Z2 ω * (A.Φtot * (A.Φtot + wsum P (assignL (D C) β) +
          wsum (A.sample T ω) (assignL (D C) β))) := by
    intro ω C β
    have hlP : 0 ≤ wsum P (assignL (D C) β) :=
      wsum_nonneg hP fun x _ => assignL_nonneg (hD C) β x
    have hlQ : 0 ≤ wsum (A.sample T ω) (assignL (D C) β) :=
      wsum_nonneg (A.sample_nonneg hT0 ω) fun x _ => assignL_nonneg (hD C) β x
    refine (A.g_ratio_le hT0 hη hΦ ω (D C) (hD C) β).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ (A.prob_nonneg T ω')
    have := A.le_gY hRv (fun _ => true) ω ω' C β
    simpa only [RefClustering.sgn_true, one_mul] using this
  have hW1 : ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, A.sum_prob, mul_one]
  have hcardJ : (Fintype.card (A.Pairs T) : ℝ) ≤ 2 * T := by
    have := A.card_pairs_le T hT0.le; linarith
  have hEZ : ∑ ω, A.prob T ω * Z2 ω ≤ 1 / Te * (K * (R ^ 2 * (b * Λ)) * plog T ^ 2) := by
    calc ∑ ω, A.prob T ω * Z2 ω
        = 1 / Te * ∑ x : A.Ω T × A.Ω T,
            A.prob T x.1 * A.prob T x.2 * A.gY T η D (fun _ => true) x.1 x.2 := by
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          simp only [hZ2, mul_sum]
          refine sum_congr rfl fun ω' _ => ?_
          try dsimp only
          ring
      _ = 1 / Te * ∑ x : A.Ω T × A.Ω T,
            A.prob T x.1 * A.prob T x.2 * radSupSq (A.gVecs T η D x.1 x.2) := by
          rw [A.g_sum_eq_rad]
      _ ≤ 1 / Te * ∑ x : A.Ω T × A.Ω T,
            A.prob T x.1 * A.prob T x.2 * (K * (R ^ 2 * (b * Λ)) * plog T ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (A.prob_nonneg T x.1) (A.prob_nonneg T x.2))
          refine hrad (A.Pairs T) (A.gVecs T η D x.1 x.2) R b Λ T hR hb hΛ hT1 hcardJ ?_
            (hcov x.1 x.2)
          rintro v ⟨C, β, rfl⟩
          exact hRv x.1 x.2 C β
      _ = 1 / Te * (K * (R ^ 2 * (b * Λ)) * plog T ^ 2) := by rw [← sum_mul, hW1, one_mul]

  set θ : ℝ := (ε / (8 * αM)) ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hmk := markov_finite (A.prob T) (A.prob_nonneg T) Z2 hZ2nn hθ0
  have hbad : ∑ ω ∈ univ.filter (fun ω => θ ≤ Z2 ω), A.prob T ω ≤ 1 / 2 := by
    refine hmk.trans ?_
    rw [div_le_iff₀ hθ0]
    refine hEZ.trans ?_
    have := markov_arith (K := K) (B := R ^ 2 * (b * Λ)) (pl := plog T ^ 2) hK (by positivity)
      (by positivity) hTe hε hαM (by
        have e : 128 * K * αM ^ 2 * (R ^ 2 * (b * Λ)) * ε⁻¹ ^ 2 * plog T ^ 2 =
            128 * K * αM ^ 2 * R ^ 2 * (b * Λ) * ε⁻¹ ^ 2 * plog T ^ 2 := by ring
        rw [e]; exact hT)
    linarith

  have hgood : ∀ ω, Z2 ω < θ → ∀ (C : Fin k → X) (h : Fin k → ℝ), IsLoad P h →
      |capCost (A.sample T ω) (D C) h - capCost P (D C) h| ≤ ε * capCost P (D C) h := by
    intro ω hω C h hh
    have := transfer_lemma hP (A.sample_nonneg hT0 ω) (A.sample_mass hT0 ω) (hD C) hh hOPT
      (hOPTle C) (ε := ε / 8) (by positivity) (by linarith) (fun β => by
        have hlP : 0 ≤ wsum P (assignL (D C) β) :=
          wsum_nonneg hP fun x _ => assignL_nonneg (hD C) β x
        have hlQ : 0 ≤ wsum (A.sample T ω) (assignL (D C) β) :=
          wsum_nonneg (A.sample_nonneg hT0 ω) fun x _ => assignL_nonneg (hD C) β x
        exact dual_arith (hratio ω C β) hω hθ hΦ hOPT hΦle hαM hlP hlQ hε)
    rwa [show 8 * (ε / 8) = ε by ring] at this
  have hsub : univ.filter (fun ω => ¬ θ ≤ Z2 ω) ⊆
      univ.filter (fun ω => ∀ (C : Fin k → X) (h : Fin k → ℝ), IsLoad P h →
        |capCost (A.sample T ω) (D C) h - capCost P (D C) h| ≤ ε * capCost P (D C) h) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, not_le] at hω ⊢
    exact hgood ω hω
  have hsplit := sum_filter_add_sum_filter_not univ (fun ω => θ ≤ Z2 ω) (A.prob T)
  rw [A.sum_prob] at hsplit
  calc (1 : ℝ) / 2 ≤ ∑ ω ∈ univ.filter (fun ω => ¬ θ ≤ Z2 ω), A.prob T ω := by linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => A.prob_nonneg T ω)

end CapCoreset
end

open CapCoreset
open Classical in
theorem solution (hDudley : DudleyInequality) (αM : ℝ) (hαM : 1 ≤ αM) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [PseudoMetricSpace X] (k z : ℕ) [NeZero k] (P : WSet X) (αref : ℝ)
      (A : RefClustering k z P αref) (D : (Fin k → X) → X → Fin k → ℝ)
      (R b Λ ε η T OPT : ℝ),
      IsNonneg P → (∀ C x i, 0 ≤ D C x i) → 1 ≤ R → 1 ≤ b → 1 ≤ Λ → 0 < ε → ε < 1 / 2 →
      0 < η → 0 < OPT → (∀ C, OPT ≤ uncCost P (D C)) → A.Φtot ≤ αM * OPT →
      1 ≤ T → (k : ℝ) ≤ T →
      C * R ^ 2 * (b * Λ) * ε⁻¹ ^ 2 * plog T ^ 2 ≤ T * η ^ (z - 2) →
      (∀ ω ω' C β, ∑ s, (A.errVec T η ω ω' (D C) β s) ^ 2 ≤ R ^ 2) →
      (∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
        ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.gVecs T η D ω ω') α N ∧
          Real.log N.card ≤ b * Λ / α ^ 2) →
      1 / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∀ (C : Fin k → X) (h : Fin k → ℝ),
          IsLoad P h →
          |capCost (A.sample T ω) (D C) h - capCost P (D C) h| ≤ ε * capCost P (D C) h),
        A.prob T ω := by
  exact CapCoreset.framework_gen hDudley αM hαM
