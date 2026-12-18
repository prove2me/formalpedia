-- Prove2me | solution 1 for DelegUnique.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:08:29.439826+00:00
-- url     : https://prove2.me/submissions/d5ace900-c22f-4969-bca9-24d41e3a694b

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Theorems.hex_f0.hex_19.Thm_LP_farkas

namespace DelegUnique

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Gordan-type alternative from Farkas -/

/-- The linear functional `λ ↦ ∑ s, c s * λ s`. -/
noncomputable def linF {S : Type*} [Fintype S] (c : S → ℝ) : Module.Dual ℝ (S → ℝ) where
  toFun l := ∑ s, c s * l s
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma linF_apply {S : Type*} [Fintype S] (c l : S → ℝ) : linF c l = ∑ s, c s * l s := rfl

lemma linF_single {S : Type*} [Fintype S] [DecidableEq S] (c : S → ℝ) (s : S) :
    linF c (Pi.single s 1) = c s := by
  simp [linF_apply, Pi.single_apply]

/-- Gordan's alternative: if every probability vector `λ` on `S` makes some row `z` positive,
then a nonnegative combination of the rows is positive at every column. -/
theorem gordan {S Z : Type*} [Fintype S] [Fintype Z] (x : Z → S → ℝ)
    (h : ∀ l : S → ℝ, (∀ s, 0 ≤ l s) → ∑ s, l s = 1 → ∃ z, 0 < ∑ s, l s * x z s) :
    ∃ τ : Z → ℝ, (∀ z, 0 ≤ τ z) ∧ ∀ s, 0 < ∑ z, τ z * x z s := by
  classical
  let a : Z ⊕ S → Module.Dual ℝ (S → ℝ) :=
    Sum.elim (fun z => linF (x z)) (fun s => linF (fun t => if t = s then -1 else 0))
  let b : Z ⊕ S → ℝ := fun _ => 0
  let e : Unit → Module.Dual ℝ (S → ℝ) := fun _ => linF (fun _ => 1)
  let d : Unit → ℝ := fun _ => 1
  have hinf : ¬ ∃ l : S → ℝ, (∀ r, a r l ≤ b r) ∧ ∀ j, e j l = d j := by
    rintro ⟨l, hl, he⟩
    have hnn : ∀ s, 0 ≤ l s := by
      intro s
      have := hl (Sum.inr s)
      simp only [a, b, Sum.elim_inl, Sum.elim_inr, linF_apply] at this
      simp at this
      linarith
    have hsum : ∑ s, l s = 1 := by
      have := he ()
      simpa [e, d, linF_apply] using this
    obtain ⟨z, hz⟩ := h l hnn hsum
    have := hl (Sum.inl z)
    simp only [a, b, Sum.elim_inl, Sum.elim_inr, linF_apply] at this
    have : ∑ s, l s * x z s = ∑ s, x z s * l s := by
      apply Finset.sum_congr rfl; intro s _; ring
    linarith
  obtain ⟨y, w, hy, hyw, hneg⟩ := (LP.farkas a b e d).1 hinf
  have hw : w () < 0 := by
    simpa [b, d, dotProduct] using hneg
  refine ⟨fun z => y (Sum.inl z), fun z => hy (Sum.inl z), fun s => ?_⟩
  have := LinearMap.congr_fun hyw (fun t => if t = s then 1 else 0)
  simp only [LinearMap.add_apply, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique, smul_eq_mul] at this
  simp only [a, e, Sum.elim_inl, Sum.elim_inr, linF_apply] at this
  have hys := hy (Sum.inr s)
  simp at this hys
  linarith

/-! ## Basic facts about distributions -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

lemma sum_pureDist_mul (a : ∀ i, A i) (f : (∀ i, A i) → ℝ) :
    ∑ b, pureDist a b * f b = f a := by
  simp [pureDist]

lemma isDist_pureDist (a : ∀ i, A i) : IsDist (pureDist a) := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold pureDist; split_ifs <;> norm_num
  · simpa using sum_pureDist_mul a (fun _ => 1)

lemma sum_pureLottery_mul {X : Type*} [Fintype X] [DecidableEq X] (b : X) (f : X → ℝ) :
    ∑ x, pureLottery b x * f x = f b := by
  simp [pureLottery]

lemma isDist_pureLottery {X : Type*} [Fintype X] [DecidableEq X] (b : X) :
    IsDist (pureLottery b) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold pureLottery; split_ifs <;> norm_num
  · simpa using sum_pureLottery_mul b (fun _ => 1)

lemma devU_pureDist (u : ι → (∀ i, A i) → ℝ) (a : ∀ i, A i) (i : ι) (b : A i) :
    devU u (pureDist a) i b = u i (Function.update a i b) := by
  simp [devU, sum_pureDist_mul]

lemma expU_pureDist (u : ι → (∀ i, A i) → ℝ) (a : ∀ i, A i) (i : ι) :
    expU u (pureDist a) i = u i a := by
  simp [expU, sum_pureDist_mul]

lemma mixedAgainst_pureLottery (u : ι → (∀ i, A i) → ℝ) (i : ι) (b : A i) (a : ∀ i, A i) :
    mixedAgainst u i (pureLottery b) a = u i (Function.update a i b) := by
  simp [mixedAgainst, sum_pureLottery_mul]

/-- `devU - expU` as a single sum. -/
lemma devU_sub_expU (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (i : ι) (b : A i) :
    devU u μ i b - expU u μ i = ∑ a, μ a * (u i (Function.update a i b) - u i a) := by
  simp [devU, expU, mul_sub, Finset.sum_sub_distrib]

lemma devU_lin (u : ι → (∀ i, A i) → ℝ) (μ d : (∀ i, A i) → ℝ) (ε : ℝ) (i : ι) (b : A i) :
    devU u (fun a => μ a + ε * d a) i b = devU u μ i b + ε * devU u d i b := by
  simp [devU, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma expU_lin (u : ι → (∀ i, A i) → ℝ) (μ d : (∀ i, A i) → ℝ) (ε : ℝ) (i : ι) :
    expU u (fun a => μ a + ε * d a) i = expU u μ i + ε * expU u d i := by
  simp [expU, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma ev_affine_neg {p q : ℝ} (hp : p < 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ), p + ε * q < 0 := by
  have hc : Continuous (fun ε : ℝ => p + ε * q) := by continuity
  have := hc.tendsto 0
  simp only [zero_mul, add_zero] at this
  exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds hp))

lemma ev_affine_pos {p q : ℝ} (hp : 0 < p) : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < p + ε * q := by
  have := ev_affine_neg (p := -p) (q := -q) (by linarith)
  filter_upwards [this] with ε hε
  linarith

/-- **Perturbation lemma.** If `μ` is a CCE and `d` is a signed direction with total mass zero,
nonnegative off the support of `μ`, which does not violate any constraint binding at `μ`, then
`μ + ε d` is a CCE for some `ε > 0`. -/
theorem cce_perturb (u : ι → (∀ i, A i) → ℝ) {μ d : (∀ i, A i) → ℝ} (hμ : μ ∈ CCE u)
    (hd0 : ∑ a, d a = 0) (hdsupp : ∀ a, μ a = 0 → 0 ≤ d a)
    (hdbind : ∀ i b, devU u μ i b = expU u μ i → devU u d i b ≤ expU u d i) :
    ∃ ε > 0, (fun a => μ a + ε * d a) ∈ CCE u := by
  obtain ⟨⟨hμn, hμs⟩, hμc⟩ := hμ
  have h1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a, 0 ≤ μ a + ε * d a := by
    rw [Filter.eventually_all]
    intro a
    rcases (hμn a).lt_or_eq with h | h
    · filter_upwards [ev_affine_pos (q := d a) h] with ε hε using hε.le
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [← h]; have := hdsupp a h.symm; positivity
  have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i b, devU u (fun a => μ a + ε * d a) i b ≤
      expU u (fun a => μ a + ε * d a) i := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro b
    rcases (hμc i b).lt_or_eq with h | h
    · filter_upwards [ev_affine_neg (q := devU u d i b - expU u d i) (sub_neg.2 h)] with ε hε
      rw [devU_lin, expU_lin]; nlinarith
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [devU_lin, expU_lin, h]
      have := hdbind i b h
      nlinarith
  have h3 := (h1.and h2).and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi 0)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := h3.exists
  refine ⟨ε, hε, ⟨h1, ?_⟩, h2⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hμs, hd0]

/-! ## Enforcement games and strategic equivalence -/

lemma enf_dev_nonpos {v : ι → (∀ i, A i) → ℝ} {aStar : ∀ i, A i} (hv : IsEnforcementGame v aStar)
    (i : ι) (b : A i) : v i (Function.update aStar i b) ≤ 0 := by
  obtain ⟨h0, hse, hsum⟩ := hv
  by_cases hb : b = aStar i
  · subst hb; simp [h0]
  · have hne : Function.update aStar i b ≠ aStar := by
      intro h; apply hb; have := congrFun h i; simpa using this
    have hs := hsum _ hne
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    have : 0 ≤ ∑ j ∈ univ.erase i, v j (Function.update aStar i b) := by
      apply Finset.sum_nonneg; intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have := hse j (Function.update aStar i b)
      rwa [show Function.update (Function.update aStar i b) j (aStar j) =
        Function.update aStar i b from by
          rw [Function.update_eq_self_iff, Function.update_of_ne hji]] at this
    linarith

/-- In an enforcement game, a distribution under which every player gets at least `0` is the
point mass at the self-enforcing profile. -/
lemma enf_eq_pureDist {v : ι → (∀ i, A i) → ℝ} {aStar : ∀ i, A i} (hv : IsEnforcementGame v aStar)
    {μ : (∀ i, A i) → ℝ} (hμ : IsDist μ) (hμi : ∀ i, 0 ≤ expU v μ i) : μ = pureDist aStar := by
  obtain ⟨h0, hse, hsum⟩ := hv
  have htot : 0 ≤ ∑ a, μ a * ∑ i, v i a := by
    have : ∑ a, μ a * ∑ i, v i a = ∑ i, expU v μ i := by
      simp only [expU, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [this]; exact Finset.sum_nonneg (fun i _ => hμi i)
  have hterm : ∀ a, μ a * ∑ i, v i a ≤ 0 := by
    intro a
    by_cases ha : a = aStar
    · subst ha; simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (hμ.1 a) (hsum a ha).le
  have hz : ∀ a, μ a * ∑ i, v i a = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => hterm a)).1
      (le_antisymm (Finset.sum_nonpos (fun a _ => hterm a)) htot)
    exact fun a => this a (Finset.mem_univ a)
  have hoff : ∀ a, a ≠ aStar → μ a = 0 := by
    intro a ha
    rcases mul_eq_zero.1 (hz a) with h | h
    · exact h
    · exact absurd h (hsum a ha).ne
  have hstar : μ aStar = 1 := by
    have := hμ.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)] at this
    rw [Finset.sum_eq_zero (fun a ha => hoff a (Finset.ne_of_mem_erase ha))] at this
    linarith
  funext a
  unfold pureDist
  split_ifs with h
  · subst h; exact hstar
  · exact hoff a h

lemma cce_enforcement {v : ι → (∀ i, A i) → ℝ} {aStar : ∀ i, A i}
    (hv : IsEnforcementGame v aStar) : CCE v = {pureDist aStar} := by
  ext μ
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμ, hc⟩
    apply enf_eq_pureDist hv hμ
    intro i
    refine le_trans ?_ (hc i (aStar i))
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hμ.1 a) (hv.2.1 i a))
  · rintro rfl
    refine ⟨isDist_pureDist _, fun i b => ?_⟩
    rw [devU_pureDist, expU_pureDist, hv.1 i]
    exact enf_dev_nonpos hv i b

lemma stratEquiv_dev {u v : ι → (∀ i, A i) → ℝ} (h : StratEquiv u v) :
    ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ ∀ (i : ι) (b : A i) (a : ∀ j, A j),
      v i (Function.update a i b) - v i a = γ i * (u i (Function.update a i b) - u i a) := by
  obtain ⟨γ, β, hγ, hv⟩ := h
  refine ⟨γ, hγ, fun i b a => ?_⟩
  rw [hv, hv]
  have : (fun j : {j : ι // j ≠ i} => Function.update a i b j.1) = fun j : {j : ι // j ≠ i} => a j.1 := by
    funext j; rw [Function.update_of_ne j.2]
  rw [this]; ring

lemma cce_stratEquiv {u v : ι → (∀ i, A i) → ℝ} (h : StratEquiv u v) : CCE u = CCE v := by
  obtain ⟨γ, hγ, hd⟩ := stratEquiv_dev h
  ext μ
  simp only [CCE, Set.mem_setOf_eq]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun b => ?_
  rw [← sub_nonpos, ← sub_nonpos (a := devU v μ i b), devU_sub_expU, devU_sub_expU]
  have : ∑ a, μ a * (v i (Function.update a i b) - v i a) =
      γ i * ∑ a, μ a * (u i (Function.update a i b) - u i a) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; rw [hd]; ring
  rw [this]
  constructor
  · intro h1; exact mul_nonpos_of_nonneg_of_nonpos (hγ i).le h1
  · intro h1; by_contra h2; push_neg at h2; nlinarith [hγ i]

end DelegUnique


namespace DelegUnique

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The swap `(a, c) ↦ (a[i ↦ c], a i)` is an involution of `A × A_i`. -/
def swapAt (i : ι) : (∀ j, A j) × A i ≃ (∀ j, A j) × A i where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma swapAt_apply (i : ι) (p : (∀ j, A j) × A i) :
    swapAt i p = (Function.update p.1 i p.2, p.1 i) := rfl

lemma productDist_update_eq (ν : ∀ i, A i → ℝ) (i : ι) (ρ : A i → ℝ) (a : ∀ j, A j) (d : A i) :
    productDist ν (Function.update a i d) * ρ (a i) =
      ν i d * productDist (Function.update ν i ρ) a := by
  unfold productDist
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => Function.update ν i ρ j (a j)) (Finset.mem_univ i)]
  have : ∏ j ∈ univ.erase i, ν j (Function.update a i d j) =
      ∏ j ∈ univ.erase i, Function.update ν i ρ j (a j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hji, Function.update_of_ne hji]
  rw [this]; simp; ring

/-- **Resampling lemma.** Replacing player `i`'s mixed strategy by `ρ` in a product
distribution is the same as resampling `i`'s coordinate from `ρ`. -/
theorem sum_productDist_update (ν : ∀ i, A i → ℝ) (i : ι) (ρ : A i → ℝ)
    (hν : ∑ c, ν i c = 1) (h : (∀ j, A j) → ℝ) :
    ∑ a, productDist (Function.update ν i ρ) a * h a =
      ∑ a, productDist ν a * ∑ c, ρ c * h (Function.update a i c) := by
  have lhs : ∑ a, productDist (Function.update ν i ρ) a * h a =
      ∑ p : (∀ j, A j) × A i, ν i p.2 * productDist (Function.update ν i ρ) p.1 * h p.1 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_mul, hν, one_mul]
  have rhs : ∑ a, productDist ν a * ∑ c, ρ c * h (Function.update a i c) =
      ∑ p : (∀ j, A j) × A i, productDist ν p.1 * ρ p.2 * h (Function.update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
  rw [lhs, rhs]
  refine Fintype.sum_equiv (swapAt i) _ _ ?_
  rintro ⟨a, d⟩
  simp only [swapAt_apply, Function.update_idem, Function.update_eq_self]
  rw [productDist_update_eq]

/-- Resampling a player's coordinate from its own mixed strategy does not change a product
expectation. -/
theorem sum_productDist_resample (ν : ∀ i, A i → ℝ) (i : ι) (hν : ∑ c, ν i c = 1)
    (h : (∀ j, A j) → ℝ) :
    ∑ a, productDist ν a * h a = ∑ a, productDist ν a * ∑ c, ν i c * h (Function.update a i c) := by
  have := sum_productDist_update ν i (ν i) hν h
  simpa using this

lemma productDist_nonneg {ν : ∀ i, A i → ℝ} (hν : IsMixedProfile ν) (a : ∀ i, A i) :
    0 ≤ productDist ν a :=
  Finset.prod_nonneg (fun i _ => (hν i).1 (a i))

lemma sum_productDist (ν : ∀ i, A i → ℝ) : ∑ a, productDist ν a = ∏ i, ∑ c, ν i c := by
  unfold productDist
  rw [Finset.prod_univ_sum]
  simp

lemma isDist_productDist {ν : ∀ i, A i → ℝ} (hν : IsMixedProfile ν) : IsDist (productDist ν) :=
  ⟨productDist_nonneg hν, by rw [sum_productDist]; simp [fun i => (hν i).2]⟩

/-- The `i`-th marginal of a product distribution is `ν i`. -/
theorem marginal_productDist (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν) (i : ι) (c : A i) :
    ∑ a, productDist ν a * (if a i = c then 1 else 0) = ν i c := by
  rw [sum_productDist_resample ν i (hν i).2]
  simp only [Function.update_self]
  have : ∀ a : ∀ j, A j, ∑ b, ν i b * (if b = c then (1:ℝ) else 0) = ν i c := by
    intro a; simp
  simp only [this, ← Finset.sum_mul, (isDist_productDist hν).2, one_mul]
  simp

lemma productDist_pure (a : ∀ i, A i) :
    productDist (fun i => pureLottery (a i)) = pureDist a := by
  funext b
  unfold productDist pureDist pureLottery
  by_cases h : b = a
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
      by_contra h'; push_neg at h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma devU_productDist_update (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν)
    (i : ι) (ρ : A i → ℝ) (hρ : ∑ c, ρ c = 1) (b : A i) :
    devU u (productDist (Function.update ν i ρ)) i b = devU u (productDist ν) i b := by
  unfold devU
  rw [sum_productDist_update ν i ρ (hν i).2]
  apply Finset.sum_congr rfl; intro a _
  simp [Function.update_idem, ← Finset.sum_mul, hρ]

lemma expU_productDist_update (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν)
    (i : ι) (ρ : A i → ℝ) :
    expU u (productDist (Function.update ν i ρ)) i = ∑ c, ρ c * devU u (productDist ν) i c := by
  unfold expU devU
  rw [sum_productDist_update ν i ρ (hν i).2]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro a _
  ring

lemma expU_productDist (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν)
    (i : ι) : expU u (productDist ν) i = ∑ c, ν i c * devU u (productDist ν) i c := by
  have := expU_productDist_update u ν hν i (ν i)
  simpa using this

lemma isMixedProfile_update {ν : ∀ i, A i → ℝ} (hν : IsMixedProfile ν) (i : ι) {ρ : A i → ℝ}
    (hρ : IsDist ρ) : IsMixedProfile (Function.update ν i ρ) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hρ
  · rw [Function.update_of_ne h]; exact hν j

end DelegUnique


namespace DelegUnique

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

lemma sum_ext_subtype (aStar : ∀ i, A i) (l : {a : ∀ i, A i // a ≠ aStar} → ℝ)
    (f : (∀ i, A i) → ℝ) :
    ∑ a, (if h : a = aStar then 0 else l ⟨a, h⟩) * f a = ∑ s, l s * f s.1 := by
  symm
  calc ∑ s, l s * f s.1
      = ∑ s : {a // a ≠ aStar}, (if h : s.1 = aStar then 0 else l ⟨s.1, h⟩) * f s.1 := by
        apply Finset.sum_congr rfl; intro s _; rw [dif_neg s.2]
    _ = ∑ a ∈ univ.filter (fun a => a ≠ aStar), (if h : a = aStar then 0 else l ⟨a, h⟩) * f a := by
        exact (Finset.sum_subtype _ (by simp)
          (fun a => (if h : a = aStar then 0 else l ⟨a, h⟩) * f a)).symm
    _ = _ := by
        rw [Finset.sum_filter_of_ne]
        intro a _ h hne
        apply h; rw [hne]; simp

lemma localPotential_update_self (u : ι → (∀ i, A i) → ℝ) (γ : ι → ℝ) (aStar : ∀ i, A i)
    (i : ι) (b : A i) :
    localPotential u γ aStar (Function.update aStar i b) =
      γ i * (u i (Function.update aStar i b) - u i aStar) := by
  unfold localPotential
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j hj
    have hji := Finset.ne_of_mem_erase hj
    rw [show Function.update (Function.update aStar i b) j (aStar j) =
      Function.update aStar i b from by
        rw [Function.update_eq_self_iff, Function.update_of_ne hji]]
    ring

/-- **Core of Theorem 4.1.** If `δ_{a*}` is the unique CCE then there are positive weights `γ`
making the local potential at `a*` negative off `a*` (condition (4.1)). -/
theorem weights_of_unique_pure_cce (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) (hCCE : CCE u = {pureDist aStar}) :
    ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ ∀ a, a ≠ aStar → localPotential u γ aStar a < 0 := by
  classical
  have hstar : pureDist aStar ∈ CCE u := by rw [hCCE]; rfl
  let bind : (Σ i, A i) → Prop := fun z => u z.1 (Function.update aStar z.1 z.2) = u z.1 aStar
  let X : (Σ i, A i) → {a : ∀ j, A j // a ≠ aStar} → ℝ := fun z s =>
    if bind z then u z.1 (Function.update s.1 z.1 z.2) - u z.1 s.1 else -1
  have hyp : ∀ l : {a : ∀ j, A j // a ≠ aStar} → ℝ, (∀ s, 0 ≤ l s) → ∑ s, l s = 1 →
      ∃ z, 0 < ∑ s, l s * X z s := by
    intro l hl hl1
    by_contra hcon
    push_neg at hcon
    let L : (∀ j, A j) → ℝ := fun a => if h : a = aStar then 0 else l ⟨a, h⟩
    let d : (∀ j, A j) → ℝ := fun a => L a - pureDist aStar a
    have hL : ∀ f : (∀ j, A j) → ℝ, ∑ a, L a * f a = ∑ s, l s * f s.1 :=
      sum_ext_subtype aStar l
    have hd0 : ∑ a, d a = 0 := by
      have h1 := hL (fun _ => 1)
      simp only [mul_one] at h1
      simp only [d, Finset.sum_sub_distrib, h1, hl1, (isDist_pureDist aStar).2, sub_self]
    have hdsupp : ∀ a, pureDist aStar a = 0 → 0 ≤ d a := by
      intro a ha
      have hne : a ≠ aStar := by intro h; subst h; simp [pureDist] at ha
      simp only [d, L, ha, dif_neg hne, sub_zero]
      exact hl _
    have hdbind : ∀ i b, devU u (pureDist aStar) i b = expU u (pureDist aStar) i →
        devU u d i b ≤ expU u d i := by
      intro i b hb
      rw [devU_pureDist, expU_pureDist] at hb
      rw [← sub_nonpos, devU_sub_expU]
      have : ∑ a, d a * (u i (Function.update a i b) - u i a) =
          ∑ s, l s * X ⟨i, b⟩ s := by
        simp only [d, sub_mul, Finset.sum_sub_distrib, hL, sum_pureDist_mul, hb, sub_self,
          sub_zero]
        apply Finset.sum_congr rfl; intro s _
        simp [X, bind, hb]
      rw [this]; exact hcon _
    obtain ⟨ε, hε, hmem⟩ := cce_perturb u hstar hd0 hdsupp hdbind
    rw [hCCE] at hmem
    have := congrFun hmem aStar
    simp [d, L, pureDist] at this
    linarith
  obtain ⟨τ, hτ0, hτ⟩ := gordan X hyp
  let T : ∀ i, A i → ℝ := fun i c => if bind ⟨i, c⟩ then τ ⟨i, c⟩ else 0
  have hT0 : ∀ i c, 0 ≤ T i c := by
    intro i c; simp only [T]; split_ifs
    · exact hτ0 _
    · exact le_refl 0
  let G : (∀ j, A j) → ℝ := fun a => ∑ i, ∑ c, T i c * (u i (Function.update a i c) - u i a)
  have hGpos : ∀ a, a ≠ aStar → 0 < G a := by
    intro a ha
    refine lt_of_lt_of_le (hτ ⟨a, ha⟩) ?_
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro c _
    simp only [X, T]
    split_ifs
    · exact le_refl _
    · have := hτ0 ⟨i, c⟩; simp; linarith
  have hGstar : G aStar = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro c _
    simp only [T]
    split_ifs with h
    · simp only [bind] at h; rw [h]; ring
    · ring
  have hGnn : ∀ a, 0 ≤ G a := by
    intro a
    by_cases ha : a = aStar
    · rw [ha, hGstar]
    · exact (hGpos a ha).le
  let η : ι → ℝ := fun i => ∑ c, T i c
  let σ : ∀ i, A i → ℝ := fun i => if η i = 0 then pureLottery (aStar i) else fun c => T i c / η i
  have hη0 : ∀ i, 0 ≤ η i := fun i => Finset.sum_nonneg (fun c _ => hT0 i c)
  have hTzero : ∀ i, η i = 0 → ∀ c, T i c = 0 := by
    intro i hi c
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hT0 i c)).1 hi c (Finset.mem_univ c)
  have hTσ : ∀ i c, T i c = η i * σ i c := by
    intro i c
    by_cases hi : η i = 0
    · rw [hTzero i hi c, hi, zero_mul]
    · simp only [σ, if_neg hi]; field_simp
  have hσ : IsMixedProfile σ := by
    intro i
    by_cases hi : η i = 0
    · simp only [σ, if_pos hi]; exact isDist_pureLottery _
    · simp only [σ, if_neg hi]
      refine ⟨fun c => div_nonneg (hT0 i c) (hη0 i), ?_⟩
      rw [← Finset.sum_div]; exact div_self hi
  have hE : ∑ a, productDist σ a * G a = 0 := by
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    simp only [hTσ, mul_assoc, ← Finset.mul_sum]
    have key : ∑ a, productDist σ a * ∑ c, σ i c * (u i (Function.update a i c) - u i a) = 0 := by
      have h1 := sum_productDist_resample σ i (hσ i).2 (u i)
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ i).2, one_mul]
      rw [← h1]; ring
    simp only [mul_left_comm (productDist σ _) (η i), ← Finset.mul_sum, key, mul_zero]
  have hprod0 : ∀ a, a ≠ aStar → productDist σ a = 0 := by
    intro a ha
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (productDist_nonneg hσ a) (hGnn a))).1 hE a (Finset.mem_univ a)
    rcases mul_eq_zero.1 hall with h | h
    · exact h
    · exact absurd h (hGpos a ha).ne'
  have hσoff : ∀ i c, c ≠ aStar i → σ i c = 0 := by
    intro i c hc
    rw [← marginal_productDist σ hσ i c]
    apply Finset.sum_eq_zero; intro a _
    split_ifs with h
    · have : a ≠ aStar := by intro h'; subst h'; exact hc h.symm
      rw [hprod0 a this, zero_mul]
    · rw [mul_zero]
  have hToff : ∀ i c, c ≠ aStar i → T i c = 0 := by
    intro i c hc; rw [hTσ, hσoff i c hc, mul_zero]
  let γ : ι → ℝ := fun i => T i (aStar i)
  have hGlp : ∀ a, G a = - localPotential u γ aStar a := by
    intro a
    simp only [G, localPotential, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single (aStar i)]
    · simp only [γ]; ring
    · intro c _ hc; rw [hToff i c hc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlp : ∀ a, a ≠ aStar → localPotential u γ aStar a < 0 := by
    intro a ha; have := hGpos a ha; rw [hGlp] at this; linarith
  refine ⟨γ, fun i => ?_, hlp⟩
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by have := hA i; omega) (aStar i)
  have hne : Function.update aStar i b ≠ aStar := by
    intro h; apply hb; have := congrFun h i; simpa using this
  have := hlp _ hne
  rw [localPotential_update_self] at this
  rcases (hT0 i (aStar i)).lt_or_eq with h | h
  · exact h
  · simp only [γ] at this; rw [← h] at this; simp at this

/-- **Theorem 4.1.** -/
theorem theorem_4_1_core (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    ((∃ aStar : ∀ i, A i, CCE u = {pureDist aStar}) ↔
        ∃ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
          IsEnforcementGame v aStar ∧ StratEquiv u v) ∧
      ∀ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
        IsEnforcementGame v aStar → StratEquiv u v → CCE u = {pureDist aStar} := by
  have part2 : ∀ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
      IsEnforcementGame v aStar → StratEquiv u v → CCE u = {pureDist aStar} := by
    intro v aStar hv hs
    rw [cce_stratEquiv hs, cce_enforcement hv]
  refine ⟨⟨fun ⟨aStar, h⟩ => ?_, fun ⟨v, aStar, hv, hs⟩ => ⟨aStar, part2 v aStar hv hs⟩⟩, part2⟩
  obtain ⟨γ, hγ, hlp⟩ := weights_of_unique_pure_cce hA u aStar h
  refine ⟨fun i a => γ i * (u i a - u i (Function.update a i (aStar i))), aStar, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; simp
  · intro i a; simp
  · intro a ha; exact hlp a ha
  · refine ⟨γ, fun i x => -u i (fun j => if h : j = i then aStar j else x ⟨j, h⟩), hγ, ?_⟩
    intro i a
    have : (fun j => if h : j = i then aStar j else a j) = Function.update a i (aStar i) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h, Function.update_of_ne h]
    simp only [this]; ring

end DelegUnique

open DelegUnique in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    ((∃ aStar : ∀ i, A i, CCE u = {pureDist aStar}) ↔
        ∃ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
          IsEnforcementGame v aStar ∧ StratEquiv u v) ∧
      ∀ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
        IsEnforcementGame v aStar → StratEquiv u v → CCE u = {pureDist aStar} :=
  DelegUnique.theorem_4_1_core hA u
