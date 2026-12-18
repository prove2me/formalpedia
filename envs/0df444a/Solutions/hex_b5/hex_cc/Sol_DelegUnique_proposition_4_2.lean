-- Prove2me | solution 1 for DelegUnique.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:25:01.033411+00:00
-- url     : https://prove2.me/submissions/1898a7fc-6408-4490-88bd-7cf3784f01bf

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Theorems.hex_f0.hex_19.Thm_LP_farkas
import Theorems.hex_28.hex_dd.Thm_AGT_nash_existence
import Definitions.hex_18.hex_b1.Def_DelegUnique_inducedGame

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

/-! ## Generic linear-algebra tools -/

/-- A homogeneous Farkas lemma in cone form: if `φ ≥ 0` on the cone
`{l ≥ 0 : ∑ₓ l x H r x ≤ 0 ∀ r}`, then `φ + ∑ τ_r H_r ≥ 0` pointwise for some `τ ≥ 0`. -/
theorem farkas_cone {X R : Type*} [Fintype X] [Fintype R] (H : R → X → ℝ) (φ : X → ℝ)
    (h : ∀ l : X → ℝ, (∀ x, 0 ≤ l x) → (∀ r, ∑ x, l x * H r x ≤ 0) → 0 ≤ ∑ x, l x * φ x) :
    ∃ τ : R → ℝ, (∀ r, 0 ≤ τ r) ∧ ∀ x, 0 ≤ φ x + ∑ r, τ r * H r x := by
  classical
  let a : R ⊕ (X ⊕ Unit) → Module.Dual ℝ (X → ℝ) :=
    Sum.elim (fun r => linF (H r))
      (Sum.elim (fun x => linF (fun t => if t = x then -1 else 0)) (fun _ => linF φ))
  let b : R ⊕ (X ⊕ Unit) → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => -1))
  let e : Empty → Module.Dual ℝ (X → ℝ) := fun z => z.elim
  let d : Empty → ℝ := fun z => z.elim
  have hinf : ¬ ∃ l : X → ℝ, (∀ r, a r l ≤ b r) ∧ ∀ j, e j l = d j := by
    rintro ⟨l, hl, -⟩
    have hnn : ∀ x, 0 ≤ l x := by
      intro x
      have := hl (Sum.inr (Sum.inl x))
      simp only [a, b, Sum.elim_inl, Sum.elim_inr, linF_apply] at this
      simp at this; linarith
    have hH : ∀ r, ∑ x, l x * H r x ≤ 0 := by
      intro r
      have := hl (Sum.inl r)
      simp only [a, b, Sum.elim_inl, Sum.elim_inr, linF_apply] at this
      have e1 : ∑ x, l x * H r x = ∑ x, H r x * l x := by
        apply Finset.sum_congr rfl; intro x _; ring
      linarith
    have := h l hnn hH
    have h2 := hl (Sum.inr (Sum.inr ()))
    simp only [a, b, Sum.elim_inl, Sum.elim_inr, linF_apply] at h2
    have e1 : ∑ x, l x * φ x = ∑ x, φ x * l x := by
      apply Finset.sum_congr rfl; intro x _; ring
    linarith
  obtain ⟨y, z, hy, hyz, hneg⟩ := (LP.farkas a b e d).1 hinf
  have hstar : 0 < y (Sum.inr (Sum.inr ())) := by
    simp [b, dotProduct, Fintype.sum_sum_type] at hneg
    linarith
  refine ⟨fun r => y (Sum.inl r) / y (Sum.inr (Sum.inr ())),
    fun r => div_nonneg (hy (Sum.inl r)) hstar.le, fun x => ?_⟩
  have := LinearMap.congr_fun hyz (fun t => if t = x then 1 else 0)
  simp only [LinearMap.add_apply, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique, smul_eq_mul] at this
  simp only [a, e, Sum.elim_inl, Sum.elim_inr, linF_apply] at this
  simp at this
  have hyx := hy (Sum.inr (Sum.inl x))
  simp only [Pi.zero_apply] at hyx
  have key : φ x + ∑ r, y (Sum.inl r) / y (Sum.inr (Sum.inr ())) * H r x =
      y (Sum.inr (Sum.inl x)) / y (Sum.inr (Sum.inr ())) := by
    have e3 : ∑ r, y (Sum.inl r) / y (Sum.inr (Sum.inr ())) * H r x =
        (∑ r, y (Sum.inl r) * H r x) / y (Sum.inr (Sum.inr ())) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; ring
    rw [e3, eq_div_iff hstar.ne', add_mul, div_mul_cancel₀ _ hstar.ne']
    have e2 : ∑ r, y (Sum.inl r) * H r x = ∑ x_1, y (Sum.inl x_1) * H x_1 x := rfl
    linarith
  rw [key]; exact div_nonneg hyx hstar.le

/-- If there are fewer equations than unknowns, there is a nonzero solution. -/
theorem exists_kernel {X R : Type*} [Fintype X] [Fintype R] (F : R → X → ℝ)
    (h : Fintype.card R < Fintype.card X) :
    ∃ d : X → ℝ, d ≠ 0 ∧ ∀ r, ∑ x, d x * F r x = 0 := by
  let L : (X → ℝ) →ₗ[ℝ] (R → ℝ) := LinearMap.pi (fun r => linF (F r))
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_fintype_fun_eq_card] using h
  obtain ⟨d, hd, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨d, hne, fun r => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hd) r
  simp only [L, LinearMap.pi_apply, linF_apply, Pi.zero_apply] at this
  rw [← this]; apply Finset.sum_congr rfl; intro x _; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-! ## Products: more identities -/

lemma devU_productDist_update' (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (i : ι)
    (hνi : ∑ c, ν i c = 1) (ρ : A i → ℝ) (b : A i) :
    devU u (productDist (Function.update ν i ρ)) i b = (∑ c, ρ c) * devU u (productDist ν) i b := by
  unfold devU
  rw [sum_productDist_update ν i ρ hνi, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp [Function.update_idem, ← Finset.sum_mul]; ring

lemma expU_productDist_update' (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (i : ι)
    (hνi : ∑ c, ν i c = 1) (ρ : A i → ℝ) :
    expU u (productDist (Function.update ν i ρ)) i = ∑ c, ρ c * devU u (productDist ν) i c := by
  unfold expU devU
  rw [sum_productDist_update ν i ρ hνi]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro a _
  ring

/-- `expU = ∑_c ν_i(c) devU(c)` for a product whose `i`-th factor is a distribution. -/
lemma expU_productDist' (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (i : ι)
    (hνi : ∑ c, ν i c = 1) :
    expU u (productDist ν) i = ∑ c, ν i c * devU u (productDist ν) i c := by
  have := expU_productDist_update' u ν i hνi (ν i)
  simpa using this

lemma marginal_productDist_update (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν) (i : ι)
    (ρ : A i → ℝ) (c : A i) :
    ∑ a, productDist (Function.update ν i ρ) a * (if a i = c then 1 else 0) = ρ c := by
  rw [sum_productDist_update ν i ρ (hν i).2]
  simp only [Function.update_self]
  have : ∀ a : ∀ j, A j, ∑ b, ρ b * (if b = c then (1:ℝ) else 0) = ρ c := by
    intro a; simp
  simp only [this, ← Finset.sum_mul, (isDist_productDist hν).2, one_mul]
  simp

lemma sum_productDist_update_total (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν) (i : ι)
    (ρ : A i → ℝ) : ∑ a, productDist (Function.update ν i ρ) a = ∑ c, ρ c := by
  have := sum_productDist_update ν i ρ (hν i).2 (fun _ => 1)
  simp only [mul_one] at this
  rw [this, ← Finset.sum_mul, (isDist_productDist hν).2, one_mul]

/-- In a Nash equilibrium every action in the support is a best response. -/
lemma ne_support_binding (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (hν : IsMixedProfile ν)
    (hNE : ∀ i b, devU u (productDist ν) i b ≤ expU u (productDist ν) i) (i : ι) (c : A i)
    (hc : ν i c ≠ 0) : devU u (productDist ν) i c = expU u (productDist ν) i := by
  have he := expU_productDist u ν hν i
  have hz : ∑ c', ν i c' * (expU u (productDist ν) i - devU u (productDist ν) i c') = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hν i).2, one_mul]
    rw [← he]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => mul_nonneg ((hν i).1 c')
    (sub_nonneg.2 (hNE i c')))).1 hz c (Finset.mem_univ c)
  rcases mul_eq_zero.1 hall with h | h
  · exact absurd h hc
  · linarith

/-! ## A unique CCE is a Nash equilibrium -/

theorem exists_productNE (hA : ∀ i, 2 ≤ Fintype.card (A i)) (u : ι → (∀ i, A i) → ℝ) :
    ∃ σ : ∀ i, A i → ℝ, IsMixedProfile σ ∧
      ∀ i b, devU u (productDist σ) i b ≤ expU u (productDist σ) i := by
  have hne : ∀ j, Nonempty (A j) := fun j => Fintype.card_pos_iff.1 (by have := hA j; omega)
  obtain ⟨σ, hσ1, hσ2⟩ := AGT.nash_existence A u
  have hm : IsMixedProfile σ := fun i => hσ1 i
  refine ⟨σ, hm, fun i b => ?_⟩
  have := hσ2 i (pureLottery b) (isDist_pureLottery b)
  have e1 : AGT.expectedPayoff u σ i = expU u (productDist σ) i := rfl
  have e2 : AGT.expectedPayoff u (Function.update σ i (pureLottery b)) i =
      expU u (productDist (Function.update σ i (pureLottery b))) i := rfl
  rw [e1, e2, expU_productDist_update u σ hm i, sum_pureLottery_mul] at this
  exact this

theorem unique_cce_is_productNE (hA : ∀ i, 2 ≤ Fintype.card (A i)) (u : ι → (∀ i, A i) → ℝ)
    (μ : (∀ i, A i) → ℝ) (hμ : CCE u = {μ}) :
    ∃ σ : ∀ i, A i → ℝ, IsMixedProfile σ ∧ μ = productDist σ ∧
      ∀ i b, devU u (productDist σ) i b ≤ expU u (productDist σ) i := by
  obtain ⟨σ, hσ, hNE⟩ := exists_productNE hA u
  have : productDist σ ∈ CCE u := ⟨isDist_productDist hσ, hNE⟩
  rw [hμ] at this
  exact ⟨σ, hσ, this.symm, hNE⟩

/-! ## Quasi-strictness (Lemma B.1) -/

/-- **Lemma B.1.** A unique CCE `δ = ∏ σ_i` is quasi-strict: deviations outside the support are
strictly unprofitable. -/
theorem unique_cce_quasiStrict (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ)
    (hσ : IsMixedProfile σ) (hCCE : CCE u = {productDist σ}) :
    ∀ i b, σ i b = 0 → devU u (productDist σ) i b < expU u (productDist σ) i := by
  classical
  set μ := productDist σ with hμdef
  have hμ : μ ∈ CCE u := by rw [hCCE]; rfl
  have hNE := hμ.2
  let H : (Σ i, A i) → (∀ j, A j) → ℝ := fun z a => u z.1 (Function.update a z.1 z.2) - u z.1 a
  have hH : ∀ (l : (∀ j, A j) → ℝ) (z : Σ i, A i),
      ∑ a, l a * H z a = devU u l z.1 z.2 - expU u l z.1 := by
    intro l z; rw [devU_sub_expU]
  -- the cone of CCE constraints is the ray through μ
  have hcone : ∀ l : (∀ j, A j) → ℝ, (∀ a, 0 ≤ l a) → (∀ z, ∑ a, l a * H z a ≤ 0) →
      l = fun a => (∑ a', l a') * μ a := by
    intro l hl hlz
    set t := ∑ a', l a' with ht
    rcases (Finset.sum_nonneg (fun a (_ : a ∈ univ) => hl a)).lt_or_eq with htp | ht0
    · have hmem : (fun a => l a / t) ∈ CCE u := by
        refine ⟨⟨fun a => div_nonneg (hl a) htp.le, ?_⟩, fun i b => ?_⟩
        · rw [← Finset.sum_div, ← ht, div_self htp.ne']
        · rw [← sub_nonpos, devU_sub_expU]
          have := hlz ⟨i, b⟩
          simp only [H] at this
          have e : ∑ a, l a / t * (u i (Function.update a i b) - u i a) =
              (∑ a, l a * (u i (Function.update a i b) - u i a)) / t := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
          rw [e]; exact div_nonpos_of_nonpos_of_nonneg this htp.le
      rw [hCCE] at hmem
      funext a
      have := congrFun hmem a
      have htne : t ≠ 0 := htp.ne'
      rw [← this]; field_simp
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ univ) => hl a)).1 ht0.symm
      funext a; rw [ht, ← ht0, zero_mul]; exact hz a (Finset.mem_univ a)
  -- certificates
  have c1 : ∀ a₀ : ∀ j, A j, ∃ τ : (Σ i, A i) → ℝ, (∀ z, 0 ≤ τ z) ∧
      ∀ a, (if μ a₀ = 0 ∧ a = a₀ then (1:ℝ) else 0) ≤ ∑ z, τ z * H z a := by
    intro a₀
    by_cases h0 : μ a₀ = 0
    · obtain ⟨τ, hτ0, hτ⟩ := farkas_cone H (fun a => -(if a = a₀ then (1:ℝ) else 0)) (by
        intro l hl hlz
        rw [hcone l hl hlz]
        simp [h0])
      refine ⟨τ, hτ0, fun a => ?_⟩
      have := hτ a
      by_cases ha : a = a₀
      · simp only [ha, and_true, if_pos h0] at this ⊢; simp at this; linarith
      · simp only [ha, and_false, if_false] at this ⊢; simp at this; linarith
    · refine ⟨0, fun _ => le_refl 0, fun a => ?_⟩
      simp [h0]
  have c2 : ∀ z₀ : Σ i, A i, ∃ τ : (Σ i, A i) → ℝ, (∀ z, 0 ≤ τ z) ∧
      (∀ a, 0 ≤ ∑ z, τ z * H z a) ∧ (σ z₀.1 z₀.2 ≠ 0 → 1 ≤ τ z₀) := by
    intro z₀
    by_cases h0 : σ z₀.1 z₀.2 ≠ 0
    · have hb := ne_support_binding u σ hσ hNE z₀.1 z₀.2 h0
      obtain ⟨τ, hτ0, hτ⟩ := farkas_cone H (H z₀) (by
        intro l hl hlz
        rw [hcone l hl hlz]
        have : ∑ x, (∑ a', l a') * μ x * H z₀ x = (∑ a', l a') * ∑ x, μ x * H z₀ x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        rw [this, hH, hb, sub_self, mul_zero])
      refine ⟨fun z => τ z + if z = z₀ then 1 else 0, fun z => ?_, fun a => ?_, fun _ => ?_⟩
      · have := hτ0 z; dsimp only; split_ifs <;> linarith
      · have := hτ a
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linarith
      · dsimp only; rw [if_pos rfl]; linarith [hτ0 z₀]
    · exact ⟨0, fun _ => le_refl 0, fun a => by simp, fun h => absurd h h0⟩
  choose τ1 hτ1 using c1
  choose τ2 hτ2 using c2
  let τ : (Σ i, A i) → ℝ := fun z => ∑ a₀, τ1 a₀ z + ∑ z₀, τ2 z₀ z
  have hτ0 : ∀ z, 0 ≤ τ z := fun z => add_nonneg
    (Finset.sum_nonneg (fun a₀ _ => (hτ1 a₀).1 z)) (Finset.sum_nonneg (fun z₀ _ => (hτ2 z₀).1 z))
  let F : (∀ j, A j) → ℝ := fun a => ∑ z, τ z * H z a
  have hFsplit : ∀ a, F a = ∑ a₀, ∑ z, τ1 a₀ z * H z a + ∑ z₀, ∑ z, τ2 z₀ z * H z a := by
    intro a
    simp only [F, τ, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Σ i, A i)))
      (t := (univ : Finset (Σ i, A i)))]
  have hFge : ∀ a, (if μ a = 0 then (1:ℝ) else 0) ≤ F a := by
    intro a
    rw [hFsplit]
    have h2 : 0 ≤ ∑ z₀, ∑ z, τ2 z₀ z * H z a :=
      Finset.sum_nonneg (fun z₀ _ => (hτ2 z₀).2.1 a)
    have h1 : (if μ a = 0 then (1:ℝ) else 0) ≤ ∑ a₀, ∑ z, τ1 a₀ z * H z a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have := (hτ1 a).2 a
      simp only [and_true] at this
      have h3 : 0 ≤ ∑ a₀ ∈ univ.erase a, ∑ z, τ1 a₀ z * H z a := by
        apply Finset.sum_nonneg; intro a₀ _
        refine le_trans ?_ ((hτ1 a₀).2 a)
        split_ifs <;> norm_num
      linarith
    linarith
  have hFnn : ∀ a, 0 ≤ F a := fun a => le_trans (by split_ifs <;> norm_num) (hFge a)
  have hτsupp : ∀ i c, σ i c ≠ 0 → 1 ≤ τ ⟨i, c⟩ := by
    intro i c hc
    have h1 : 0 ≤ ∑ a₀, τ1 a₀ ⟨i, c⟩ := Finset.sum_nonneg (fun a₀ _ => (hτ1 a₀).1 _)
    have h2 : 1 ≤ ∑ z₀, τ2 z₀ ⟨i, c⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, c⟩)]
      have := (hτ2 ⟨i, c⟩).2.2 hc
      have : 0 ≤ ∑ z₀ ∈ univ.erase ⟨i, c⟩, τ2 z₀ ⟨i, c⟩ :=
        Finset.sum_nonneg (fun z₀ _ => (hτ2 z₀).1 _)
      linarith
    simp only [τ]; linarith
  -- the induced mixed profile
  let η : ι → ℝ := fun i => ∑ c, τ ⟨i, c⟩
  have hη : ∀ i, 0 < η i := by
    intro i
    obtain ⟨c, hc⟩ : ∃ c, σ i c ≠ 0 := by
      by_contra h; push_neg at h
      have := (hσ i).2; simp [h] at this
    calc (0:ℝ) < 1 := one_pos
      _ ≤ τ ⟨i, c⟩ := hτsupp i c hc
      _ ≤ η i := Finset.single_le_sum (f := fun c => τ ⟨i, c⟩) (fun c _ => hτ0 _)
          (Finset.mem_univ c)
  let σ' : ∀ i, A i → ℝ := fun i c => τ ⟨i, c⟩ / η i
  have hσ' : IsMixedProfile σ' := by
    intro i
    refine ⟨fun c => div_nonneg (hτ0 _) (hη i).le, ?_⟩
    simp only [σ']; rw [← Finset.sum_div]; exact div_self (hη i).ne'
  have hFform : ∀ a, F a = ∑ j, η j * ∑ c, σ' j c * (u j (Function.update a j c) - u j a) := by
    intro a
    simp only [F, Fintype.sum_sigma, H, σ', Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro c _
    field_simp [(hη j).ne']
  have hE : ∀ i b, ∑ a, productDist (Function.update σ' i (pureLottery b)) a * F a =
      η i * (expU u (productDist σ') i - devU u (productDist σ') i b) := by
    intro i b
    set ρ := Function.update σ' i (pureLottery b) with hρ
    have hρm : IsMixedProfile ρ := isMixedProfile_update hσ' i (isDist_pureLottery b)
    rw [Finset.sum_congr rfl (fun a _ => by rw [hFform a, Finset.mul_sum])]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_eq_zero (s := univ.erase i)]
    · rw [add_zero]
      have e1 : ∑ a, productDist ρ a * (η i * ∑ c, σ' i c * (u i (Function.update a i c) - u i a))
          = η i * ∑ a, productDist ρ a * ∑ c, σ' i c * (u i (Function.update a i c) - u i a) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      rw [e1, hρ, sum_productDist_update σ' i _ (hσ' i).2]
      congr 1
      simp only [sum_pureLottery_mul, Function.update_idem, Function.update_self]
      rw [expU_productDist u σ' hσ' i]
      unfold devU
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro a _
      ring
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_mul, (hσ' i).2, one_mul]
    · intro j hj
      have hji := Finset.ne_of_mem_erase hj
      have hρj : ρ j = σ' j := by rw [hρ, Function.update_of_ne hji]
      have e1 : ∑ a, productDist ρ a * (η j * ∑ c, σ' j c * (u j (Function.update a j c) - u j a))
          = η j * ∑ a, productDist ρ a * ∑ c, σ' j c * (u j (Function.update a j c) - u j a) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      rw [e1]
      have hr := sum_productDist_resample ρ j (by rw [hρj]; exact (hσ' j).2) (u j)
      rw [hρj] at hr
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ' j).2, one_mul]
      rw [← hr, sub_self]
  have hσ'NE : ∀ i b, devU u (productDist σ') i b ≤ expU u (productDist σ') i := by
    intro i b
    have h1 := hE i b
    have h2 : 0 ≤ ∑ a, productDist (Function.update σ' i (pureLottery b)) a * F a :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (productDist_nonneg
        (isMixedProfile_update hσ' i (isDist_pureLottery b)) a) (hFnn a))
    rw [h1] at h2
    have := hη i
    by_contra hc; push_neg at hc
    nlinarith
  have hσ'μ : productDist σ' = μ := by
    have : productDist σ' ∈ CCE u := ⟨isDist_productDist hσ', hσ'NE⟩
    rw [hCCE] at this; exact this
  intro i b hb
  have h1 := hE i b
  set ρ := Function.update σ' i (pureLottery b) with hρ
  have hρm : IsMixedProfile ρ := isMixedProfile_update hσ' i (isDist_pureLottery b)
  have hge : 1 ≤ ∑ a, productDist ρ a * F a := by
    calc (1:ℝ) = ∑ a, productDist ρ a * (if a i = b then 1 else 0) := by
          rw [hρ, marginal_productDist_update σ' hσ' i]; simp [pureLottery]
      _ ≤ ∑ a, productDist ρ a * F a := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (productDist_nonneg hρm a)
          split_ifs with hab
          · have hμa : μ a = 0 := by
              rw [hμdef]; unfold productDist
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hab]; exact hb)
            have := hFge a; rw [if_pos hμa] at this; exact this
          · exact hFnn a
  rw [h1, hσ'μ] at hge
  have := hη i
  by_contra hc; push_neg at hc
  nlinarith

end DelegUnique


namespace DelegUnique

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma sum_dite_ext {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] [Fintype {x // p x}]
    (g : {x // p x} → ℝ) (f : X → ℝ) :
    ∑ x, (if h : p x then g ⟨x, h⟩ else 0) * f x = ∑ y : {x // p x}, g y * f y.1 := by
  symm
  calc ∑ y : {x // p x}, g y * f y.1
      = ∑ y : {x // p x}, (if h : p y.1 then g ⟨y.1, h⟩ else 0) * f y.1 := by
        apply Finset.sum_congr rfl; intro y _; rw [dif_pos y.2]
    _ = ∑ x ∈ univ.filter p, (if h : p x then g ⟨x, h⟩ else 0) * f x :=
        (Finset.sum_subtype _ (by simp) (fun x => (if h : p x then g ⟨x, h⟩ else 0) * f x)).symm
    _ = _ := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        by_contra hp; apply hx; rw [dif_neg hp, zero_mul]

lemma card_subtype_eq_filter {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]
    [Fintype {x // p x}] : Fintype.card {x // p x} = (univ.filter p).card := by
  rw [Fintype.card_congr' rfl (β := {x // p x}), Fintype.card_subtype]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The support size of `σ i`. -/
noncomputable def kk (σ : ∀ i, A i → ℝ) (i : ι) : ℕ := (univ.filter (fun c => σ i c ≠ 0)).card

lemma kk_pos (σ : ∀ i, A i → ℝ) (hσ : IsMixedProfile σ) (i : ι) : 1 ≤ kk σ i := by
  unfold kk
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h
  have := (hσ i).2
  rw [Finset.sum_eq_zero (fun c _ => by simpa using h (Finset.mem_univ c))] at this
  norm_num at this

lemma kk_le_one_eq (σ : ∀ i, A i → ℝ) (i : ι) (h : kk σ i ≤ 1) (c c' : A i) (hc : σ i c ≠ 0)
    (hc' : σ i c' ≠ 0) : c = c' :=
  Finset.card_le_one.1 h c (by simpa using hc) c' (by simpa using hc')

/-- **Rigidity.** At a unique (quasi-strict) CCE, no nonzero direction supported in the support
keeps all binding constraints. -/
theorem rigidity (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (hσ : IsMixedProfile σ)
    (hCCE : CCE u = {productDist σ}) (d : (∀ i, A i) → ℝ) (hd0 : ∑ a, d a = 0)
    (hdsupp : ∀ a, productDist σ a = 0 → d a = 0)
    (hdbind : ∀ i c, σ i c ≠ 0 → devU u d i c ≤ expU u d i) : d = 0 := by
  have hμ : productDist σ ∈ CCE u := by rw [hCCE]; rfl
  have hqs := unique_cce_quasiStrict u σ hσ hCCE
  obtain ⟨ε, hε, hmem⟩ := cce_perturb u hμ hd0 (fun a ha => (hdsupp a ha).ge) (by
    intro i c hb
    apply hdbind i c
    intro h0
    exact (hqs i c h0).ne hb)
  rw [hCCE] at hmem
  funext a
  have := congrFun hmem a
  have : ε * d a = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hε.ne'
  · exact h

lemma productDist_eq_zero_iff (σ : ∀ i, A i → ℝ) (a : ∀ i, A i) :
    productDist σ a = 0 ↔ ∃ i, σ i (a i) = 0 := by
  unfold productDist
  rw [Finset.prod_eq_zero_iff]; simp

/-- **General count.** `∏ k_i ≤ 1 + ∑_{i mixing} k_i`. -/
theorem general_count (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (hσ : IsMixedProfile σ)
    (hCCE : CCE u = {productDist σ}) :
    ∏ i, kk σ i ≤ 1 + ∑ i ∈ univ.filter (fun i => 2 ≤ kk σ i), kk σ i := by
  classical
  set M := univ.filter (fun i => 2 ≤ kk σ i) with hM
  by_contra hlt
  push_neg at hlt
  let X := {a : ∀ i, A i // ∀ i, σ i (a i) ≠ 0}
  let R := Option (Σ i : {i // i ∈ M}, {c : A i // σ i c ≠ 0})
  have hX : Fintype.card X = ∏ i, kk σ i := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi (β := A) (p := fun i c => σ i c ≠ 0)),
      Fintype.card_pi]
    apply Finset.prod_congr rfl; intro i _
    exact card_subtype_eq_filter _
  have hR : Fintype.card R = 1 + ∑ i ∈ M, kk σ i := by
    rw [Fintype.card_option, Fintype.card_sigma, add_comm]
    congr 1
    rw [← Finset.sum_coe_sort M]
    apply Finset.sum_congr rfl; intro i _
    exact card_subtype_eq_filter _
  let F : R → X → ℝ := fun r x => match r with
    | none => 1
    | some ⟨i, c⟩ => u i.1 (Function.update x.1 i.1 c.1) - u i.1 x.1
  obtain ⟨d, hdne, hd⟩ := exists_kernel F (by rw [hX, hR]; exact hlt)
  let D : (∀ i, A i) → ℝ := fun a => if h : ∀ i, σ i (a i) ≠ 0 then d ⟨a, h⟩ else 0
  have hDsum : ∀ f : (∀ i, A i) → ℝ, ∑ a, D a * f a = ∑ x : X, d x * f x.1 :=
    fun f => sum_dite_ext (fun a => ∀ i, σ i (a i) ≠ 0) d f
  have hD0 : D = 0 := by
    apply rigidity u σ hσ hCCE D
    · have := hDsum (fun _ => 1); simp only [mul_one] at this; rw [this]
      have := hd none; simpa [F] using this
    · intro a ha
      rw [productDist_eq_zero_iff] at ha
      obtain ⟨i, hi⟩ := ha
      simp only [D]; rw [dif_neg]; push_neg; exact ⟨i, hi⟩
    · intro i c hc
      rw [← sub_nonpos, devU_sub_expU, hDsum]
      by_cases hiM : i ∈ M
      · have := hd (some ⟨⟨i, hiM⟩, ⟨c, hc⟩⟩)
        simp only [F] at this; rw [this]
      · have hk : kk σ i ≤ 1 := by
          simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hiM; omega
        apply le_of_eq
        apply Finset.sum_eq_zero; intro x _
        have : x.1 i = c := kk_le_one_eq σ i hk _ _ (x.2 i) hc
        rw [← this, Function.update_eq_self, sub_self, mul_zero]
  apply hdne
  funext x
  have := congrFun hD0 x.1
  simp only [D, dif_pos x.2, Pi.zero_apply] at this
  exact this

/-- **Single-player count.** If `i₀` mixes, `k_{i₀} ≤ 1 + ∑_{j mixing, j ≠ i₀} (k_j - 1)`. -/
theorem single_count (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (hσ : IsMixedProfile σ)
    (hCCE : CCE u = {productDist σ}) (i₀ : ι) :
    kk σ i₀ ≤ 1 + ∑ j ∈ (univ.filter (fun i => 2 ≤ kk σ i)).erase i₀, (kk σ j - 1) := by
  classical
  set M := univ.filter (fun i => 2 ≤ kk σ i) with hM
  have hμ : productDist σ ∈ CCE u := by rw [hCCE]; rfl
  have hbind := ne_support_binding u σ hσ hμ.2
  have hex : ∀ j, ∃ c, σ j c ≠ 0 := by
    intro j
    by_contra h; push_neg at h
    have := (hσ j).2; simp [h] at this
  choose c₀ hc₀ using hex
  by_contra hlt
  push_neg at hlt
  let X := {c : A i₀ // σ i₀ c ≠ 0}
  let R := Option (Σ j : {j // j ∈ M.erase i₀}, {c : A j // σ j c ≠ 0 ∧ c ≠ c₀ j})
  have hX : Fintype.card X = kk σ i₀ := card_subtype_eq_filter _
  have hR : Fintype.card R = 1 + ∑ j ∈ M.erase i₀, (kk σ j - 1) := by
    rw [Fintype.card_option, Fintype.card_sigma, add_comm]
    congr 1
    rw [← Finset.sum_coe_sort (M.erase i₀)]
    apply Finset.sum_congr rfl; intro j _
    rw [card_subtype_eq_filter]
    unfold kk
    rw [← Finset.card_erase_of_mem (s := univ.filter (fun c => σ j c ≠ 0)) (a := c₀ j)
      (by simpa using hc₀ j)]
    congr 1
    ext c; simp [and_comm]
  -- the effect of perturbing `i₀`'s strategy on the constraint `(j, c)`
  let Γ : ∀ j, A j → A i₀ → ℝ := fun j c c' =>
    ∑ a, productDist σ a * (u j (Function.update (Function.update a i₀ c') j c) -
      u j (Function.update a i₀ c'))
  let F : R → X → ℝ := fun r x => match r with
    | none => 1
    | some ⟨j, c⟩ => Γ j.1 c.1 x.1
  obtain ⟨δ, hδne, hδ⟩ := exists_kernel F (by rw [hX, hR]; exact hlt)
  let δt : A i₀ → ℝ := fun c => if h : σ i₀ c ≠ 0 then δ ⟨c, h⟩ else 0
  have hδt : ∀ f : A i₀ → ℝ, ∑ c, δt c * f c = ∑ x : X, δ x * f x.1 :=
    fun f => sum_dite_ext (fun c => σ i₀ c ≠ 0) δ f
  have hδsum : ∑ c, δt c = 0 := by
    have := hδt (fun _ => 1); simp only [mul_one] at this; rw [this]
    have := hδ none; simpa [F] using this
  set D := productDist (Function.update σ i₀ δt) with hDdef
  have hDcon : ∀ j c, devU u D j c - expU u D j = ∑ x : X, δ x * Γ j c x.1 := by
    intro j c
    rw [devU_sub_expU, hDdef, sum_productDist_update σ i₀ δt (hσ i₀).2, ← hδt]
    simp only [Γ, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro a _
    ring
  have hD0 : D = 0 := by
    apply rigidity u σ hσ hCCE D
    · rw [hDdef, sum_productDist_update_total σ hσ i₀, hδsum]
    · intro a ha
      rw [productDist_eq_zero_iff] at ha
      obtain ⟨l, hl⟩ := ha
      rw [hDdef, productDist_eq_zero_iff]
      by_cases hli : l = i₀
      · subst hli; exact ⟨l, by simp [δt, hl]⟩
      · exact ⟨l, by rw [Function.update_of_ne hli]; exact hl⟩
    · intro l c hc
      rw [← sub_nonpos]
      apply le_of_eq
      by_cases hli : l = i₀
      · subst hli
        rw [hDdef, devU_productDist_update' u σ l (hσ l).2, hδsum, zero_mul,
          expU_productDist_update' u σ l (hσ l).2]
        rw [Finset.sum_congr rfl (g := fun c' => δt c' * expU u (productDist σ) l) (by
          intro c' _
          by_cases h : σ l c' ≠ 0
          · rw [hbind l c' h]
          · push_neg at h; simp [δt, h])]
        rw [← Finset.sum_mul, hδsum]; ring
      · by_cases hlM : l ∈ M
        · by_cases hcc : c = c₀ l
          · -- dependency: ∑_c' σ_l(c') (devU c' - expU) = 0
            have hdep : ∑ c', σ l c' * (devU u D l c' - expU u D l) = 0 := by
              have he := expU_productDist' u (Function.update σ i₀ δt) l
                (by rw [Function.update_of_ne hli]; exact (hσ l).2)
              simp only [Function.update_of_ne hli] at he
              rw [← hDdef] at he
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ l).2, one_mul]
              rw [← he, sub_self]
            rw [Finset.sum_eq_single (c₀ l)] at hdep
            · rcases mul_eq_zero.1 hdep with h | h
              · exact absurd h (hc₀ l)
              · rw [hcc]; exact h
            · intro c' _ hc'
              by_cases h : σ l c' = 0
              · rw [h, zero_mul]
              · have := hδ (some ⟨⟨l, Finset.mem_erase.2 ⟨hli, hlM⟩⟩, ⟨c', h, hc'⟩⟩)
                simp only [F] at this
                rw [hDcon, this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have := hδ (some ⟨⟨l, Finset.mem_erase.2 ⟨hli, hlM⟩⟩, ⟨c, hc, hcc⟩⟩)
            simp only [F] at this
            rw [hDcon, this]
        · have hk : kk σ l ≤ 1 := by
            simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hlM; omega
          rw [devU_sub_expU]
          apply Finset.sum_eq_zero; intro a _
          by_cases ha : D a = 0
          · rw [ha, zero_mul]
          · have hal : σ l (a l) ≠ 0 := by
              intro h0; apply ha; rw [hDdef, productDist_eq_zero_iff]
              exact ⟨l, by rw [Function.update_of_ne hli]; exact h0⟩
            have : a l = c := kk_le_one_eq σ l hk _ _ hal hc
            rw [← this, Function.update_eq_self, sub_self, mul_zero]
  apply hδne
  funext x
  have h1 := marginal_productDist_update σ hσ i₀ δt x.1
  rw [← hDdef, hD0] at h1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
  simp only [δt, dif_pos x.2] at h1
  exact h1.symm

end DelegUnique


namespace DelegUnique

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma sum_subtype_ne_zero {X : Type*} [Fintype X] (f : X → ℝ) [Fintype {x // f x ≠ 0}] :
    ∑ x : {x // f x ≠ 0}, f x.1 = ∑ x, f x := by
  classical
  rw [← Finset.sum_subtype (univ.filter (fun x => f x ≠ 0)) (by simp) f]
  exact Finset.sum_filter_ne_zero _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

open Classical in
/-- The Nash equilibria of the induced game on `P`. -/
theorem induced_NE_eq (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) (hσ : IsMixedProfile σ)
    (hCCE : CCE u = {productDist σ}) (P : Finset ι) (a₀ : ∀ k, A k)
    (hpure : ∀ l, l ∉ P → σ l = pureLottery (a₀ l)) :
    NE (inducedGame u P σ a₀) = {productDist (fun (k : {l // l ∈ P}) (b : {b : A k.1 // σ k.1 b ≠ 0}) =>
      σ k.1 b.1)} := by
  set μ := productDist σ with hμdef
  have hμ : μ ∈ CCE u := by rw [hCCE]; rfl
  have hqs := unique_cce_quasiStrict u σ hσ hCCE
  set w := inducedGame u P σ a₀ with hw
  let ν' : ∀ (k : {l // l ∈ P}), {b : A k.1 // σ k.1 b ≠ 0} → ℝ := fun k b => σ k.1 b.1
  have hν' : IsMixedProfile ν' := by
    intro k
    refine ⟨fun b => (hσ k.1).1 b.1, ?_⟩
    simp only [ν']
    rw [sum_subtype_ne_zero (σ k.1), (hσ k.1).2]
  let lift : (∀ (k : {l // l ∈ P}), {b : A k.1 // σ k.1 b ≠ 0}) → (∀ l, A l) :=
    fun a' l => if h : l ∈ P then (a' ⟨l, h⟩).1 else a₀ l
  have hwl : ∀ k a', w k a' = u k.1 (lift a') := fun k a' => rfl
  have hlift_inj : Function.Injective lift := by
    intro a' b' h
    funext k
    apply Subtype.ext
    have := congrFun h k.1
    simp only [lift, dif_pos k.2] at this
    exact this
  have hlift_upd : ∀ a' (k : {l // l ∈ P}) (b : {b : A k.1 // σ k.1 b ≠ 0}),
      lift (Function.update a' k b) = Function.update (lift a') k.1 b.1 := by
    intro a' k b
    funext l
    by_cases hl : l ∈ P
    · by_cases hlk : l = k.1
      · obtain ⟨k, hk⟩ := k
        simp only at hlk
        subst hlk
        simp [lift, hl]
      · have hne : (⟨l, hl⟩ : {l // l ∈ P}) ≠ k := fun h => hlk (by rw [← h])
        simp only [lift, dif_pos hl, Function.update_of_ne hne, Function.update_of_ne hlk]
    · have hlk : l ≠ k.1 := fun h => hl (h ▸ k.2)
      simp only [lift, dif_neg hl, Function.update_of_ne hlk]
  have hμlift : ∀ a', μ (lift a') = productDist ν' a' := by
    intro a'
    rw [hμdef]; unfold productDist
    rw [← Finset.prod_subset (Finset.subset_univ P) (by
      intro l _ hl
      simp only [lift, dif_neg hl, hpure l hl]
      simp [pureLottery])]
    rw [← Finset.prod_coe_sort P]
    apply Finset.prod_congr rfl; intro k _
    simp only [lift, dif_pos k.2, ν']
  have hTL : ∀ g : (∀ l, A l) → ℝ, ∑ a', productDist ν' a' * g (lift a') = ∑ a, μ a * g a := by
    intro g
    rw [← Finset.sum_congr rfl (fun a' _ => by rw [← hμlift a'])]
    rw [← Finset.sum_image (f := fun a => μ a * g a) (fun a' _ b' _ h => hlift_inj h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have : μ a = 0 := by
      by_contra hne
      apply ha
      have hall : ∀ l, σ l (a l) ≠ 0 := by
        intro l h0; apply hne; rw [hμdef, productDist_eq_zero_iff]; exact ⟨l, h0⟩
      refine Finset.mem_image.2 ⟨fun k => ⟨a k.1, hall k.1⟩, Finset.mem_univ _, ?_⟩
      funext l
      by_cases hl : l ∈ P
      · simp only [lift, dif_pos hl]
      · simp only [lift, dif_neg hl]
        have := hall l
        rw [hpure l hl] at this
        by_contra hne'
        apply this; simp [pureLottery, Ne.symm hne']
    rw [this, zero_mul]
  -- pushforward
  let push : ((∀ (k : {l // l ∈ P}), {b : A k.1 // σ k.1 b ≠ 0}) → ℝ) → (∀ l, A l) → ℝ :=
    fun η a => ∑ a', η a' * (if lift a' = a then 1 else 0)
  have hpush : ∀ η (g : (∀ l, A l) → ℝ), ∑ a, push η a * g a = ∑ a', η a' * g (lift a') := by
    intro η g
    simp only [push, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    simp [mul_assoc]
  have hpush_lift : ∀ η a', push η (lift a') = η a' := by
    intro η a'
    simp only [push]
    rw [Finset.sum_eq_single a']
    · simp
    · intro b' _ hb'; rw [if_neg (fun h => hb' (hlift_inj h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdevw : ∀ η (k : {l // l ∈ P}) b, devU w η k b = devU u (push η) k.1 b.1 := by
    intro η k b
    unfold devU
    rw [hpush]
    apply Finset.sum_congr rfl; intro a' _
    rw [hwl, hlift_upd]
  have hexpw : ∀ η (k : {l // l ∈ P}), expU w η k = expU u (push η) k.1 := by
    intro η k
    unfold expU
    rw [hpush]
    simp only [hwl]
  have hdevμ : ∀ (k : {l // l ∈ P}) b, devU w (productDist ν') k b = devU u μ k.1 b.1 := by
    intro k b
    unfold devU
    rw [← hTL]
    apply Finset.sum_congr rfl; intro a' _
    rw [hwl, hlift_upd]
  have hexpμ : ∀ (k : {l // l ∈ P}), expU w (productDist ν') k = expU u μ k.1 := by
    intro k
    unfold expU
    rw [← hTL]
    simp only [hwl]
  ext η
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨η', hη', rfl, hNEη⟩
    set η := productDist η'
    have hηd : IsDist η := isDist_productDist hη'
    let d : (∀ l, A l) → ℝ := fun a => push η a + (-1) * μ a
    have hd0 : ∑ a, d a = 0 := by
      have h1 := hpush η (fun _ => 1)
      simp only [mul_one] at h1
      simp only [d, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hηd.2, hμ.1.2]; ring
    have hdsupp : ∀ a, μ a = 0 → 0 ≤ d a := by
      intro a ha
      simp only [d, ha, mul_zero, add_zero, push]
      exact Finset.sum_nonneg (fun a' _ => mul_nonneg (hηd.1 a') (by split_ifs <;> norm_num))
    have hdbind : ∀ l c, devU u μ l c = expU u μ l → devU u d l c ≤ expU u d l := by
      intro l c hb
      have hc : σ l c ≠ 0 := fun h0 => (hqs l c h0).ne hb
      simp only [d]
      rw [devU_lin, expU_lin, hb]
      by_cases hl : l ∈ P
      · have h1 := hNEη ⟨l, hl⟩ ⟨c, hc⟩
        rw [hdevw, hexpw] at h1
        simp only at h1
        linarith
      · have hcl : c = a₀ l := by
          by_contra hne; apply hc; rw [hpure l hl]; simp [pureLottery, hne]
        have : devU u (push η) l c = expU u (push η) l := by
          unfold devU expU
          rw [hpush, hpush]
          apply Finset.sum_congr rfl; intro a' _
          congr 2
          rw [hcl]
          apply Function.update_eq_self_iff.2
          simp [lift, hl]
        linarith
    obtain ⟨ε, hε, hmem⟩ := cce_perturb u hμ hd0 hdsupp hdbind
    rw [hCCE] at hmem
    funext a'
    have h1 := congrFun hmem (lift a')
    have h2 : ε * d (lift a') = 0 := by
      have : μ (lift a') + ε * d (lift a') = μ (lift a') := h1
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hε.ne'
    · simp only [d, hpush_lift] at h
      rw [hμlift] at h
      change η a' = productDist ν' a'
      linarith
  · rintro rfl
    refine ⟨ν', hν', rfl, fun k b => ?_⟩
    rw [hdevμ, hexpμ]
    exact hμ.2 k.1 b.1

end DelegUnique


namespace DelegUnique

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Arithmetic core of Lemma C.1: with at least three factors `≥ 2`, the product exceeds the sum
by at least `2`. -/
lemma sum_add_two_le_prod {κ : Type*} [DecidableEq κ] (M : Finset κ) (k : κ → ℕ)
    (hk : ∀ i ∈ M, 2 ≤ k i) (h3 : 3 ≤ M.card) : ∑ i ∈ M, k i + 2 ≤ ∏ i ∈ M, k i := by
  induction M using Finset.induction_on with
  | empty => simp at h3
  | insert x M hx ih =>
    rw [Finset.card_insert_of_notMem hx] at h3
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hkx := hk x (Finset.mem_insert_self x M)
    have hk' : ∀ i ∈ M, 2 ≤ k i := fun i hi => hk i (Finset.mem_insert_of_mem hi)
    rcases (show M.card = 2 ∨ 3 ≤ M.card by omega) with h2 | h3'
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
      rw [Finset.sum_pair hab, Finset.prod_pair hab]
      have ha := hk' a (by simp)
      have hb := hk' b (by simp)
      nlinarith [Nat.mul_le_mul ha hb, Nat.mul_le_mul hkx (Nat.mul_le_mul ha hb)]
    · have := ih hk' h3'
      have hP : 2 ≤ ∏ i ∈ M, k i := by omega
      nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

lemma pure_of_kk_le_one (σ : ∀ i, A i → ℝ) (hσ : IsMixedProfile σ) (i : ι) (hk : kk σ i ≤ 1)
    (c : A i) (hc : σ i c ≠ 0) : σ i = pureLottery c := by
  have hoff : ∀ x, x ≠ c → σ i x = 0 := by
    intro x hx; by_contra h; exact hx (kk_le_one_eq σ i hk x c h hc)
  have hc1 : σ i c = 1 := by
    have := (hσ i).2
    rw [Finset.sum_eq_single c (fun x _ hx => hoff x hx) (by simp)] at this
    exact this
  funext x
  unfold pureLottery
  split_ifs with h
  · rw [h, hc1]
  · exact hoff x h

lemma supportCard_eq_kk (σ : ∀ i, A i → ℝ) (i : ι) : supportCard (σ i) = kk σ i := by
  unfold supportCard kk
  rw [show {x | σ i x ≠ 0} = ↑(univ.filter fun x => σ i x ≠ 0) by ext; simp,
    Set.ncard_coe_finset]

open Classical in
/-- **Proposition 4.2.** -/
theorem proposition_4_2_core (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : CCE u = {μ}) :
    ∃ ν : ∀ i, A i → ℝ, IsMixedProfile ν ∧ μ = productDist ν ∧ μ ∈ NE u ∧
      ((∀ i, IsPureLottery (ν i)) ∨
        ∃ i j : ι, i ≠ j ∧ supportCard (ν i) = 2 ∧ supportCard (ν j) = 2 ∧
          ∃ a₀ : ∀ k, A k, (∀ k, k ≠ i → k ≠ j → ν k = pureLottery (a₀ k)) ∧
            IsMatchingPenniesType (inducedGame u {i, j} ν a₀)) := by
  obtain ⟨σ, hσ, rfl, hNE⟩ := unique_cce_is_productNE hA u μ hμ
  refine ⟨σ, hσ, rfl, ⟨σ, hσ, rfl, hNE⟩, ?_⟩
  have hex : ∀ j, ∃ c, σ j c ≠ 0 := by
    intro j
    by_contra h; push_neg at h
    have := (hσ j).2; simp [h] at this
  choose c₀ hc₀ using hex
  set M := univ.filter (fun i => 2 ≤ kk σ i) with hM
  have hkpos := kk_pos σ hσ
  have hmemM : ∀ i, i ∈ M ↔ 2 ≤ kk σ i := by intro i; simp [hM]
  have hnotM : ∀ i, i ∉ M → σ i = pureLottery (c₀ i) := by
    intro i hi
    rw [hmemM] at hi
    exact pure_of_kk_le_one σ hσ i (by omega) (c₀ i) (hc₀ i)
  have hGC := general_count u σ hσ hμ
  rw [← hM] at hGC
  have hprodM : ∏ i, kk σ i = ∏ i ∈ M, kk σ i := by
    symm
    apply Finset.prod_subset (Finset.subset_univ M)
    intro i _ hi
    rw [hmemM] at hi
    have := hkpos i; omega
  rw [hprodM] at hGC
  rcases (Nat.lt_or_ge M.card 3) with h3 | h3
  · interval_cases hc : M.card
    · -- nobody mixes
      left
      intro i
      have hi : i ∉ M := by rw [Finset.card_eq_zero] at hc; rw [hc]; simp
      exact ⟨c₀ i, hnotM i hi⟩
    · exfalso
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
      have hsc := single_count u σ hσ hμ i
      rw [← hM, hi] at hsc
      have : 2 ≤ kk σ i := (hmemM i).1 (by rw [hi]; simp)
      simp at hsc
      omega
    · right
      obtain ⟨x, y, hxy, hxyM⟩ := Finset.card_eq_two.1 hc
      have hsx := single_count u σ hσ hμ x
      have hsy := single_count u σ hσ hμ y
      rw [← hM, hxyM] at hsx hsy
      have e1 : ({x, y} : Finset ι).erase x = {y} :=
        Finset.erase_insert (by simp [hxy])
      have e2 : ({x, y} : Finset ι).erase y = {x} := by
        rw [Finset.pair_comm]; exact Finset.erase_insert (by simp [Ne.symm hxy])
      rw [e1, Finset.sum_singleton] at hsx
      rw [e2, Finset.sum_singleton] at hsy
      rw [hxyM, Finset.prod_pair hxy, Finset.sum_pair hxy] at hGC
      have hx2 : 2 ≤ kk σ x := (hmemM x).1 (by rw [hxyM]; simp)
      have hy2 : 2 ≤ kk σ y := (hmemM y).1 (by rw [hxyM]; simp)
      have hxyeq : kk σ x = kk σ y := by omega
      have hx : kk σ x = 2 := by
        rw [← hxyeq] at hGC
        nlinarith
      have hy : kk σ y = 2 := by omega
      have hpureP : ∀ l, l ∉ ({x, y} : Finset ι) → σ l = pureLottery (c₀ l) := by
        intro l hl; rw [← hxyM] at hl; exact hnotM l hl
      refine ⟨x, y, hxy, by rw [supportCard_eq_kk, hx], by rw [supportCard_eq_kk, hy], c₀,
        fun k hkx hky => hpureP k (by simp [hkx, hky]), ?_⟩
      refine ⟨by rw [Fintype.card_coe, Finset.card_pair hxy], fun k => ?_,
        fun k b => σ k.1 b.1, fun k => ⟨fun b => (hσ k.1).1 b.1, ?_⟩,
        induced_NE_eq u σ hσ hμ {x, y} c₀ hpureP, fun k b => ?_⟩
      · rw [card_subtype_eq_filter]
        have := k.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · rw [h]; exact hx
        · rw [h]; exact hy
      · rw [sum_subtype_ne_zero (σ k.1), (hσ k.1).2]
      · exact lt_of_le_of_ne ((hσ k.1).1 b.1) (Ne.symm b.2)
  · exfalso
    have := sum_add_two_le_prod M (kk σ) (fun i hi => (hmemM i).1 hi) h3
    omega

end DelegUnique

open Classical DelegUnique in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : CCE u = {μ}) :
    ∃ ν : ∀ i, A i → ℝ, IsMixedProfile ν ∧ μ = productDist ν ∧ μ ∈ NE u ∧
      ((∀ i, IsPureLottery (ν i)) ∨
        ∃ i j : ι, i ≠ j ∧ supportCard (ν i) = 2 ∧ supportCard (ν j) = 2 ∧
          ∃ a₀ : ∀ k, A k, (∀ k, k ≠ i → k ≠ j → ν k = pureLottery (a₀ k)) ∧
            IsMatchingPenniesType (inducedGame u {i, j} ν a₀)) :=
  DelegUnique.proposition_4_2_core hA u μ hμ
