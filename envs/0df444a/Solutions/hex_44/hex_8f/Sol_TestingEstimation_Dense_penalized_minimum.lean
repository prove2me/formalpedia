-- Prove2me | solution 1 for TestingEstimation.Dense.penalized_minimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:47:31.734418+00:00
-- url     : https://prove2.me/submissions/998add11-dd74-484f-a5fe-93cc107b3b7a

import Definitions.hex_2f.hex_71.Def_TestingEstimation_Dense_Objective

noncomputable section

namespace TestingEstimation.Dense
namespace FACore
attribute [local instance] Classical.propDecidable

def fac (w : ℝ) (b : Bool) : ℝ := if b then w else 1 - w

lemma mass_eq {n : ℕ} (W : WGraph n) (J : Graph n) :
    roundingMass W J = ∏ e, fac (W e) (J e) := rfl

lemma fac_lin (p : ℝ) (b : Bool) : fac p b = (1 - p) * fac 0 b + p * fac 1 b := by
  cases b <;> simp [fac]

lemma mass_update {n : ℕ} (W : WGraph n) (e : Edge n) (p : UnitWeight) (J : Graph n) :
    roundingMass (Function.update W e p) J =
      (1 - (p:ℝ)) * roundingMass (Function.update W e ⟨0, by norm_num⟩) J +
      (p:ℝ) * roundingMass (Function.update W e ⟨1, by norm_num⟩) J := by
  simp only [mass_eq]
  have key : ∀ q : UnitWeight, ∏ e', fac ((Function.update W e q) e' : ℝ) (J e') =
      fac (q:ℝ) (J e) * ∏ e' ∈ Finset.univ.erase e, fac (W e' : ℝ) (J e') := by
    intro q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [key, key, key, fac_lin (p:ℝ) (J e)]
  ring

lemma mass_weighted {n : ℕ} (J0 J : Graph n) :
    roundingMass (weighted J0) J = if J = J0 then 1 else 0 := by
  rw [mass_eq]
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one
    intro e _
    cases hJ : J e <;> simp [fac, weighted, hJ]
  · obtain ⟨e, he⟩ : ∃ e, J e ≠ J0 e := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    cases hJ : J e <;> cases hJ0 : J0 e <;> simp_all [fac, weighted]

lemma rexp_weighted {n : ℕ} (J0 : Graph n) (h : Graph n → ℝ) :
    roundingExpectation (weighted J0) h = h J0 := by
  unfold roundingExpectation
  simp [mass_weighted]

theorem expand {n : ℕ} (g : WGraph n → ℝ) (hg : Multiaffine g) (W : WGraph n) :
    g W = roundingExpectation W (fun J => g (weighted J)) := by

  suffices H : ∀ S : Finset (Edge n), ∀ W : WGraph n,
      (∀ e, e ∉ S → ((W e : ℝ) = 0 ∨ (W e : ℝ) = 1)) →
      g W = roundingExpectation W (fun J => g (weighted J)) by
    exact H Finset.univ W (fun e he => absurd (Finset.mem_univ e) he)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro W hW
    let J0 : Graph n := fun e => decide ((W e : ℝ) = 1)
    have hWJ : W = weighted J0 := by
      funext e
      apply Subtype.ext
      have hWe := hW e (Finset.notMem_empty e)
      simp only [weighted, J0, decide_eq_true_eq]
      split_ifs with h1
      · exact h1
      · rcases hWe with h | h
        · exact h
        · exact absurd h h1
    rw [hWJ, rexp_weighted]
  | insert e S heS ih =>
    intro W hW
    have hW0 : ∀ q : UnitWeight, ((q:ℝ) = 0 ∨ (q:ℝ) = 1) →
        ∀ x, x ∉ S → (((Function.update W e q) x : ℝ) = 0 ∨ ((Function.update W e q) x : ℝ) = 1) := by
      intro q hq x hx
      by_cases hxe : x = e
      · subst hxe; simpa using hq
      · rw [Function.update_of_ne hxe]
        exact hW x (by simp [hxe, hx])
    have e0 := ih (Function.update W e ⟨0, by norm_num⟩) (hW0 _ (Or.inl rfl))
    have e1 := ih (Function.update W e ⟨1, by norm_num⟩) (hW0 _ (Or.inr rfl))
    have hWW : W = Function.update W e (W e) := by simp
    rw [hWW, hg W e (W e), e0, e1]
    unfold roundingExpectation
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    rw [mass_update W e (W e) J]
    ring

lemma mass_nonneg {n : ℕ} (W : WGraph n) (J : Graph n) : 0 ≤ roundingMass W J := by
  rw [mass_eq]
  apply Finset.prod_nonneg
  intro e _
  rcases (W e).property with ⟨h0, h1⟩
  cases J e <;> simp [fac] <;> linarith

lemma multiaffine_const {n : ℕ} (c : ℝ) : Multiaffine (fun _ : WGraph n => c) := by
  intro W e p; ring

lemma mass_sum {n : ℕ} (W : WGraph n) : ∑ J, roundingMass W J = 1 := by
  have := expand (fun _ => (1:ℝ)) (multiaffine_const 1) W
  unfold roundingExpectation at this
  simpa using this.symm

lemma rexp_le {n : ℕ} (W : WGraph n) (h : Graph n → ℝ) (c : ℝ) (hc : ∀ J, h J ≤ c) :
    roundingExpectation W h ≤ c := by
  unfold roundingExpectation
  calc ∑ J, roundingMass W J * h J ≤ ∑ J, roundingMass W J * c :=
        Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left (hc J) (mass_nonneg W J))
    _ = c := by rw [← Finset.sum_mul, mass_sum, one_mul]

lemma le_rexp {n : ℕ} (W : WGraph n) (h : Graph n → ℝ) (c : ℝ) (hc : ∀ J, c ≤ h J) :
    c ≤ roundingExpectation W h := by
  unfold roundingExpectation
  calc c = ∑ J, roundingMass W J * c := by rw [← Finset.sum_mul, mass_sum, one_mul]
    _ ≤ ∑ J, roundingMass W J * h J :=
        Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left (hc J) (mass_nonneg W J))

theorem fact1 {n : ℕ} (g : WGraph n → ℝ) (hg : Multiaffine g) :
    (∀ W, g W = roundingExpectation W (fun J => g (weighted J))) ∧
    sInf (Set.range g) = sInf (Set.range (fun J : Graph n => g (weighted J))) ∧
    IsLeast (Set.range g) (sInf (Set.range g)) ∧
    IsLeast (Set.range (fun J : Graph n => g (weighted J)))
      (sInf (Set.range (fun J : Graph n => g (weighted J)))) := by
  obtain ⟨J0, -, hJ0⟩ := Finset.exists_min_image Finset.univ (fun J : Graph n => g (weighted J))
    Finset.univ_nonempty
  have L1 : IsLeast (Set.range (fun J : Graph n => g (weighted J))) (g (weighted J0)) := by
    refine ⟨⟨J0, rfl⟩, ?_⟩
    rintro _ ⟨J, rfl⟩
    exact hJ0 J (Finset.mem_univ _)
  have L2 : IsLeast (Set.range g) (g (weighted J0)) := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨W, rfl⟩
    rw [expand g hg W]
    exact le_rexp W _ _ (fun J => hJ0 J (Finset.mem_univ _))
  rw [L1.csInf_eq, L2.csInf_eq]
  exact ⟨expand g hg, rfl, L2, L1⟩

lemma multiaffine_add {n : ℕ} {g h : WGraph n → ℝ} (hg : Multiaffine g) (hh : Multiaffine h) :
    Multiaffine (fun W => g W + h W) := by
  intro W e p; simp only; rw [hg W e p, hh W e p]; ring

lemma multiaffine_smul {n : ℕ} {g : WGraph n → ℝ} (c : ℝ) (hg : Multiaffine g) :
    Multiaffine (fun W => c * g W) := by
  intro W e p; simp only; rw [hg W e p]; ring

lemma multiaffine_sum {n : ℕ} {ι : Type*} (s : Finset ι) {g : ι → WGraph n → ℝ}
    (hg : ∀ i ∈ s, Multiaffine (g i)) : Multiaffine (fun W => ∑ i ∈ s, g i W) := by
  intro W e p
  simp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => hg i hi W e p)

lemma multiaffine_coord {n : ℕ} (e' : Edge n) : Multiaffine (fun W : WGraph n => (W e' : ℝ)) := by
  intro W e p
  by_cases h : e' = e
  · subst h; simp
  · simp [Function.update_of_ne h]; ring

lemma multiaffine_rexp {n : ℕ} (h : Graph n → ℝ) :
    Multiaffine (fun W : WGraph n => roundingExpectation W h) := by
  intro W e p
  unfold roundingExpectation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  rw [mass_update W e p J]; ring

lemma multiaffine_mean {n : ℕ} {ι : Type*} [Fintype ι] {g : ι → WGraph n → ℝ}
    (hg : ∀ i, Multiaffine (g i)) : Multiaffine (fun W => mean (fun i => g i W)) := by
  unfold mean
  have : Multiaffine (fun W => (1 / (Fintype.card ι : ℝ)) * ∑ i, g i W) :=
    multiaffine_smul _ (multiaffine_sum _ (fun i _ => hg i))
  intro W e p
  have h := this W e p
  simp only [one_div] at h
  simp only [div_eq_inv_mul]
  linarith [h]

def Lcost {n : ℕ} (G : Graph n) (W : WGraph n) : ℝ :=
  inner (fun e => bit (G e)) (fun _ => 1) + inner (values W) (fun e => 1 - 2 * bit (G e))

lemma multiaffine_Lcost {n : ℕ} (G : Graph n) : Multiaffine (Lcost G) := by
  unfold Lcost
  apply multiaffine_add (multiaffine_const _)
  unfold inner
  apply multiaffine_mean
  intro e
  have := multiaffine_smul (1 - 2 * bit (G e)) (multiaffine_coord e)
  intro W e' p
  have h := this W e' p
  simp only [values] at h ⊢
  linarith [h]

lemma mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean f + mean g = mean (fun a => f a + g a) := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

lemma Lcost_weighted {n : ℕ} (G J : Graph n) : Lcost G (weighted J) = editDistance G J := by
  unfold Lcost inner editDistance
  rw [mean_add]
  congr 1
  funext e
  cases hG : G e <;> cases hJ : J e <;> simp [bit, values, weighted, hG, hJ] <;> norm_num

lemma mean_nonneg' {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f := by
  unfold mean; exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

lemma mean_le_one {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ a, f a ≤ 1) : mean f ≤ 1 := by
  unfold mean
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hc | hc
  · simp [hc]
  · rw [div_le_one (by exact_mod_cast hc)]
    calc ∑ a, f a ≤ ∑ _a : α, (1:ℝ) := Finset.sum_le_sum (fun a _ => h a)
      _ = Fintype.card α := by simp

lemma editDistance_nonneg {n : ℕ} (G J : Graph n) : 0 ≤ editDistance G J :=
  mean_nonneg' _ (fun _ => abs_nonneg _)

lemma editDistance_le_one {n : ℕ} (G J : Graph n) : editDistance G J ≤ 1 := by
  apply mean_le_one
  intro e
  cases G e <;> cases J e <;> simp [bit]

lemma cost_eq_L {n : ℕ} (G : Graph n) (W : WGraph n) : cost G W = Lcost G W := by
  rw [expand (Lcost G) (multiaffine_Lcost G) W]
  unfold cost
  congr 1
  funext J
  rw [Lcost_weighted]

theorem fact3 {n : ℕ} (G : Graph n) :
    (∀ W : WGraph n, 0 ≤ cost G W ∧ cost G W ≤ 1 ∧
      cost G W = inner (fun e => bit (G e)) (fun _ => 1) +
        inner (values W) (fun e => 1 - 2 * bit (G e))) ∧
    AffineOnCube (cost G) ∧
    (∀ J : Graph n, cost G (weighted J) = editDistance G J) := by
  refine ⟨fun W => ⟨?_, ?_, cost_eq_L G W⟩, ?_, ?_⟩
  · exact le_rexp W _ 0 (fun J => editDistance_nonneg G J)
  · exact rexp_le W _ 1 (fun J => editDistance_le_one G J)
  · intro p W Z
    rw [cost_eq_L, cost_eq_L, cost_eq_L]
    unfold Lcost inner mean
    simp only [values, mix]
    have : ∑ e, ((1 - (p:ℝ)) * (W e : ℝ) + (p:ℝ) * (Z e : ℝ)) * (1 - 2 * bit (G e)) =
        (1 - (p:ℝ)) * ∑ e, (W e : ℝ) * (1 - 2 * bit (G e)) +
        (p:ℝ) * ∑ e, (Z e : ℝ) * (1 - 2 * bit (G e)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [this]
    ring
  · intro J
    unfold cost
    rw [rexp_weighted]

lemma mkEdge_val {n : ℕ} (u w : Fin n) (h : u ≠ w) :
    (mkEdge u w h).val = if u < w then (u, w) else (w, u) := by
  unfold mkEdge; split_ifs <;> rfl

lemma mapEdge_injective {s n : ℕ} (v : Fin s ↪ Fin n) : Function.Injective (mapEdge v) := by
  intro e e' hee
  have h1 := congrArg Subtype.val hee
  unfold mapEdge at h1
  rw [mkEdge_val, mkEdge_val] at h1
  have he := e.property
  have he' := e'.property
  apply Subtype.ext
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨a', b'⟩, hab'⟩ := e'
  simp only at h1 he he' ⊢
  split_ifs at h1 with c1 c2 c2
  · simp only [Prod.mk.injEq] at h1
    rw [v.injective h1.1, v.injective h1.2]
  · simp only [Prod.mk.injEq] at h1
    have x1 := v.injective h1.1
    have x2 := v.injective h1.2
    subst x1 x2
    exact absurd (he.trans he') (lt_irrefl _)
  · simp only [Prod.mk.injEq] at h1
    have x1 := v.injective h1.1
    have x2 := v.injective h1.2
    subst x1 x2
    exact absurd (he.trans he') (lt_irrefl _)
  · simp only [Prod.mk.injEq] at h1
    rw [v.injective h1.1, v.injective h1.2]

lemma multiaffine_induced {s n : ℕ} (v : Fin s ↪ Fin n) {g : WGraph s → ℝ}
    (hg : Multiaffine g) : Multiaffine (fun W : WGraph n => g (inducedW W v)) := by
  intro W e p
  simp only
  by_cases hex : ∃ e0, mapEdge v e0 = e
  · obtain ⟨e0, rfl⟩ := hex
    have key : ∀ q : UnitWeight, inducedW (Function.update W (mapEdge v e0) q) v =
        Function.update (inducedW W v) e0 q := by
      intro q
      funext x
      unfold inducedW
      by_cases hx : x = e0
      · subst hx; simp
      · rw [Function.update_of_ne hx, Function.update_of_ne]
        intro hc; exact hx (mapEdge_injective v hc)
    rw [key, key, key]
    exact hg _ e0 p
  · have key : ∀ q : UnitWeight, inducedW (Function.update W e q) v = inducedW W v := by
      intro q
      funext x
      unfold inducedW
      rw [Function.update_of_ne]
      intro hc; exact hex ⟨x, hc⟩
    rw [key, key, key]
    ring

lemma multiaffine_phi {s : ℕ} (f : Rule s) : Multiaffine (phi f) := by
  unfold phi; exact multiaffine_rexp _

lemma multiaffine_rejection {s n : ℕ} (f : Rule s) : Multiaffine (rejection (n := n) f) := by
  unfold rejection
  exact multiaffine_mean (fun v => multiaffine_induced v (multiaffine_phi f))

lemma phi_weighted {s : ℕ} (f : Rule s) (J : Graph s) : phi f (weighted J) = ruleValue f J := by
  unfold phi; rw [rexp_weighted]

lemma rejection_weighted {s n : ℕ} (f : Rule s) (J : Graph n) :
    rejection f (weighted J) = graphRej f J := by
  unfold rejection graphRej
  congr 1
  funext v
  have : inducedW (weighted J) v = weighted (induced J v) := rfl
  rw [this, phi_weighted]

lemma phi_perm {s : ℕ} (f : Rule s) (hf : SymmetricRule f) (Y : WGraph s)
    (σ : Equiv.Perm (Fin s)) : phi f (inducedW Y σ.toEmbedding) = phi f Y := by
  have hM : Function.Bijective (mapEdge σ.toEmbedding) :=
    (Finite.injective_iff_bijective).1 (mapEdge_injective _)
  set E := Equiv.ofBijective _ hM with hE
  unfold phi roundingExpectation
  rw [← Equiv.sum_comp (E.symm.arrowCongr (Equiv.refl Bool))]
  apply Finset.sum_congr rfl
  intro J _
  have hJ : (E.symm.arrowCongr (Equiv.refl Bool)) J = fun x => J (E x) := by
    funext x; simp [Equiv.arrowCongr_apply]
  rw [hJ]
  congr 1
  · rw [mass_eq, mass_eq]
    exact Fintype.prod_equiv E (fun x => fac ((inducedW Y σ.toEmbedding) x : ℝ) (J (E x)))
      (fun x => fac (Y x : ℝ) (J x)) (fun x => rfl)
  · unfold ruleValue
    have : (fun x => J (E x)) = induced J σ.toEmbedding := rfl
    rw [this, hf]

theorem fact2 {s n : ℕ} (f : Rule s) (hf : SymmetricRule f) :
    (∀ (Y : WGraph s) (σ : Equiv.Perm (Fin s)),
      phi f (inducedW Y σ.toEmbedding) = phi f Y) ∧
    Multiaffine (phi f) ∧ Multiaffine (rejection (n := n) f) ∧
    (∀ W : WGraph n, rejection f W =
      roundingExpectation W (fun J => rejection f (weighted J))) ∧
    (∀ J : Graph n, rejection f (weighted J) = graphRej f J) :=
  ⟨fun Y σ => phi_perm f hf Y σ, multiaffine_phi f, multiaffine_rejection f,
    fun W => expand _ (multiaffine_rejection f) W, rejection_weighted f⟩

lemma mean_mono {α : Type*} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

lemma editDistance_triangle {n : ℕ} (G J H : Graph n) :
    editDistance G H ≤ editDistance G J + editDistance J H := by
  unfold editDistance
  rw [mean_add]
  apply mean_mono
  intro e
  exact abs_sub_le _ _ _

lemma distance_eq {n : ℕ} (P : Property) (G : Graph n) (hne : (P.graphs n).Nonempty) (hn : 2 ≤ n) :
    distance P G = sInf {r | ∃ H ∈ P.graphs n, editDistance G H = r} := by
  unfold distance; rw [if_pos hne, if_neg (by omega)]

lemma distance_attained {n : ℕ} (P : Property) (G : Graph n) (hne : (P.graphs n).Nonempty)
    (hn : 2 ≤ n) :
    (∃ H ∈ P.graphs n, editDistance G H = distance P G) ∧
    (∀ H ∈ P.graphs n, distance P G ≤ editDistance G H) := by
  rw [distance_eq P G hne hn]
  set S := {r | ∃ H ∈ P.graphs n, editDistance G H = r}
  have hfin : S.Finite := (Set.finite_range (editDistance G)).subset (by
    rintro r ⟨H, -, rfl⟩; exact ⟨H, rfl⟩)
  obtain ⟨H0, hH0⟩ := hne
  have hSne : S.Nonempty := ⟨_, H0, hH0, rfl⟩
  refine ⟨hSne.csInf_mem hfin, fun H hH => csInf_le ⟨0, ?_⟩ ⟨H, hH, rfl⟩⟩
  rintro r ⟨H', -, rfl⟩
  exact editDistance_nonneg _ _

lemma graphRej_nonneg {s n : ℕ} (f : Rule s) (J : Graph n) : 0 ≤ graphRej f J := by
  unfold graphRej
  apply mean_nonneg'
  intro v
  unfold ruleValue
  exact_mod_cast (f.bounds _).1

lemma energy_weighted {s n : ℕ} (f : Rule s) (G J : Graph n) :
    energy f G (weighted J) = editDistance G J + 2 * graphRej f J := by
  unfold energy
  rw [rejection_weighted]
  unfold cost
  rw [rexp_weighted]

theorem lemma1 {s n : ℕ} (hs : 2 ≤ s) (hn : s ≤ n)
    (P : Property) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ (1:ℝ)/3)
    (f : Rule s) (hN2 : CanonicalGuarantees P τ n f)
    (G : Graph n) :
    minimumEnergy f G = graphMinimumEnergy f G ∧
    IsLeast (Set.range (energy f G)) (minimumEnergy f G) ∧
    IsLeast (Set.range (fun J : Graph n => editDistance G J + 2 * graphRej f J))
      (graphMinimumEnergy f G) ∧
    ((P.graphs n).Nonempty →
      distance P G - τ ≤ minimumEnergy f G ∧
      minimumEnergy f G ≤ distance P G + 2*τ) := by
  have hmult : Multiaffine (energy f G) := by
    unfold energy
    exact multiaffine_add (by unfold cost; exact multiaffine_rexp _)
      (multiaffine_smul 2 (multiaffine_rejection f))
  obtain ⟨-, h2, h3, h4⟩ := fact1 (energy f G) hmult
  have hfun : (fun J : Graph n => energy f G (weighted J)) =
      (fun J : Graph n => editDistance G J + 2 * graphRej f J) := by
    funext J; exact energy_weighted f G J
  rw [hfun] at h2 h4
  have heq : minimumEnergy f G = graphMinimumEnergy f G := h2
  refine ⟨heq, h3, h4, ?_⟩
  intro hne
  have hn2 : 2 ≤ n := le_trans hs hn
  obtain ⟨⟨H, hHP, hHd⟩, hlow⟩ := distance_attained P G hne hn2
  obtain ⟨⟨J0, hJ0⟩, hJ0min⟩ := h4
  rw [heq]
  unfold graphMinimumEnergy
  constructor
  · rw [← hJ0]
    simp only
    have hdle1 : distance P G ≤ 1 := hHd ▸ editDistance_le_one G H
    by_cases hJ : distance P J0 < τ
    · obtain ⟨⟨H', hH'P, hH'd⟩, -⟩ := distance_attained P J0 hne hn2
      have t1 := hlow H' hH'P
      have t2 := editDistance_triangle G J0 H'
      have t3 := graphRej_nonneg f J0
      linarith
    · have hr := (hN2 J0).2 (le_of_not_gt hJ)
      have t2 := editDistance_nonneg G J0
      linarith
  · have := hJ0min ⟨H, rfl⟩
    have hr := (hN2 H).1 hHP
    rw [← hHd]
    linarith

end FACore
end TestingEstimation.Dense

open TestingEstimation.Dense

theorem solution {s n : ℕ} (hs : 2 ≤ s) (hn : s ≤ n)
    (P : Property) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ (1:ℝ)/3)
    (f : Rule s) (hf : SymmetricRule f) (hN2 : CanonicalGuarantees P τ n f)
    (G : Graph n) :
    minimumEnergy f G = graphMinimumEnergy f G ∧
    IsLeast (Set.range (energy f G)) (minimumEnergy f G) ∧
    IsLeast (Set.range (fun J : Graph n => editDistance G J + 2 * graphRej f J))
      (graphMinimumEnergy f G) ∧
    ((P.graphs n).Nonempty →
      distance P G - τ ≤ minimumEnergy f G ∧
      minimumEnergy f G ≤ distance P G + 2*τ) :=
  FACore.lemma1 hs hn P τ hτ hτ' f hN2 G
