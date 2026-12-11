-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P22.gaussian_map_parity
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:53:25.174352+00:00
-- url     : https://prove2.me/submissions/aea86e86-b451-46f2-bfaa-ba34121c8501

import Definitions.hex_e0.hex_fe.Def_QAlgorithms_Papers_Independent_Intake100_P22
noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intake100.P22

open QAlgorithms.Papers.Independent.Advance50.P19
  (CARSystem Major monomial wick totalFermionParity)

open QAlgorithms.Papers.Independent.Information100.P21 (Op)

attribute [local instance] Classical.propDecidable Classical.decEq

lemma grassVar_apply {d : ℕ} {a : Fin d} (T : Finset (Fin d)) :
    grassVar d a.val T = if T = {a} then 1 else 0 := by
  unfold grassVar
  by_cases h : T = {a}
  · subst h; simp
  · rw [if_neg h]
    apply if_neg
    rintro ⟨i, hi, hT⟩
    apply h
    have : i = a := Fin.ext hi
    subst this; exact hT

lemma grassVar_apply' {d : ℕ} {a : ℕ} (ha : a < d) (T : Finset (Fin d)) :
    grassVar d a T = if T = {⟨a, ha⟩} then 1 else 0 := by
  have h := grassVar_apply (a := ⟨a, ha⟩) T
  simpa using h

-- grassMul of grassVar with arbitrary g: coefficient formula
lemma mul_var_left {d : ℕ} {a : Fin d} (g : Grass d) (T : Finset (Fin d)) :
    grassMul (grassVar d a.val) g T =
      if a ∈ T then (-1 : ℂ) ^ (T.filter (fun x => x < a)).card * g (T.erase a) else 0 := by
  unfold grassMul
  rw [Finset.sum_eq_single {a}]
  · -- sum over B
    rw [Finset.sum_eq_single (T.erase a)]
    · simp only [grassVar_apply, if_true, mul_one]
      by_cases ha : a ∈ T
      · rw [if_pos ha]
        have hdisj : Disjoint ({a} : Finset (Fin d)) (T.erase a) := by
          rw [Finset.disjoint_singleton_left]; simp [ha]
        have hunion : ({a} : Finset (Fin d)) ∪ T.erase a = T := by
          rw [Finset.singleton_union, Finset.insert_erase ha]
        rw [if_pos ⟨hdisj, hunion⟩]
        -- sign: (({a}.product (T.erase a)).filter (fun p => p.2 < p.1)).card = (T.erase a).filter (· < a) card
        have hsign : (({a} : Finset (Fin d)).product (T.erase a)).filter (fun p : Fin d × Fin d => p.2 < p.1)
            = ((T.erase a).filter (fun x => x < a)).image (fun x => (a, x)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hp, h3⟩
            have hp' : p.1 ∈ ({a} : Finset (Fin d)) ∧ p.2 ∈ T.erase a := by
              exact Finset.mem_product.mp hp
            obtain ⟨h1, h2⟩ := hp'
            rw [Finset.mem_singleton] at h1
            subst h1
            exact ⟨p.2, ⟨h2, h3⟩, rfl⟩
          · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
            refine ⟨?_, h3⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self a, h2⟩
        rw [hsign]
        have hcard : ((T.erase a).filter (fun x => x < a)).card
            = (T.filter (fun x => x < a)).card := by
          have heq : (T.erase a).filter (fun x => x < a) = T.filter (fun x => x < a) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hxne, hxT⟩, hxlt⟩; exact ⟨hxT, hxlt⟩
            · rintro ⟨hxT, hxlt⟩
              refine ⟨⟨?_, hxT⟩, hxlt⟩
              intro hxa; subst hxa; exact lt_irrefl _ hxlt
          rw [heq]
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), hcard]
      · rw [if_neg ha]
        have : ¬ (Disjoint ({a} : Finset (Fin d)) (T.erase a) ∧ ({a} : Finset (Fin d)) ∪ T.erase a = T) := by
          rintro ⟨-, h⟩
          apply ha
          have : a ∈ ({a} : Finset (Fin d)) ∪ T.erase a := by simp
          rw [h] at this; exact this
        rw [if_neg this]
    · intro B hB hne
      by_cases hcond : Disjoint ({a} : Finset (Fin d)) B ∧ ({a} : Finset (Fin d)) ∪ B = T
      · exfalso; apply hne
        -- B must be T.erase a
        have haT : a ∈ T := by
          have : a ∈ ({a} : Finset (Fin d)) ∪ B := by simp
          rw [hcond.2] at this; exact this
        -- B = T.erase a : ext
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          have hxT : x ∈ T := by
            have : x ∈ ({a} : Finset (Fin d)) ∪ B := Finset.mem_union_right _ hx
            rw [hcond.2] at this; exact this
          refine ⟨fun hxa => ?_, hxT⟩
          subst hxa
          exact (Finset.disjoint_singleton_left.mp hcond.1) hx
        · rintro ⟨hxne, hxT⟩
          have : x ∈ ({a} : Finset (Fin d)) ∪ B := by rw [hcond.2]; exact hxT
          rcases Finset.mem_union.mp this with h | h
          · rw [Finset.mem_singleton] at h; exact absurd h hxne
          · exact h
      · rw [if_neg hcond]
    · intro hmem
      simp at hmem
  · intro A hA hne
    rw [grassVar_apply]
    by_cases hAeq : A = {a}
    · exact absurd hAeq hne
    · rw [if_neg hAeq]; simp
  · intro hmem
    simp at hmem


lemma mod2_add_of_not {a b p q : ℕ} (ha : ¬ a % 2 ≠ p) (hb : ¬ b % 2 ≠ q) :
    (a + b) % 2 = (p + q) % 2 := by
  push Not at ha hb
  have h1 : a % 2 = p % 2 := by omega
  have h2 : b % 2 = q % 2 := by omega
  have e : (a + b) % 2 = (p + q) % 2 := by
    rw [Nat.add_mod, h1, h2]
    have : (p % 2 + q % 2) % 2 = (p + q) % 2 := by rw [← Nat.add_mod]
    exact this
  exact e

lemma mul_parity {d : ℕ} {p q : ℕ} {f g : Grass d}
    (hf : ∀ T, T.card % 2 ≠ p → f T = 0) (hg : ∀ T, T.card % 2 ≠ q → g T = 0)
    (T : Finset (Fin d)) (hT : T.card % 2 ≠ (p + q) % 2) :
    grassMul f g T = 0 := by
  unfold grassMul
  apply Finset.sum_eq_zero; intro A _
  apply Finset.sum_eq_zero; intro B _
  by_cases hcond : Disjoint A B ∧ A ∪ B = T
  · rw [if_pos hcond]
    have hcard : A.card + B.card = T.card := by
      have h := Finset.card_union_of_disjoint hcond.1
      rw [hcond.2] at h; omega
    by_cases hpA : A.card % 2 ≠ p
    · rw [hf A hpA]; simp
    · by_cases hqB : B.card % 2 ≠ q
      · rw [hg B hqB]; simp
      · exfalso; apply hT
        have h := mod2_add_of_not hpA hqB
        rw [← hcard]; exact h
  · rw [if_neg hcond]

lemma smul_parity {d : ℕ} {p : ℕ} {f : Grass d} (c : ℂ)
    (hf : ∀ T, T.card % 2 ≠ p → f T = 0)
    (T : Finset (Fin d)) (hT : T.card % 2 ≠ p) :
    (c • f) T = 0 := by simp [hf T hT]

lemma sum_parity {d : ℕ} {ι : Type*} (s : Finset ι) {p : ℕ} {f : ι → Grass d}
    (hf : ∀ i ∈ s, ∀ T, T.card % 2 ≠ p → f i T = 0)
    (T : Finset (Fin d)) (hT : T.card % 2 ≠ p) :
    (∑ i ∈ s, f i) T = 0 := by
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => hf i hi T hT)

lemma add_parity {d : ℕ} {p : ℕ} {f g : Grass d}
    (hf : ∀ T, T.card % 2 ≠ p → f T = 0) (hg : ∀ T, T.card % 2 ≠ p → g T = 0)
    (T : Finset (Fin d)) (hT : T.card % 2 ≠ p) :
    (f + g) T = 0 := by simp [hf T hT, hg T hT]

lemma grassOne_parity {d : ℕ} (T : Finset (Fin d)) (hT : T.card % 2 ≠ 0) :
    grassOne d T = 0 := by
  unfold grassOne
  by_cases h : T = ∅
  · subst h
    simp only [Finset.card_empty, Nat.zero_mod] at hT
    exact absurd rfl hT
  · simp [h]

lemma pow_parity {d : ℕ} {f : Grass d} (hf : ∀ T, T.card % 2 ≠ 2 % 2 → f T = 0) :
    ∀ k, ∀ T, T.card % 2 ≠ (k * 2) % 2 → grassPow f k T = 0 := by
  intro k
  induction k with
  | zero =>
    intro T hT
    show grassOne d T = 0
    apply grassOne_parity T (by simpa using hT)
  | succ k ih =>
    intro T hT
    show grassMul f (grassPow f k) T = 0
    apply mul_parity hf ih T
    have e : (2 % 2 + (k * 2) % 2) % 2 = ((k + 1) * 2) % 2 := by
      have h1 : (2 % 2) = 0 := rfl
      rw [h1]
      have h2 : (k * 2) % 2 = 0 := by omega
      rw [h2]
      simp
    -- goal hT form: need T.card%2 ≠ (2%2 + (k*2)%2)%2 ; convert
    have := hT
    rw [← e] at this
    exact this

lemma exp_parity {d : ℕ} {f : Grass d} (hf : ∀ T, T.card % 2 ≠ 2 % 2 → f T = 0)
    (T : Finset (Fin d)) (hT : T.card % 2 ≠ 0) :
    grassExp f T = 0 := by
  unfold grassExp
  apply sum_parity (Finset.range (d + 1)) _ T hT
  intro k _
  apply smul_parity
  intro T' hT'
  apply pow_parity hf k T'
  have h2 : (k * 2) % 2 = 0 := by omega
  rw [h2]
  exact hT'

lemma var1_parity {d : ℕ} {a : Fin d} (T : Finset (Fin d)) (hT : T.card % 2 ≠ 1 % 2) :
    grassVar d a.val T = 0 := by
  rw [grassVar_apply]
  by_cases h : T = {a}
  · subst h; simp at hT
  · simp [h]

lemma var_smul_parity {d : ℕ} {a : Fin d} (c : ℂ) (T : Finset (Fin d)) (hT : T.card % 2 ≠ 1 % 2) :
    (c • grassVar d a.val) T = 0 :=
  smul_parity c (fun T' hT' => var1_parity T' hT') T hT

lemma mul_two_vars_parity {d : ℕ} {a b : Fin d} (c : ℂ) (T : Finset (Fin d)) (hT : T.card % 2 ≠ 2 % 2) :
    (c • grassMul (grassVar d a.val) (grassVar d b.val)) T = 0 := by
  refine smul_parity (p := 2 % 2) c ?_ T hT
  intro T' hT'
  have h12 : (1 % 2 + 1 % 2) % 2 = 2 % 2 := by norm_num
  refine mul_parity (p := 1 % 2) (q := 1 % 2) ?_ ?_ T' ?_
  · intro T'' hT''; exact var1_parity T'' hT''
  · intro T'' hT''; exact var1_parity T'' hT''
  · rw [h12]; exact hT'

lemma grassQuadratic_parity {d e : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Grass e)
    (hv : ∀ a, ∀ T, T.card % 2 ≠ 1 % 2 → v a T = 0)
    (T : Finset (Fin e)) (hT : T.card % 2 ≠ 2 % 2) :
    grassQuadratic M v T = 0 := by
  unfold grassQuadratic
  refine sum_parity _ ?_ T hT
  intro a _ T' hT'
  refine sum_parity _ ?_ T' hT'
  intro b _ T2 hT2
  refine smul_parity (p := 2 % 2) _ ?_ T2 hT2
  intro T' hT'
  have h12 : (1 % 2 + 1 % 2) % 2 = 2 % 2 := by norm_num
  refine mul_parity (p := 1 % 2) (q := 1 % 2) ?_ ?_ T' ?_
  · exact hv a
  · exact hv b
  · rw [h12]; exact hT'

lemma blockVar_parity {m : ℕ} (b : ℕ) (a : Fin m) (hb : b * m + a.val < 3 * m)
    (T : Finset (Fin (3 * m))) (hT : T.card % 2 ≠ 1 % 2) :
    blockVars m 3 b a T = 0 := by
  have h := var1_parity (a := ⟨b * m + a.val, hb⟩) T hT
  exact h

lemma kernelAction_parity {n e : ℕ} (K : GrassmannKernel n) (θ η : Major n → Grass e)
    (hθ : ∀ a, ∀ T, T.card % 2 ≠ 1 % 2 → θ a T = 0)
    (hη : ∀ a, ∀ T, T.card % 2 ≠ 1 % 2 → η a T = 0)
    (T : Finset (Fin e)) (hT : T.card % 2 ≠ 2 % 2) :
    kernelAction K θ η T = 0 := by
  unfold kernelAction
  have h1 : ∀ T, T.card % 2 ≠ 2 % 2 → ((Complex.I / 2) • grassQuadratic K.A θ) T = 0 := by
    intro T' hT'
    exact smul_parity _ (fun T'' hT'' => grassQuadratic_parity K.A θ hθ T'' hT'') T' hT'
  have h2 : ∀ T, T.card % 2 ≠ 2 % 2 → (Complex.I • (∑ a, ∑ b, K.B a b • grassMul (θ a) (η b))) T = 0 := by
    intro T' hT'
    refine smul_parity _ ?_ T' hT'
    intro T'' hT''
    refine sum_parity _ ?_ T'' hT''
    intro a _ T hT
    refine sum_parity _ ?_ T hT
    intro b _ T2 hT2
    refine smul_parity (p := 2 % 2) _ ?_ T2 hT2
    intro T''' hT'''
    have h12 : (1 % 2 + 1 % 2) % 2 = 2 % 2 := by norm_num
    refine mul_parity (p := 1 % 2) (q := 1 % 2) ?_ ?_ T''' ?_
    · exact hθ a
    · exact hη b
    · rw [h12]; exact hT'''
  have h3 : ∀ T, T.card % 2 ≠ 2 % 2 → ((Complex.I / 2) • grassQuadratic K.D η) T = 0 := by
    intro T' hT'
    exact smul_parity _ (fun T'' hT'' => grassQuadratic_parity K.D η hη T'' hT'') T' hT'
  simp only [Pi.add_apply]
  rw [h1 T hT, h2 T hT, h3 T hT]
  simp


lemma grassProd_parity {e : ℕ} (l : List (Grass e))
    (hl : ∀ g ∈ l, ∀ T, T.card % 2 ≠ 1 % 2 → g T = 0)
    (T : Finset (Fin e)) (hT : T.card % 2 ≠ l.length % 2) :
    grassProd l T = 0 := by
  induction l generalizing T with
  | nil =>
    simp only [grassProd]
    apply grassOne_parity
    simpa using hT
  | cons g rest ih =>
    have hrest : ∀ g' ∈ rest, ∀ T, T.card % 2 ≠ 1 % 2 → g' T = 0 := by
      intro g' hg' T' hT'; exact hl g' (List.mem_cons_of_mem g hg') T' hT'
    have hih := ih hrest
    show grassMul g (grassProd rest) T = 0
    have hg1 := hl g (List.mem_cons_self)
    have hlen : (g :: rest).length % 2 = (rest.length + 1) % 2 := by simp
    -- (g * prod) has parity (1 + length rest) % 2 = length cons %2
    have hpar : (1 % 2 + rest.length % 2) % 2 = (g :: rest).length % 2 := by
      rw [← Nat.add_mod]
      have : 1 + rest.length = (g :: rest).length := by simp [Nat.add_comm]
      rw [this]
    have hT' : T.card % 2 ≠ (1 % 2 + rest.length % 2) % 2 := by rw [hpar]; exact hT
    exact mul_parity hg1 hih T hT'

lemma grassSubst_parity {d e : ℕ} {f : Grass d} {p : ℕ}
    (hf : ∀ T, T.card % 2 ≠ p → f T = 0)
    (v : Fin d → Grass e)
    (hv : ∀ a, ∀ T, T.card % 2 ≠ 1 % 2 → v a T = 0)
    (T : Finset (Fin e)) (hT : T.card % 2 ≠ p) :
    grassSubst f v T = 0 := by
  unfold grassSubst
  refine sum_parity _ ?_ T hT
  intro U _ T' hT'
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hU : U.card % 2 ≠ p
  · rw [hf U hU]; simp
  · -- prod over sorted U mapped v: length = U.card, each factor odd-parity
    have hlen : ((U.sort (fun a b => a ≤ b)).map v).length = U.card := by
      rw [List.length_map]
      simp [Finset.length_sort]
    have hprod := grassProd_parity ((U.sort (fun a b => a ≤ b)).map v) ?_ T' ?_
    · rw [hprod]; simp
    · intro g hg
      simp only [List.mem_map] at hg
      obtain ⟨a, -, rfl⟩ := hg
      exact hv a
    · rw [hlen]
      have hpeq : U.card % 2 = p := by omega
      intro hcon
      apply hT'
      rw [hcon, hpeq]


lemma integrate_parity {d keep : ℕ} {f : Grass d} {p : ℕ}
    (hf : ∀ T, T.card % 2 ≠ p → f T = 0)
    (hkeep : (d - keep) % 2 = 0)
    (T : Finset (Fin keep)) (hT : T.card % 2 ≠ p) :
    grassIntegrate keep f T = 0 := by
  unfold grassIntegrate
  by_cases hkd : keep ≤ d
  · rw [if_pos hkd]
    apply mul_eq_zero_of_right
    apply hf
    -- big set card: |univ.filter (fun a => keep ≤ a.val ∨ ∃ b ∈ T, b.val = a.val)|
    -- = (d - keep) + T.card since embedded T disjoint from {a ≥ keep} and map b↦⟨b.val, _⟩ injective with b.val < keep
    have hbig : (Finset.univ.filter (fun a : Fin d => keep ≤ a.val ∨ ∃ b ∈ T, b.val = a.val)).card
        = (d - keep) + T.card := by
      have hembed : (Finset.univ.filter (fun a : Fin d => keep ≤ a.val ∨ ∃ b ∈ T, b.val = a.val))
          = (Finset.univ.filter (fun a : Fin d => keep ≤ a.val)) ∪ (T.image (fun b => ⟨b.val, lt_of_lt_of_le b.isLt hkd⟩)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨b, hbT, hb⟩)
          · exact Or.inl h
          · refine Or.inr ⟨b, hbT, ?_⟩
            apply Fin.ext
            show (⟨b.val, lt_of_lt_of_le b.isLt hkd⟩ : Fin d).val = a.val
            exact hb
        · rintro (h | ⟨b, hbT, hb⟩)
          · exact Or.inl h
          · refine Or.inr ⟨b, hbT, ?_⟩
            have : (⟨b.val, lt_of_lt_of_le b.isLt hkd⟩ : Fin d).val = a.val := by
              have h2 := congrArg Fin.val hb
              simpa using h2
            exact this
      rw [hembed]
      have hdisj : Disjoint (Finset.univ.filter (fun a : Fin d => keep ≤ a.val))
          (T.image (fun b => ⟨b.val, lt_of_lt_of_le b.isLt hkd⟩)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_image] at hb
        obtain ⟨b, -, hb_eq⟩ := hb
        have hval : (⟨b.val, lt_of_lt_of_le b.isLt hkd⟩ : Fin d).val = a.val := by
          rw [← hb_eq]
        simp only at hval
        have hb_lt : b.val < keep := b.isLt
        omega
      rw [Finset.card_union_of_disjoint hdisj]
      have hcard1 : (Finset.univ.filter (fun a : Fin d => keep ≤ a.val)).card = d - keep := by
        rcases eq_or_lt_of_le hkd with rfl | hkd'
        · simp
        · have e : (Finset.univ.filter (fun a : Fin d => keep ≤ a.val)) = Finset.Ici (⟨keep, hkd'⟩ : Fin d) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
            exact Iff.rfl
          rw [e, Fin.card_Ici]
      have hcard2 : (T.image (fun b => (⟨b.val, lt_of_lt_of_le b.isLt hkd⟩ : Fin d))).card = T.card := by
        apply Finset.card_image_of_injective
        intro x y hxy
        apply Fin.ext
        have h2 : x.val = y.val := by
          have := congrArg Fin.val hxy
          simpa using this
        exact h2
      rw [hcard1, hcard2]
    intro hcon
    apply hT
    have e : (d - keep + T.card) % 2 = T.card % 2 := by
      rw [Nat.add_mod, hkeep]
      simp
    rw [hbig, e] at hcon
    exact hcon
  · rw [if_neg hkd]

lemma kernelEval_parity {n : ℕ} (K : GrassmannKernel n) {f : Grass (2 * n)} {p : ℕ}
    (hp : p % 2 = p)
    (hf : ∀ T, T.card % 2 ≠ p → f T = 0)
    (T : Finset (Fin (2 * n))) (hT : T.card % 2 ≠ p) :
    kernelEval K f T = 0 := by
  unfold kernelEval
  refine smul_parity _ ?_ T hT
  intro T' hT'
  refine integrate_parity (p := p) ?_ ?_ T' hT'
  · -- mul of exp(even) and subst(parity p)
    intro W hW
    have hexp_even : ∀ W, W.card % 2 ≠ 2 % 2 → grassExp (kernelAction K (blockVars (2 * n) 3 0) (blockVars (2 * n) 3 1) +
        Complex.I • (∑ a : Major n, grassMul (blockVars (2 * n) 3 1 a) (blockVars (2 * n) 3 2 a))) W = 0 := by
      intro W' hW'
      apply exp_parity _ W' hW'
      intro W'' hW''
      -- sum of two even terms: kernelAction even + coupling even
      simp only [Pi.add_apply]
      have hk := kernelAction_parity K (blockVars (2 * n) 3 0) (blockVars (2 * n) 3 1)
        (fun a T'' hT'' => blockVar_parity 0 a (by
          have ha := a.isLt
          simp only [zero_mul, zero_add]
          omega) T'' hT'')
        (fun a T'' hT'' => blockVar_parity 1 a (by
          have ha := a.isLt
          simp only [one_mul]
          omega) T'' hT'') W'' hW''
      have hc : (Complex.I • (∑ a : Major n, grassMul (blockVars (2 * n) 3 1 a) (blockVars (2 * n) 3 2 a))) W'' = 0 := by
        refine smul_parity _ ?_ W'' hW''
        intro T'' hT''
        refine sum_parity _ ?_ T'' hT''
        intro a _ T''' hT'''
        have h12 : (1 % 2 + 1 % 2) % 2 = 2 % 2 := by norm_num
        refine mul_parity (p := 1 % 2) (q := 1 % 2) ?_ ?_ T''' ?_
        · intro T4 hT4; exact blockVar_parity 1 a (by have ha := a.isLt; simp only [one_mul]; omega) T4 hT4
        · intro T4 hT4; exact blockVar_parity 2 a (by have ha := a.isLt; omega) T4 hT4
        · rw [h12]; exact hT'''
      rw [hk, hc]; simp
    have hsubst : ∀ W, W.card % 2 ≠ p → grassSubst f (blockVars (2 * n) 3 2) W = 0 := by
      intro W' hW'
      exact grassSubst_parity hf (blockVars (2 * n) 3 2)
        (fun a T'' hT'' => blockVar_parity 2 a (by have ha := a.isLt; omega) T'' hT'') W' hW'
    have h02 : ((0 : ℕ) % 2 + p % 2) % 2 = p % 2 := by simp
    have h2p : (2 % 2 + p) % 2 = p % 2 := by
      have : (2 % 2) = 0 := rfl
      rw [this]; simp
    refine mul_parity (p := 2 % 2) (q := p) ?_ ?_ W ?_
    · exact hexp_even
    · exact hsubst
    · intro hcon
      apply hW
      rw [h2p] at hcon
      rw [hp] at hcon
      exact hcon
  · -- (3*(2n) - 2n) %2 =0
    have : (3 * (2 * n) - 2 * n) % 2 = 0 := by omega
    exact this


theorem gaussian_map_parity {n : ℕ} (s : CARSystem n)
    (E : Superop (Qubits n) (Qubits n)) (hE : GaussianMap s E) :
    ParityPreserving s E := by
  obtain ⟨K, hKlin, hKeq⟩ := hE
  intro p hp X hX
  intro S hS
  rw [hKeq X]
  have hp01 : p % 2 = p := by
    fin_cases hp <;> simp_all
  have hf : ∀ T, T.card % 2 ≠ p → majoranaSymbol s X T = 0 := hX
  exact kernelEval_parity K hp01 hf S hS




end QAlgorithms.Papers.Independent.Intake100.P22

end

theorem solution {n : ℕ} (s : QAlgorithms.Papers.Independent.Advance50.P19.CARSystem n)
    (E : QAlgorithms.Superop (QAlgorithms.Qubits n) (QAlgorithms.Qubits n))
    (hE : QAlgorithms.Papers.Independent.Intake100.P22.GaussianMap s E) :
    QAlgorithms.Papers.Independent.Intake100.P22.ParityPreserving s E :=
  QAlgorithms.Papers.Independent.Intake100.P22.gaussian_map_parity s E hE
