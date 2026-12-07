-- Prove2me | solution 1 for CityHBS2.hors
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:04:56.243327+00:00
-- url     : https://prove2.me/submissions/fc3f1138-99f6-41fe-961e-415601f02df4

import Definitions.hex_58.hex_65.Def_CityHBS2

namespace CityHBS2
open CityHBS Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 2; congr 1; ext; simp

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (E : α → Prop)
    (F : β → Prop) (h : ∀ a, E a ↔ F (e a)) : prob E = prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact (h a).1 ha
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb; refine ⟨e.symm b, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; rw [h]; simpa using hb

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F G : Ω → Prop) (h : ∀ w, E w → F w ∨ G w) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : univ.filter E ⊆ univ.filter F ∪ univ.filter G := by
    intro w hw; simp at hw ⊢; exact h w hw
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical rw [prob_eq_card]; positivity

end CityHBS2


namespace CityHBS2
open CityHBS Finset

/-- indicator -/
noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind
  by_cases h1 : p
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]; split_ifs <;> norm_num

lemma prob_eq_ind {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, ind (E w)) / (Fintype.card Ω : ℝ) := by
  classical
  rw [prob_eq_card]
  congr 1
  rw [Finset.card_filter]
  push_cast
  apply sum_congr rfl
  intro w _; unfold ind; split_ifs <;> simp

/-- The guessing lemma: if every winning run has a good guess `g`, and for every guess a
re-randomization `e g` of (key, challenge preimage) turns good runs into successful
inversions, then `prob W ≤ |G| · prob Succ`. -/
lemma guess {Ωa K X G : Type} [Fintype Ωa] [Fintype K] [Fintype X] [Fintype G]
    [Nonempty Ωa] [Nonempty K] [Nonempty X] [Nonempty G]
    (W : Ωa × K → Prop) (Good : Ωa → K → G → Prop) (Succ : Ωa × G × K → X → Prop)
    (e : G → (K × X ≃ K × X))
    (hwin : ∀ ω k, W (ω, k) → ∃ g, Good ω k g)
    (hsucc : ∀ ω g k x, Good ω (e g (k, x)).1 g → Succ (ω, g, k) x) :
    prob W ≤ (Fintype.card G : ℝ) * prob (fun p : (Ωa × G × K) × X => Succ p.1 p.2) := by
  classical
  have step : ∀ (ω : Ωa) (g : G),
      (Fintype.card X : ℝ) * ∑ k : K, ind (Good ω k g) ≤
      ∑ p : K × X, ind (Succ (ω, g, p.1) p.2) := by
    intro ω g
    calc (Fintype.card X : ℝ) * ∑ k : K, ind (Good ω k g)
        = ∑ p : K × X, ind (Good ω p.1 g) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp [Finset.mul_sum]
      _ = ∑ p : K × X, ind (Good ω (e g p).1 g) :=
          (Equiv.sum_comp (e g) (fun q => ind (Good ω q.1 g))).symm
      _ ≤ _ := by
          apply sum_le_sum; intro p _
          exact ind_mono (hsucc ω g p.1 p.2)
  have step2 : ∀ (ω : Ωa) (k : K), ind (W (ω, k)) ≤ ∑ g : G, ind (Good ω k g) := by
    intro ω k
    by_cases hw : W (ω, k)
    · obtain ⟨g, hg⟩ := hwin ω k hw
      calc ind (W (ω, k)) ≤ ind (Good ω k g) := ind_mono (fun _ => hg)
        _ ≤ _ := single_le_sum (f := fun g => ind (Good ω k g)) (fun g _ => ind_nonneg _)
              (mem_univ g)
    · rw [show ind (W (ω, k)) = 0 by unfold ind; rw [if_neg hw]]
      exact sum_nonneg (fun g _ => ind_nonneg _)
  have total : (Fintype.card X : ℝ) * ∑ w : Ωa × K, ind (W w) ≤
      ∑ p : (Ωa × G × K) × X, ind (Succ p.1 p.2) := by
    calc (Fintype.card X : ℝ) * ∑ w : Ωa × K, ind (W w)
        ≤ (Fintype.card X : ℝ) * ∑ w : Ωa × K, ∑ g : G, ind (Good w.1 w.2 g) := by
          gcongr with w; exact step2 w.1 w.2
      _ = ∑ ω : Ωa, ∑ g : G, (Fintype.card X : ℝ) * ∑ k : K, ind (Good ω k g) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          apply sum_congr rfl; intro ω _
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ ω : Ωa, ∑ g : G, ∑ p : K × X, ind (Succ (ω, g, p.1) p.2) := by
          gcongr with ω _ g _; exact step ω g
      _ = _ := by
          symm
          simp only [Fintype.sum_prod_type]
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hΩ : (0:ℝ) < Fintype.card Ωa := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [prob_eq_ind, prob_eq_ind]
  simp only [Fintype.card_prod]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have e : (Fintype.card G : ℝ) * ((∑ p : (Ωa × G × K) × X, ind (Succ p.1 p.2)) /
      ((Fintype.card Ωa : ℝ) * ((Fintype.card G : ℝ) * (Fintype.card K : ℝ)) *
        (Fintype.card X : ℝ))) * ((Fintype.card Ωa : ℝ) * (Fintype.card K : ℝ)) =
      (∑ p : (Ωa × G × K) × X, ind (Succ p.1 p.2)) / Fintype.card X := by
    field_simp
  rw [e, le_div_iff₀ hX]
  linarith

end CityHBS2


namespace CityHBS2
open CityHBS Finset

lemma digits_sum (w : ℕ) [NeZero w] (n : ℕ) : ∀ ℓ : ℕ,
    ∑ j : Fin ℓ, ((digits w ℓ n j : ℕ) * w ^ (j : ℕ)) = n % w ^ ℓ
  | 0 => by simp [Nat.mod_one]
  | ℓ + 1 => by
    rw [Fin.sum_univ_castSucc]
    have ih := digits_sum w n ℓ
    simp only [digits, Fin.coe_castSucc, Fin.val_last] at ih ⊢
    rw [ih, Nat.mod_pow_succ]
    ring

lemma checksum_le {w ℓ₁ : ℕ} (m : Fin ℓ₁ → Fin w) : checksum m ≤ ℓ₁ * (w - 1) := by
  unfold checksum
  calc ∑ i, (w - 1 - (m i : ℕ)) ≤ ∑ _i : Fin ℓ₁, (w - 1) := sum_le_sum (fun i _ => Nat.sub_le _ _)
    _ = ℓ₁ * (w - 1) := by simp

lemma digits_mono (w ℓ : ℕ) [NeZero w] (n n' : ℕ) (hn : n < w ^ ℓ) (hn' : n' < w ^ ℓ)
    (h : ∀ j, digits w ℓ n j ≤ digits w ℓ n' j) : n ≤ n' := by
  have e1 := digits_sum w n ℓ
  have e2 := digits_sum w n' ℓ
  rw [Nat.mod_eq_of_lt hn] at e1
  rw [Nat.mod_eq_of_lt hn'] at e2
  rw [← e1, ← e2]
  apply sum_le_sum
  intro j _
  exact Nat.mul_le_mul_right _ (h j)

theorem wots_checksum' (w ℓ₁ ℓ₂ : ℕ) [NeZero w] (hw : 2 ≤ w) (hℓ₂ : 1 ≤ ℓ₂)
    (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂) :
    (∀ m : Fin ℓ₁ → Fin w, ∃ i, (wenc w ℓ₁ ℓ₂ m i : ℕ) < w - 1) ∧
    (∀ m m' : Fin ℓ₁ → Fin w, m ≠ m' → ∃ i, wenc w ℓ₁ ℓ₂ m' i < wenc w ℓ₁ ℓ₂ m i) := by
  constructor
  · intro m
    by_cases hall : ∀ i, (m i : ℕ) = w - 1
    · refine ⟨Fin.natAdd ℓ₁ ⟨0, hℓ₂⟩, ?_⟩
      have hc : checksum m = 0 := by
        unfold checksum; apply sum_eq_zero; intro i _; rw [hall i]; simp
      simp only [wenc, Fin.append_right, digits, hc, Nat.zero_div, Nat.zero_mod]
      omega
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨Fin.castAdd ℓ₂ i, ?_⟩
      simp only [wenc, Fin.append_left]
      have := (m i).isLt
      omega
  · intro m m' hne
    by_contra hcon
    push_neg at hcon
    have hmsg : ∀ i, m i ≤ m' i := by
      intro i; have := hcon (Fin.castAdd ℓ₂ i); simpa [wenc, Fin.append_left] using this
    have hdig : ∀ j, digits w ℓ₂ (checksum m) j ≤ digits w ℓ₂ (checksum m') j := by
      intro j; have := hcon (Fin.natAdd ℓ₁ j); simpa [wenc, Fin.append_right] using this
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hlt : m i < m' i := lt_of_le_of_ne (hmsg i) hi
    have hsum : checksum m' < checksum m := by
      unfold checksum
      apply sum_lt_sum
      · intro k _
        have := hmsg k
        have : (m k : ℕ) ≤ m' k := this
        omega
      · refine ⟨i, mem_univ _, ?_⟩
        have : (m i : ℕ) < m' i := hlt
        have := (m' i).isLt
        omega
    have := digits_mono w ℓ₂ _ _ (lt_of_le_of_lt (checksum_le m) hcs)
      (lt_of_le_of_lt (checksum_le m') hcs) hdig
    omega

end CityHBS2


namespace CityHBS2
open CityHBS Finset

lemma chain_inv {X : Type} {f : X → X} (hinj : Function.Injective f) {w b c : ℕ}
    (hbc : b < c) (hcw : c < w) {σ x : X} (hv : f^[w - 1 - b] σ = f^[w - 1] x) :
    f (f^[c - 1 - b] σ) = f^[c] x := by
  have h1 : f (f^[c - 1 - b] σ) = f^[c - b] σ := by
    rw [← Function.iterate_succ_apply' f]; congr 1; omega
  rw [h1]
  apply (hinj.iterate (w - 1 - c))
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  rw [show w - 1 - c + (c - b) = w - 1 - b by omega, show w - 1 - c + c = w - 1 by omega]
  exact hv

section
variable {X : Type} [Fintype X] [Nonempty X] (f : X → X) (w ℓ₁ ℓ₂ : ℕ) [NeZero w] [NeZero ℓ₂]
  (A : OTForger (wots f w ℓ₁ ℓ₂))

/-- virtual query digit -/
def qdig (q : Option (Fin ℓ₁ → Fin w)) (i : Fin (ℓ₁ + ℓ₂)) : ℕ :=
  match q with
  | some m => (wenc w ℓ₁ ℓ₂ m i : ℕ)
  | none => w - 1

/-- good guess -/
def WGood (ω : A.Ω) (sk : Fin (ℓ₁ + ℓ₂) → X) (g : Fin (ℓ₁ + ℓ₂) × Fin w) : Prop :=
  otsWins (wots f w ℓ₁ ℓ₂) A (ω, sk) ∧
    (wenc w ℓ₁ ℓ₂ (A.forge ω ((wots f w ℓ₁ ℓ₂).pk sk)
      ((A.query ω ((wots f w ℓ₁ ℓ₂).pk sk)).map ((wots f w ℓ₁ ℓ₂).sign sk))).1 g.1 : ℕ) < g.2 ∧
    (g.2 : ℕ) ≤ qdig w ℓ₁ ℓ₂ (A.query ω ((wots f w ℓ₁ ℓ₂).pk sk)) g.1

lemma wgood_inv (hf : Function.Bijective f) (ω : A.Ω) (i : Fin (ℓ₁ + ℓ₂)) (c : Fin w)
    (sk : Fin (ℓ₁ + ℓ₂) → X) (x' y : X) (hy : f^[c] x' = y)
    (hg : WGood f w ℓ₁ ℓ₂ A ω (Function.update sk i x') (i, c)) :
    f ((wotsRed f w ℓ₁ ℓ₂ A).inv (ω, i, c, sk) y) = y := by
  set sk' := Function.update sk i x' with hsk'
  have hcw : (c : ℕ) < w := c.isLt
  have hpk : (fun j => if j = i then f^[w - 1 - c] y else f^[w - 1] (sk j)) =
      (wots f w ℓ₁ ℓ₂).pk sk' := by
    funext j
    show _ = f^[w - 1] (sk' j)
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, hsk', Function.update_self, ← hy, ← Function.iterate_add_apply]
      congr 1; omega
    · rw [if_neg hj, hsk', Function.update_of_ne hj]
  obtain ⟨⟨hne, hv⟩, hlt, hle⟩ := hg
  simp only [wotsRed]
  rw [hpk]
  revert hne hv hlt hle
  generalize hq : A.query ω ((wots f w ℓ₁ ℓ₂).pk sk') = q
  intro hne hv hlt hle
  cases q with
  | none =>
    simp only [Option.map_none] at hv hlt
    simp only
    split_ifs with hh
    swap; · exact absurd hlt hh
    have := hv i
    rw [← hy]
    exact chain_inv hf.1 hlt hcw (by simpa [wots, hsk'] using this)
  | some m =>
    simp only [qdig] at hle
    simp only [Option.map_some] at hv hlt
    have hsim : (fun j => if j = i then f^[(wenc w ℓ₁ ℓ₂ m i : ℕ) - c] y
        else f^[(wenc w ℓ₁ ℓ₂ m j : ℕ)] (sk j)) = (wots f w ℓ₁ ℓ₂).sign sk' m := by
      funext j
      show _ = f^[(wenc w ℓ₁ ℓ₂ m j : ℕ)] (sk' j)
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, hsk', Function.update_self, ← hy, ← Function.iterate_add_apply]
        congr 1; omega
      · rw [if_neg hj, hsk', Function.update_of_ne hj]
    simp only
    rw [hsim]
    split_ifs with hh1
    · have := hv i
      rw [← hy]
      exact chain_inv hf.1 hlt hcw (by simpa [wots, hsk'] using this)
    · exact absurd hlt hh1

end

/-- re-randomization: plant `φ x` at `i`, move the old entry (pulled back) to the challenge -/
def plantE {X I : Type} [DecidableEq I] (φ : X ≃ X) (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun p := (Function.update p.1 i (φ p.2), φ.symm (p.1 i))
  invFun p := (Function.update p.1 i (φ p.2), φ.symm (p.1 i))
  left_inv p := by
    ext j
    · simp only [Equiv.apply_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp
  right_inv p := by
    ext j
    · simp only [Equiv.apply_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp

theorem wots_secure' {X : Type} [Fintype X] [Nonempty X] (f : X → X) (hf : Function.Bijective f)
    (w ℓ₁ ℓ₂ : ℕ) [NeZero w] [NeZero ℓ₂] (hw : 2 ≤ w) (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂)
    (A : OTForger (wots f w ℓ₁ ℓ₂)) :
    advOTS (wots f w ℓ₁ ℓ₂) A ≤ (ℓ₁ + ℓ₂) * w * advInv f (wotsRed f w ℓ₁ ℓ₂ A) := by
  classical
  have hℓ₂ : 1 ≤ ℓ₂ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ₂)
  obtain ⟨cs1, cs2⟩ := wots_checksum' w ℓ₁ ℓ₂ hw hℓ₂ hcs
  let F : X ≃ X := Equiv.ofBijective f hf
  let φ : Fin w → X ≃ X := fun c => F.trans (F ^ (c : ℕ)).symm
  have hφ : ∀ (c : Fin w) (x : X), f^[(c : ℕ)] (φ c x) = f x := by
    intro c x
    have : (⇑(F ^ (c : ℕ))) = f^[(c : ℕ)] := by
      rw [Equiv.Perm.coe_pow]; rfl
    rw [← this]
    simp [φ, F]
  have key := guess (Ωa := A.Ω) (K := Fin (ℓ₁ + ℓ₂) → X) (X := X)
    (G := Fin (ℓ₁ + ℓ₂) × Fin w)
    (otsWins (wots f w ℓ₁ ℓ₂) A) (WGood f w ℓ₁ ℓ₂ A)
    (fun p x => f ((wotsRed f w ℓ₁ ℓ₂ A).inv (p.1, p.2.1.1, p.2.1.2, p.2.2) (f x)) = f x)
    (fun g => plantE (φ g.2) g.1)
    (by
      intro ω sk hw'
      have hw0 := hw'
      obtain ⟨hne, hv⟩ := hw'
      revert hne hv
      unfold WGood qdig
      generalize A.query ω ((wots f w ℓ₁ ℓ₂).pk sk) = q
      intro hne hv
      cases q with
      | none =>
        obtain ⟨i, hi⟩ := cs1 (A.forge ω ((wots f w ℓ₁ ℓ₂).pk sk) none).1
        refine ⟨(i, ⟨w - 1, by omega⟩), hw0, ?_, ?_⟩
        · simpa using hi
        · simp
      | some m =>
        have hmne : m ≠ (A.forge ω ((wots f w ℓ₁ ℓ₂).pk sk)
            (some ((wots f w ℓ₁ ℓ₂).sign sk m))).1 := fun h => hne m rfl h.symm
        obtain ⟨i, hi⟩ := cs2 _ _ hmne
        refine ⟨(i, ⟨(wenc w ℓ₁ ℓ₂ (A.forge ω ((wots f w ℓ₁ ℓ₂).pk sk)
            (some ((wots f w ℓ₁ ℓ₂).sign sk m))).1 i : ℕ) + 1, ?_⟩), hw0, ?_, ?_⟩
        · have := (wenc w ℓ₁ ℓ₂ m i).isLt
          have : (wenc w ℓ₁ ℓ₂ (A.forge ω ((wots f w ℓ₁ ℓ₂).pk sk)
            (some ((wots f w ℓ₁ ℓ₂).sign sk m))).1 i : ℕ) < wenc w ℓ₁ ℓ₂ m i := hi
          omega
        · simp
        · exact hi)
    (by
      rintro ω ⟨i, c⟩ sk x hg
      exact wgood_inv f w ℓ₁ ℓ₂ A hf ω i c sk (φ c x) (f x) (hφ c x) hg)
  unfold advOTS advInv
  have e2 : prob (fun p : ((A.Ω × (Fin (ℓ₁ + ℓ₂) × Fin w) × (Fin (ℓ₁ + ℓ₂) → X)) × X) =>
        f ((wotsRed f w ℓ₁ ℓ₂ A).inv (p.1.1, p.1.2.1.1, p.1.2.1.2, p.1.2.2) (f p.2)) = f p.2) =
      prob (fun w' : (wotsRed f w ℓ₁ ℓ₂ A).Ω × X =>
        f ((wotsRed f w ℓ₁ ℓ₂ A).inv w'.1 (f w'.2)) = f w'.2) :=
    prob_equiv (Equiv.mk (fun p : ((A.Ω × (Fin (ℓ₁ + ℓ₂) × Fin w) × (Fin (ℓ₁ + ℓ₂) → X)) × X) =>
        (((p.1.1, p.1.2.1.1, p.1.2.1.2, p.1.2.2) : (wotsRed f w ℓ₁ ℓ₂ A).Ω), p.2))
      (fun w' => ((w'.1.1, (w'.1.2.1, w'.1.2.2.1), w'.1.2.2.2), w'.2))
      (fun _ => rfl) (fun _ => rfl)) _ _ (fun _ => Iff.rfl)
  have hc : (Fintype.card (Fin (ℓ₁ + ℓ₂) × Fin w) : ℝ) = (ℓ₁ + ℓ₂) * w := by
    simp
  rw [← e2, ← hc]
  exact key

end CityHBS2


namespace CityHBS2
open CityHBS Finset

section
variable {X Y M : Type} {t k : ℕ}

lemma hhist_prefix (A : HORSForger X Y M t k) (ω : A.Ω) (pk : Fin t → Y) (s : M → Fin k → X)
    (n : ℕ) : ∀ e ∈ hhist A ω pk s n, e ∈ hhist A ω pk s (n + 1) := by
  intro e he; simp [hhist, he]

lemma hhist_eq (A : HORSForger X Y M t k) (ω : A.Ω) (pk : Fin t → Y) (H : M → Fin k → Fin t)
    (i₀ : Fin t) (s s' : M → Fin k → X) (hs : ∀ m, (∀ j, H m j ≠ i₀) → s m = s' m) :
    ∀ n, (∀ e ∈ hhist A ω pk s' n, ∀ j, H e.1 j ≠ i₀) → hhist A ω pk s n = hhist A ω pk s' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := hhist_eq A ω pk H i₀ s s' hs n
      (fun e he => h e (hhist_prefix A ω pk s' n e he))
    simp only [hhist]
    rw [ih]
    have hlast : ∀ j, H (A.query ω pk (hhist A ω pk s' n)) j ≠ i₀ := by
      apply h (A.query ω pk (hhist A ω pk s' n), s' (A.query ω pk (hhist A ω pk s' n)))
      simp [hhist]
    rw [hs _ hlast]

/-- good guess for HORS -/
def HGood (f : X → Y) (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) (ω : A.Ω)
    (sk : Fin t → X) (i₀ : Fin t) : Prop :=
  hwins f H A (ω, sk) ∧
    (∃ j, H (A.forge ω (fun i => f (sk i)) (hhist A ω (fun i => f (sk i)) (hsign H sk) A.r)).1 j
      = i₀) ∧
    (∀ e ∈ hhist A ω (fun i => f (sk i)) (hsign H sk) A.r, ∀ j, H e.1 j ≠ i₀)

lemma hgood_inv [Fintype X] [Nonempty X] [NeZero t] (f : X → Y) (H : M → Fin k → Fin t)
    (A : HORSForger X Y M t k) (ω : A.Ω) (i₀ : Fin t) (sk : Fin t → X) (x : X)
    (hg : HGood f H A ω (Function.update sk i₀ x) i₀) :
    f ((horsRed f H A).inv (ω, i₀, sk) (f x)) = f x := by
  set sk' := Function.update sk i₀ x with hsk'
  have hpk : (fun i => if i = i₀ then f x else f (sk i)) = fun i => f (sk' i) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [hsk']
    · simp [hi, hsk']
  obtain ⟨⟨_, hv⟩, ⟨j₀, hj₀⟩, hrev⟩ := hg
  have hh : hhist A ω (fun i => f (sk' i)) (hsign H sk) A.r =
      hhist A ω (fun i => f (sk' i)) (hsign H sk') A.r := by
    apply hhist_eq A ω _ H i₀ _ _ _ A.r hrev
    intro m hm
    funext j
    simp only [hsign, hsk']
    rw [Function.update_of_ne (hm j)]
  simp only [horsRed]
  rw [hpk, hh]
  set o := A.forge ω (fun i => f (sk' i)) (hhist A ω (fun i => f (sk' i)) (hsign H sk') A.r)
    with ho
  have hv' : ∀ j, f (o.2 j) = f (sk' (H o.1 j)) := hv
  cases hfind : (List.finRange k).find? (fun j => decide (H o.1 j = i₀)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hfind j₀ (List.mem_finRange j₀)
    simp [hj₀] at this
  | some j =>
    have hj := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj
    simp only
    rw [hv' j, hj, hsk', Function.update_self]

theorem hors' [Fintype X] [Nonempty X] [NeZero t] (f : X → Y)
    (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) :
    advHORS f H A ≤ t * advInv f (horsRed f H A) + advSR f H A := by
  classical
  unfold advHORS advSR
  have split := prob_or_le (hwins f H A)
    (fun w => hwins f H A w ∧ ¬ Covers H (srRed f H A w).1 (srRed f H A w).2)
    (fun w => Covers H (srRed f H A w).1 (srRed f H A w).2)
    (fun w hw => by by_cases hc : Covers H (srRed f H A w).1 (srRed f H A w).2
                    · exact Or.inr hc
                    · exact Or.inl ⟨hw, hc⟩)
  have key := guess (Ωa := A.Ω) (K := Fin t → X) (X := X) (G := Fin t)
    (fun w => hwins f H A w ∧ ¬ Covers H (srRed f H A w).1 (srRed f H A w).2)
    (HGood f H A)
    (fun p x => f ((horsRed f H A).inv p (f x)) = f x)
    (fun i₀ => plantE (Equiv.refl X) i₀)
    (by
      rintro ω sk ⟨hw, hc⟩
      have hfresh := hw.1
      simp only [Covers, srRed, not_and, not_forall, not_exists] at hc
      have hnot : (A.forge ω (fun i => f (sk i))
          (hhist A ω (fun i => f (sk i)) (hsign H sk) A.r)).1 ∉
          (hhist A ω (fun i => f (sk i)) (hsign H sk) A.r).map (·.1) := by
        intro hmem
        obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
        exact hfresh e he he1
      obtain ⟨j, hj⟩ := hc hnot
      refine ⟨_, hw, ⟨j, rfl⟩, ?_⟩
      intro e he j' hj'
      exact hj e.1 (List.mem_map.mpr ⟨e, he, rfl⟩) j' (by simpa using hj'))
    (by
      intro ω i₀ sk x hg
      exact hgood_inv f H A ω i₀ sk x (by simpa [plantE] using hg))
  have hc : (Fintype.card (Fin t) : ℝ) = t := by simp
  rw [hc] at key
  unfold advInv
  exact le_trans split (add_le_add_left key _)

end
end CityHBS2

open CityHBS CityHBS2 in
theorem solution {X Y M : Type} [Fintype X] [Nonempty X] {t k : ℕ} [NeZero t] (f : X → Y)
    (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) :
    advHORS f H A ≤ t * advInv f (horsRed f H A) + advSR f H A :=
  CityHBS2.hors' f H A

