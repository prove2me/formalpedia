-- Prove2me | solution 1 for MindUploadOpen.CirculantNeuralEndomorphisms.coprime_remainder_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:09:07.604665+00:00
-- url     : https://prove2.me/submissions/c3abb981-b057-4abe-857a-c56f6babd288

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

namespace S04Circ

theorem valsub {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.mpr (Fin.le_iff_val_le_val.mpr h)
  · exact Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))

def inW (n p : ℕ) (a j : Fin n) : Prop := (a - j).val < p

instance (n p : ℕ) (a j : Fin n) : Decidable (inW n p a j) :=
  inferInstanceAs (Decidable ((a - j).val < p))


theorem step1 {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) (a v : Fin n) (h1 : 1 < n) :
    (inW n p a v ∧ ¬ inW n p a (v + ⟨1, h1⟩)) ↔ a = v := by
  have := a.isLt; have := v.isLt
  (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem step2 {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) (a v : Fin n) (h1 : 1 < n) :
    (inW n p a (v + ⟨1, h1⟩) ∧ ¬ inW n p a v) ↔ a = v + ⟨p, hpn⟩ := by
  have := a.isLt; have := v.isLt
  (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem rot {n p : ℕ} (i c j : Fin n) : inW n p (i + c) j ↔ inW n p i (j - c) := by
  have := i.isLt; have := c.isLt; have := j.isLt
  (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem refl {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) (i c j : Fin n) :
    inW n p (c - i) j ↔ inW n p i (c - j - ⟨p - 1, by omega⟩) := by
  have := i.isLt; have := c.isLt; have := j.isLt
  (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)


theorem gl {n p : ℕ} (hp : 2 ≤ p) (hpn : p + 2 ≤ n) (x y u : Fin n)
    (H : ∀ a, (inW n p a x ∧ ¬ inW n p a y) ↔ a = u) :
    (y = x + ⟨1, by omega⟩ ∧ u = x) ∨ (x = y + ⟨1, by omega⟩ ∧ u = x + ⟨p - 1, by omega⟩) := by
  have hx := x.isLt; have hy := y.isLt; have hu := u.isLt
  obtain ⟨d, hd⟩ : ∃ d, (y - x).val = d := ⟨_, rfl⟩
  have hdn : d < n := hd ▸ (y - x).isLt
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = n - 1 ∨ (2 ≤ d ∧ d ≤ n - 2)) with h | h | h | h
  · exfalso
    have hyx : y = x := by clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    subst hyx
    have := (H u).mpr rfl
    exact this.2 this.1
  · left
    have h1 : y = x + ⟨1, by omega⟩ := by clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    refine ⟨h1, ?_⟩
    have h2 : inW n p x x ∧ ¬ inW n p x y := by clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    exact ((H x).mp h2).symm
  · right
    have h1 : x = y + ⟨1, by omega⟩ := by clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    refine ⟨h1, ?_⟩
    have h2 : inW n p (x + ⟨p - 1, by omega⟩) x ∧ ¬ inW n p (x + ⟨p - 1, by omega⟩) y := by
      clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    exact ((H _).mp h2).symm
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t, t = if d + p ≤ n then 0 else d + p - n := ⟨_, rfl⟩
    have htn : t + 1 < n := by split_ifs at ht <;> omega
    have h2 : inW n p (x + ⟨t, by omega⟩) x ∧ ¬ inW n p (x + ⟨t, by omega⟩) y := by
      clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    have h3 : inW n p (x + ⟨t + 1, htn⟩) x ∧ ¬ inW n p (x + ⟨t + 1, htn⟩) y := by
      clear H; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    have e := ((H _).mp h2).trans ((H _).mp h3).symm
    clear H h2 h3; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem diff {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) (x y : Fin n) (hxy : x ≠ y) :
    ∃ a, inW n p a x ∧ ¬ inW n p a y := by
  have hx := x.isLt; have hy := y.isLt
  obtain ⟨d, hd⟩ : ∃ d, (y - x).val = d := ⟨_, rfl⟩
  have hdn : d < n := hd ▸ (y - x).isLt
  have hd0 : d ≠ 0 := by
    intro h0; apply hxy; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
  obtain ⟨t, ht⟩ : ∃ t, t = if d + p ≤ n then 0 else d + p - n := ⟨_, rfl⟩
  have htn : t < n := by split_ifs at ht <;> omega
  refine ⟨x + ⟨t, htn⟩, ?_⟩
  (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem sep {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) (a b : Fin n) (hab : a ≠ b) :
    ∃ j, inW n p a j ∧ ¬ inW n p b j := by
  have hx := a.isLt; have hy := b.isLt
  obtain ⟨d, hd⟩ : ∃ d, (b - a).val = d := ⟨_, rfl⟩
  have hdn : d < n := hd ▸ (b - a).isLt
  have hd0 : d ≠ 0 := by
    intro h0; apply hab; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
  obtain ⟨e, he⟩ : ∃ e, e = if p ≤ d then 0 else p - d := ⟨_, rfl⟩
  have hen : e < n := by split_ifs at he <;> omega
  refine ⟨a - ⟨e, hen⟩, ?_⟩
  (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem coord_eq {n p : ℕ} (j i : Fin n) :
    coordinate n p j i = if inW n p i j then 1 else 0 := by
  unfold coordinate inW
  have h : (i.val + n - j.val) % n = (i - j).val := by
    rw [Fin.val_sub]; congr 1; have := j.isLt; omega
  rw [h]; rfl


/-! ## small arithmetic facts in `Fin n` -/

theorem self_in {n p : ℕ} (hp : 1 ≤ p) (k : Fin n) : inW n p k k := by
  have := k.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem not_full {n p : ℕ} (hpn : p < n) (k : Fin n) : ¬ inW n p (k + ⟨p, hpn⟩) k := by
  have := k.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem cancel_add {n : ℕ} (a b c : Fin n) (h : a + c = b + c) : a = b := by
  have := a.isLt; have := b.isLt; have := c.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem two_ne {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    j + ⟨1, by omega⟩ + ⟨1, by omega⟩ ≠ j := by
  have := j.isLt; intro h; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem add_zero' {n : ℕ} (hn : 0 < n) (s : Fin n) : s + ⟨0, hn⟩ = s := by
  have := s.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem add_assoc' {n : ℕ} (a b c : Fin n) : a + b + c = a + (b + c) := by
  have := a.isLt; have := b.isLt; have := c.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem rotfin {n : ℕ} (hn : 0 < n) (s i : Fin n) : s + (i + (⟨0, hn⟩ - s)) = i := by
  have := s.isLt; have := i.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem bfin {n : ℕ} (s t P i : Fin n) (h : s + (t + P - i) = t) : s + P = i := by
  have := s.isLt; have := i.isLt; have := t.isLt; have := P.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem bstep {n : ℕ} (x y j s e : Fin n) (h1 : x = y + e) (h2 : x + j = s) :
    y + (j + e) = s := by
  have := x.isLt; have := y.isLt; have := j.isLt; have := s.isLt; have := e.isLt
  subst h1; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem iterate_val {n : ℕ} (z c : Fin n) (k : ℕ) :
    ((fun x => x + c)^[k] z).val = (z.val + k * c.val) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt z.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul,
      Nat.add_assoc]

theorem inv_exists {n p : ℕ} (h : 1 < n) (hcop : Nat.Coprime p n) : ∃ m, p * m % n = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hu := ZMod.coe_mul_inv_eq_one p hcop
  refine ⟨((p : ZMod n)⁻¹).val, ?_⟩
  have : ((p * ((p : ZMod n)⁻¹).val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hu
  rw [ZMod.natCast_eq_natCast_iff' _ _ n] at this
  rw [this]; exact Nat.mod_eq_of_lt h

theorem modarith (n v w m p : ℕ) (hv : v < n) (hw : w < n) (hm : p * m % n = 1) :
    (v + (w + n - v) * m * p) % n = w := by
  rw [Nat.mul_assoc, Nat.mul_comm m p, Nat.add_mod, Nat.mul_mod, hm, Nat.mul_one, Nat.mod_mod,
    ← Nat.add_mod]
  rw [show v + (w + n - v) = w + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw]

/-! ## counting windows -/

theorem cnt1 {n p : ℕ} (hpn : p ≤ n) (v : Fin n) :
    (Finset.univ.filter (fun j => inW n p v j)).card = p := by
  refine Eq.trans ?_ (Finset.card_range p)
  apply Finset.card_bij (fun j _ => (v - j).val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr hj
  · intro a _ b _ h
    have := a.isLt; have := b.isLt; have := v.isLt
    (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨v - ⟨b, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := v.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    · have := v.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

theorem cnt2 {n p : ℕ} (hpn : p ≤ n) (k : Fin n) :
    (Finset.univ.filter (fun i => inW n p i k)).card = p := by
  refine Eq.trans ?_ (Finset.card_range p)
  apply Finset.card_bij (fun i _ => (i - k).val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr hj
  · intro a _ b _ h
    have := a.isLt; have := b.isLt; have := k.isLt
    (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨k + ⟨b, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := k.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)
    · have := k.isLt; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega)

/-! ## ring endomorphisms of `NeuralRing n` are pullbacks -/

theorem sapp {n : ℕ} {ι : Type} (s : Finset ι) (g : ι → NeuralRing n) (i : Fin n) :
    (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i :=
  map_sum (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod 2) i) g s

theorem sum_single {n : ℕ} (f : NeuralRing n) : f = ∑ k, Pi.single k (f k) := by
  funext i; rw [sapp, Fintype.sum_pi_single]

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  exact this c

theorem hom_const {n : ℕ} (φ : NeuralRing n →+* NeuralRing n) (c : ZMod 2) :
    φ (fun _ => c) = fun _ => c := by
  rcases zmod2_cases c with h | h <;> subst h
  · exact φ.map_zero
  · exact φ.map_one

theorem single_eq {n : ℕ} (k : Fin n) (c : ZMod 2) :
    (Pi.single k c : NeuralRing n) = (fun _ => c) * Pi.single k 1 := by
  ext i; by_cases h : i = k
  · subst h; simp
  · simp [h]

theorem pullback_injective (n : ℕ) : Function.Injective (pullback n) := by
  intro q q' h
  funext i
  have := congrArg (fun φ => (φ (Pi.single (q i) (1 : ZMod 2))) i) h
  simp only [pullback, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
  by_contra hne
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (Ne.symm hne)] at this
  exact one_ne_zero this

theorem exists_pullback {n : ℕ} (φ : NeuralRing n →+* NeuralRing n) :
    ∃ q : Fin n → Fin n, φ = pullback n q := by
  classical
  have hsum : ∀ i : Fin n, ∑ k, φ (Pi.single k 1) i = 1 := by
    intro i
    have h1 : (∑ k, (Pi.single k (1 : ZMod 2) : NeuralRing n)) = 1 := by
      have := (sum_single (1 : NeuralRing n)).symm
      simpa using this
    have h2 := congrArg (fun f => f i) (congrArg φ h1)
    simp only [map_sum, map_one] at h2
    rw [sapp] at h2
    exact h2
  have hex : ∀ i : Fin n, ∃ k, φ (Pi.single k 1) i = 1 := by
    intro i
    by_contra hne
    push Not at hne
    have : ∑ k, φ (Pi.single k 1) i = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rcases zmod2_cases (φ (Pi.single k 1) i) with h | h
      · exact h
      · exact absurd h (hne k)
    rw [hsum i] at this
    exact one_ne_zero this
  choose q hq using hex
  refine ⟨q, ?_⟩
  have hother : ∀ i k, k ≠ q i → φ (Pi.single k 1) i = 0 := by
    intro i k hk
    have hm : (Pi.single k (1 : ZMod 2) : NeuralRing n) * Pi.single (q i) 1 = 0 := by
      ext l; by_cases h1 : l = k
      · subst h1; simp [hk]
      · simp [h1]
    have := congrArg (fun f => f i) (congrArg φ hm)
    simp only [map_mul, map_zero, Pi.mul_apply, hq i, mul_one, Pi.zero_apply] at this
    exact this
  ext f i
  have hf := sum_single f
  conv_lhs => rw [hf]
  rw [map_sum, sapp]
  show ∑ x, φ (Pi.single x (f x)) i = f (q i)
  rw [Finset.sum_eq_single (q i)]
  · rw [single_eq, map_mul, hom_const, Pi.mul_apply, hq i, mul_one]
  · intro k _ hk
    rw [single_eq, map_mul, Pi.mul_apply, hother i k hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem count_eq (n p : ℕ) : endomorphismCount n p = codeMapCount n p := by
  unfold endomorphismCount codeMapCount
  symm
  apply Nat.card_eq_of_bijective (neuralPullback n p)
  constructor
  · intro a b h
    apply Subtype.ext
    apply pullback_injective n
    exact congrArg Subtype.val h
  · rintro ⟨φ, hφ⟩
    obtain ⟨q, rfl⟩ := exists_pullback φ
    exact ⟨⟨q, hφ⟩, rfl⟩

/-! ## the permutation case -/

theorem perm_case {n p : ℕ} (hp : 3 ≤ p) (hpn : p + 2 ≤ n) (hcop : Nat.Coprime p n)
    (q σ : Fin n → Fin n) (hσ : ∀ j i, inW n p (q i) j ↔ inW n p i (σ j)) :
    (∃ c, q = fun i => i + c) ∨ (∃ c, q = fun i => c - i) := by
  have h1n : 1 < n := by omega
  have hn0 : 0 < n := by omega
  -- surjectivity via the orbit of `+ p`
  have hstep : ∀ v, (∀ a, q a ≠ v) → ∀ a, q a ≠ v + ⟨p, by omega⟩ := by
    intro v hv
    have hs : σ v = σ (v + ⟨1, h1n⟩) := by
      by_contra hne
      obtain ⟨a, ha1, ha2⟩ := diff (p := p) (by omega) (by omega) _ _ hne
      rw [← hσ] at ha1 ha2
      exact hv a ((step1 (by omega) (by omega) _ _ h1n).mp ⟨ha1, ha2⟩)
    intro a ha
    have := (step2 (by omega) (by omega) (q a) v h1n).mpr ha
    rw [hσ, hσ, ← hs] at this
    exact this.2 this.1
  have hsurj : Function.Surjective q := by
    by_contra hns
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨v, hv⟩ := hns
    have hit : ∀ k : ℕ, ∀ a, q a ≠ (fun x => x + (⟨p, by omega⟩ : Fin n))^[k] v := by
      intro k
      induction k with
      | zero => exact hv
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    obtain ⟨m, hm⟩ := inv_exists h1n hcop
    apply hit (((q ⟨0, hn0⟩).val + n - v.val) * m) ⟨0, hn0⟩
    apply Fin.ext
    rw [iterate_val]
    exact (modarith n v.val (q ⟨0, hn0⟩).val m p v.isLt (q ⟨0, hn0⟩).isLt hm).symm
  have hinj : Function.Injective q := Finite.injective_iff_surjective.mpr hsurj
  choose r hr using hsurj
  have hH : ∀ j a, (inW n p a (σ j) ∧ ¬ inW n p a (σ (j + ⟨1, h1n⟩))) ↔ a = r j := by
    intro j a
    rw [← hσ, ← hσ, step1 (by omega) (by omega) _ _ h1n]
    constructor
    · intro h; apply hinj; rw [h, hr]
    · intro h; rw [h, hr]
  have hG := fun j => gl (by omega) hpn _ _ _ (hH j)
  have hσinj : Function.Injective σ := by
    intro j j' h
    by_contra hne
    obtain ⟨a, ha1, ha2⟩ := diff (p := p) (by omega) (by omega) j j' hne
    have e1 := (hσ j (r a)).mp (by rw [hr]; exact ha1)
    rw [h] at e1
    have e2 := (hσ j' (r a)).mpr e1
    rw [hr] at e2
    exact ha2 e2
  have hAB : ∀ j, ¬ (σ (j + ⟨1, h1n⟩) = σ j + ⟨1, h1n⟩ ∧
      σ (j + ⟨1, h1n⟩) = σ (j + ⟨1, h1n⟩ + ⟨1, h1n⟩) + ⟨1, h1n⟩) := by
    rintro j ⟨h1, h2⟩
    have : σ j = σ (j + ⟨1, h1n⟩ + ⟨1, h1n⟩) := cancel_add _ _ _ (h1.symm.trans h2)
    exact two_ne (by omega) j (hσinj this).symm
  have hBA : ∀ j, ¬ (σ j = σ (j + ⟨1, h1n⟩) + ⟨1, h1n⟩ ∧
      σ (j + ⟨1, h1n⟩ + ⟨1, h1n⟩) = σ (j + ⟨1, h1n⟩) + ⟨1, h1n⟩) := by
    rintro j ⟨h1, h2⟩
    have : σ j = σ (j + ⟨1, h1n⟩ + ⟨1, h1n⟩) := h1.trans h2.symm
    exact two_ne (by omega) j (hσinj this).symm
  have hall : ∀ j : Fin n, (fun x => x + (⟨1, h1n⟩ : Fin n))^[j.val] ⟨0, hn0⟩ = j := by
    intro j; apply Fin.ext; rw [iterate_val]
    simp only [Nat.mul_one, Nat.zero_add]
    exact Nat.mod_eq_of_lt j.isLt
  rcases hG ⟨0, hn0⟩ with hz | hz
  · have hA : ∀ k : ℕ, σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩ + ⟨1, h1n⟩) =
        σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) + ⟨1, h1n⟩ ∧
        r ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) =
        σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) := by
      intro k
      induction k with
      | zero => exact hz
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases hG ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩ + ⟨1, h1n⟩) with h | h
        · exact h
        · exact absurd ⟨ih.1, h.1⟩ (hAB _)
    have hA' : ∀ j, σ (j + ⟨1, h1n⟩) = σ j + ⟨1, h1n⟩ ∧ r j = σ j := by
      intro j; have := hA j.val; rwa [hall j] at this
    have hform : ∀ k : ℕ, σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) =
        σ ⟨0, hn0⟩ + (fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩ := by
      intro k
      induction k with
      | zero => exact (add_zero' hn0 _).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', (hA' _).1, ih, add_assoc']
    have hform' : ∀ j, σ j = σ ⟨0, hn0⟩ + j := by
      intro j; have := hform j.val; rwa [hall j] at this
    left
    refine ⟨⟨0, hn0⟩ - σ ⟨0, hn0⟩, funext fun i => ?_⟩
    have hri : r (i + (⟨0, hn0⟩ - σ ⟨0, hn0⟩)) = i := by
      rw [(hA' _).2, hform', rotfin]
    calc q i = q (r (i + (⟨0, hn0⟩ - σ ⟨0, hn0⟩))) := by rw [hri]
      _ = i + (⟨0, hn0⟩ - σ ⟨0, hn0⟩) := hr _
  · have hB : ∀ k : ℕ, σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) =
        σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩ + ⟨1, h1n⟩) + ⟨1, h1n⟩ ∧
        r ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) =
        σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) + ⟨p - 1, by omega⟩ := by
      intro k
      induction k with
      | zero => exact hz
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases hG ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩ + ⟨1, h1n⟩) with h | h
        · exact absurd ⟨ih.1, h.1⟩ (hBA _)
        · exact h
    have hB' : ∀ j, σ j = σ (j + ⟨1, h1n⟩) + ⟨1, h1n⟩ ∧ r j = σ j + ⟨p - 1, by omega⟩ := by
      intro j; have := hB j.val; rwa [hall j] at this
    have hform : ∀ k : ℕ, σ ((fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩) +
        (fun x => x + (⟨1, h1n⟩ : Fin n))^[k] ⟨0, hn0⟩ = σ ⟨0, hn0⟩ := by
      intro k
      induction k with
      | zero => exact add_zero' hn0 _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact bstep _ _ _ _ _ (hB' _).1 ih
    have hform' : ∀ j, σ j + j = σ ⟨0, hn0⟩ := by
      intro j; have := hform j.val; rwa [hall j] at this
    right
    refine ⟨σ ⟨0, hn0⟩ + ⟨p - 1, by omega⟩, funext fun i => ?_⟩
    have hri : r (σ ⟨0, hn0⟩ + ⟨p - 1, by omega⟩ - i) = i := by
      rw [(hB' _).2]
      exact bfin _ _ _ _ (hform' _)
    calc q i = q (r (σ ⟨0, hn0⟩ + ⟨p - 1, by omega⟩ - i)) := by rw [hri]
      _ = σ ⟨0, hn0⟩ + ⟨p - 1, by omega⟩ - i := hr _

/-! ## classification of neural code maps -/

theorem sum_if {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (c : ℕ) :
    (∑ j, if P j then c else 0) = (Finset.univ.filter P).card * c := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, Nat.add_zero]

theorem classify {n p : ℕ} (hp : 3 ≤ p) (hpn : p + 2 ≤ n) (hcop : Nat.Coprime p n)
    (q : Fin n → Fin n) (hq : IsNeuralCodeMap n p q) :
    (∃ c, q = fun _ => c) ∨ (∃ c, q = fun i => i + c) ∨ (∃ c, q = fun i => c - i) := by
  classical
  have hn0 : 0 < n := by omega
  have hq' : ∀ j, (∀ i, ¬ inW n p (q i) j) ∨ (∀ i, inW n p (q i) j) ∨
      ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k := by
    intro j
    rcases hq j with h | h | ⟨k, h⟩
    · left; intro i hi
      have := congrFun h i
      simp only [coord_eq, if_pos hi, Pi.zero_apply] at this
      exact one_ne_zero this
    · right; left; intro i
      have := congrFun h i
      by_contra hi
      simp only [coord_eq, if_neg hi, Pi.one_apply] at this
      exact zero_ne_one this
    · right; right; refine ⟨k, fun i => ?_⟩
      have := congrFun h i
      simp only [coord_eq] at this
      by_cases h1 : inW n p (q i) j <;> by_cases h2 : inW n p i k
      · exact iff_of_true h1 h2
      · rw [if_pos h1, if_neg h2] at this; exact absurd this one_ne_zero
      · rw [if_neg h1, if_pos h2] at this; exact absurd this zero_ne_one
      · exact iff_of_false h1 h2
  have hcard : ∀ j, (Finset.univ.filter (fun i => inW n p (q i) j)).card =
      (if (∀ i, inW n p (q i) j) then n else 0) +
      (if (∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k) then p else 0) := by
    intro j
    rcases hq' j with h | h | ⟨k, h⟩
    · have hT1 : ¬ ∀ i, inW n p (q i) j := fun h' => h ⟨0, hn0⟩ (h' _)
      have hTw : ¬ ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k := by
        rintro ⟨k, hk⟩; exact h k ((hk k).mpr (self_in (by omega) k))
      rw [if_neg hT1, if_neg hTw, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact h i
    · have hTw : ¬ ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k := by
        rintro ⟨k, hk⟩
        exact not_full (by omega) k ((hk (k + ⟨p, by omega⟩)).mp (h _))
      rw [if_pos h, if_neg hTw, Finset.filter_true_of_mem (fun i _ => h i), Finset.card_univ,
        Fintype.card_fin]
      rfl
    · have hT1 : ¬ ∀ i, inW n p (q i) j := by
        intro h'
        exact not_full (by omega) k ((h (k + ⟨p, by omega⟩)).mp (h' _))
      rw [if_neg hT1, if_pos ⟨k, h⟩, Finset.filter_congr (fun i _ => h i), cnt2 (by omega)]
      simp
  have hsum1 : ∑ i, (Finset.univ.filter (fun j => inW n p (q i) j)).card = n * p := by
    simp only [cnt1 (show p ≤ n by omega)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hswap : ∑ i, (Finset.univ.filter (fun j => inW n p (q i) j)).card =
      ∑ j, (Finset.univ.filter (fun i => inW n p (q i) j)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hsum2 : ∑ j, (Finset.univ.filter (fun i => inW n p (q i) j)).card =
      (Finset.univ.filter (fun j => ∀ i, inW n p (q i) j)).card * n +
      (Finset.univ.filter (fun j => ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k)).card * p := by
    rw [Finset.sum_congr rfl (fun j _ => hcard j), Finset.sum_add_distrib, sum_if, sum_if]
  obtain ⟨b, hb⟩ : ∃ b, (Finset.univ.filter (fun j => ∀ i, inW n p (q i) j)).card = b :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w,
      (Finset.univ.filter (fun j => ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k)).card = w :=
    ⟨_, rfl⟩
  have hwn : w ≤ n := by
    rw [← hw]; exact (Finset.card_filter_le _ _).trans (by simp)
  have heq : n * p = b * n + w * p := by rw [← hsum1, hswap, hsum2, hb, hw]
  have hdvd : n ∣ w := by
    have h1 : w * p = n * (p - b) := by
      rw [Nat.mul_sub]; rw [Nat.mul_comm b n] at heq; omega
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right ⟨_, h1⟩
  have hw01 : w = 0 ∨ w = n := by
    obtain ⟨c, hc⟩ := hdvd
    rcases c with _ | _ | c
    · left; simpa using hc
    · right; simpa using hc
    · exfalso
      have h2 : n * (c + 2) ≤ n * 1 := by rw [← hc]; simpa using hwn
      have := Nat.le_of_mul_le_mul_left h2 hn0
      omega
  rcases hw01 with h0 | hn'
  · left
    have hnoW : ∀ j, ¬ ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k := by
      intro j hj
      have : (Finset.univ.filter (fun j => ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k)).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj⟩
      omega
    refine ⟨q ⟨0, hn0⟩, funext fun i => ?_⟩
    by_contra hne
    obtain ⟨j, hj1, hj2⟩ := sep (p := p) (by omega) (by omega) _ _ hne
    rcases hq' j with h | h | h
    · exact h i hj1
    · exact hj2 (h _)
    · exact hnoW j h
  · right
    have hallW : ∀ j, ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k := by
      have hu := Finset.eq_univ_of_card
        (Finset.univ.filter (fun j => ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k))
        (by rw [hw, hn', Fintype.card_fin])
      intro j
      have : j ∈ Finset.univ.filter (fun j => ∃ k, ∀ i, inW n p (q i) j ↔ inW n p i k) := by
        rw [hu]; exact Finset.mem_univ j
      simpa using this
    choose σ hσ using hallW
    exact perm_case hp hpn hcop q σ hσ

theorem backward {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) (q : Fin n → Fin n)
    (h : (∃ c, q = fun _ => c) ∨ (∃ c, q = fun i => i + c) ∨ (∃ c, q = fun i => c - i)) :
    IsNeuralCodeMap n p q := by
  rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> intro j
  · by_cases hc : inW n p c j
    · right; left; funext i; simp only [coord_eq, if_pos hc, Pi.one_apply]
    · left; funext i; simp only [coord_eq, if_neg hc, Pi.zero_apply]
  · right; right; refine ⟨j - c, funext fun i => ?_⟩
    simp only [coord_eq, rot]
  · right; right; refine ⟨c - j - ⟨p - 1, by omega⟩, funext fun i => ?_⟩
    simp only [coord_eq, refl hp1 hpn]

theorem main_count {n p : ℕ} (hp : 3 ≤ p) (hpn : p + 2 ≤ n) (hcop : Nat.Coprime p n) :
    codeMapCount n p = 3 * n := by
  have hn0 : 0 < n := by omega
  have h1n : 1 < n := by omega
  let F : Fin n ⊕ (Fin n ⊕ Fin n) → (Fin n → Fin n) :=
    Sum.elim (fun c _ => c) (Sum.elim (fun c i => i + c) (fun c i => c - i))
  have hF : Function.Injective F := by
    intro x y hxy
    have h0 := congrFun hxy ⟨0, hn0⟩
    have h1 := congrFun hxy ⟨1, h1n⟩
    clear hxy
    rcases x with c | c | c <;> rcases y with c' | c' | c' <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr] at h0 h1 <;>
      have := c.isLt <;> have := c'.isLt <;>
      first
      | (exfalso; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega))
      | (simp only [Sum.inl.injEq, Sum.inr.injEq]; (simp only [inW, Fin.ext_iff, valsub, Fin.val_add_eq_ite] at *; (try split_ifs at *) <;> omega))
  have hiff : ∀ q, IsNeuralCodeMap n p q ↔ q ∈ Set.range F := by
    intro q
    constructor
    · intro hq
      rcases classify hp hpn hcop q hq with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨Sum.inl c, rfl⟩
      · exact ⟨Sum.inr (Sum.inl c), rfl⟩
      · exact ⟨Sum.inr (Sum.inr c), rfl⟩
    · rintro ⟨x, rfl⟩
      apply backward (by omega) (by omega)
      rcases x with c | c | c
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr (Or.inl ⟨c, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, rfl⟩)
  unfold codeMapCount NeuralCodeMaps
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans (Equiv.ofInjective F hF).symm),
    Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

end S04Circ

theorem solution
    (n p d r : ℕ) (hp : 2 < p) (hpn : p < n - 1)
    (hcoprime : Nat.Coprime p n) (hn : n = p * d + r)
    (hr : 2 < r ∧ r < p) :
    endomorphismCount n p = 3 * n := by
  rw [S04Circ.count_eq, S04Circ.main_count (by omega) (by omega) hcoprime]
