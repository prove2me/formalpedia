-- Prove2me | solution 1 for InterdepComplexity.proposition_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:57:27.477865+00:00
-- url     : https://prove2.me/submissions/02286fdc-616b-4abc-a4ad-9b9d984d2710

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

-- ===== Solutions/P46/Two.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P46

variable {n k : ℕ}

/-- an extreme point admits no symmetric perturbation -/
theorem eq_of_perturb (σ : SignalOrders n k) {x d : AllocRule n k}
    (hx : x ∈ (truthfulPolytope σ).extremePoints ℝ)
    (h1 : x + d ∈ truthfulPolytope σ) (h2 : x - d ∈ truthfulPolytope σ) : d = 0 := by
  have hmid : x ∈ openSegment ℝ (x + d) (x - d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext i s; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
  have := hx.2 h1 h2 hmid
  funext i s
  have := congrFun (congrFun this i) s
  simp only [Pi.add_apply] at this
  simp only [Pi.zero_apply]; linarith

theorem le_one_of_mem {σ : SignalOrders n k} {x : AllocRule n k} (hx : x ∈ truthfulPolytope σ)
    (i : Fin n) (s : Profile n k) : x i s ≤ 1 := by
  rw [← hx.2.1 s]
  exact Finset.single_le_sum (f := fun j => x j s) (fun j _ => hx.1 j s) (Finset.mem_univ i)

/-! ### Two agents: level-set perturbation -/

/-- shift the level `θ` by `c` -/
noncomputable def φ (θ c z : ℝ) : ℝ := if z = θ then z + c else z

theorem φ_mono {θ c ε : ℝ} (hc : |c| ≤ ε) {z z' : ℝ}
    (hz : z ≠ θ → ε ≤ |z - θ|) (hz' : z' ≠ θ → ε ≤ |z' - θ|) (h : z ≤ z') : φ θ c z ≤ φ θ c z' := by
  unfold φ
  have hc1 := le_abs_self c
  have hc2 := neg_abs_le c
  by_cases e : z = θ <;> by_cases e' : z' = θ
  · rw [if_pos e, if_pos e', e, e']
  · rw [if_pos e, if_neg e']
    have := hz' e'
    have hlt : θ < z' := lt_of_le_of_ne (e ▸ h) (Ne.symm e')
    rw [abs_of_pos (by linarith)] at this
    linarith
  · rw [if_neg e, if_pos e']
    have := hz e
    have hlt : z < θ := lt_of_le_of_ne (e' ▸ h) e
    rw [abs_of_neg (by linarith)] at this
    linarith
  · rw [if_neg e, if_neg e']; exact h

theorem two_agents (σ : SignalOrders 2 k) : HasIntegralVertices (truthfulPolytope σ) := by
  intro x hx i0 s0
  have hxT : x ∈ truthfulPolytope σ := extremePoints_subset hx
  have hx1 : ∀ s, x 1 s = 1 - x 0 s := fun s => by
    have := hxT.2.1 s; rw [Fin.sum_univ_two] at this; linarith
  by_contra hfrac
  push Not at hfrac
  -- θ = x_0(s0) is strictly between 0 and 1
  set θ := x 0 s0 with hθ
  have hθ01 : 0 < θ ∧ θ < 1 := by
    have a0 := hxT.1 0 s0
    have a1 := le_one_of_mem hxT 0 s0
    have b0 : θ ≠ 0 := by
      intro e
      have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases two i0 with rfl | rfl
      · exact hfrac 0 (by rw [← hθ, e]; simp)
      · exact hfrac 1 (by rw [hx1, ← hθ, e]; simp)
    have b1 : θ ≠ 1 := by
      intro e
      have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases two i0 with rfl | rfl
      · exact hfrac 1 (by rw [← hθ, e]; simp)
      · exact hfrac 0 (by rw [hx1, ← hθ, e]; simp)
    exact ⟨lt_of_le_of_ne a0 (Ne.symm b0), lt_of_le_of_ne a1 b1⟩
  -- the gap
  let g : Profile 2 k → ℝ := fun s => if x 0 s = θ then 1 else |x 0 s - θ|
  have hg : ∀ s, 0 < g s := fun s => by
    simp only [g]; split_ifs with h
    · norm_num
    · exact abs_pos.2 (sub_ne_zero.2 h)
  have : Nonempty (Profile 2 k) := ⟨s0⟩
  obtain ⟨m, hm⟩ := Finite.exists_min g
  set ε := min (g m) (min θ (1 - θ)) with hε
  have hε0 : 0 < ε := lt_min (hg m) (lt_min hθ01.1 (by linarith [hθ01.2]))
  have hεθ : ε ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hεθ' : ε ≤ 1 - θ := (min_le_right _ _).trans (min_le_right _ _)
  have hgap : ∀ s, x 0 s ≠ θ → ε ≤ |x 0 s - θ| := fun s h => by
    have := hm s
    simp only [g, if_neg h] at this
    exact (min_le_left _ _).trans (by
      have hgm : g m ≤ |x 0 s - θ| := this
      exact hgm)
  -- the perturbed rules
  let y : ℝ → AllocRule 2 k := fun c i s => if i = 0 then φ θ c (x 0 s) else 1 - φ θ c (x 0 s)
  have hy : ∀ c, |c| ≤ ε → y c ∈ truthfulPolytope σ := by
    intro c hc
    have hφ0 : ∀ s, 0 ≤ φ θ c (x 0 s) ∧ φ θ c (x 0 s) ≤ 1 := by
      intro s
      unfold φ
      have := hxT.1 0 s
      have := le_one_of_mem hxT 0 s
      have := le_abs_self c; have := neg_abs_le c
      split_ifs with h
      · rw [h]; constructor <;> linarith
      · exact ⟨by linarith, by linarith⟩
    refine ⟨fun i s => ?_, fun s => ?_, fun i r t t' h => ?_⟩
    · by_cases hi : i = 0
      · simp only [y, hi, if_true]; exact (hφ0 s).1
      · simp only [y, hi, if_false]; linarith [(hφ0 s).2]
    · simp [y, Fin.sum_univ_two]
    · have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      have hm := hxT.2.2 i r t t' h
      rcases two i with rfl | rfl
      · simp only [y, if_true]
        exact φ_mono hc (hgap _) (hgap _) hm
      · simp only [y, one_ne_zero, if_false]
        rw [hx1, hx1] at hm
        have := φ_mono hc (hgap (join 1 t' r)) (hgap (join 1 t r)) (by linarith)
        linarith
  have hy0 : y 0 = x := by
    funext i s
    by_cases hi : i = 0
    · subst hi; simp [y, φ]
    · have : i = 1 := by
        have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        exact (two i).resolve_left hi
      subst this; simp [y, φ, hx1]
  -- the perturbation direction
  let d : AllocRule 2 k := y ε - x
  have hd1 : x + d = y ε := by simp [d]
  have hd2 : x - d = y (-ε) := by
    funext i s
    simp only [d, Pi.sub_apply, y]
    by_cases hi : i = 0
    · simp only [hi, if_true]
      rw [← hy0]; simp only [y, hi, if_true]
      unfold φ; split_ifs <;> ring
    · simp only [hi, if_false]
      rw [← hy0]; simp only [y, hi, if_false]
      unfold φ; split_ifs <;> ring
  have hd := eq_of_perturb σ hx (hd1 ▸ hy ε (by rw [abs_of_pos hε0])) (hd2 ▸ hy (-ε) (by
    rw [abs_neg, abs_of_pos hε0]))
  have := congrFun (congrFun hd 0) s0
  simp only [d, Pi.sub_apply, Pi.zero_apply, y, if_true, φ, ← hθ, if_true] at this
  linarith

end InterdepComplexity.P46
end

-- ===== Solutions/P46/K2a.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P46
open Finset Classical

variable {n : ℕ}

abbrev Ix (n : ℕ) := Fin n × Profile n 2

/-- flip the signal of agent `i` -/
def fl (i : Fin n) (s : Profile n 2) : Profile n 2 := Function.update s i (Fin.rev (s i))

theorem fl_self (i : Fin n) (s : Profile n 2) : fl i s i = Fin.rev (s i) := by simp [fl]

theorem fl_ne (i : Fin n) (s : Profile n 2) (j : Fin n) (h : j ≠ i) : fl i s j = s j := by
  simp [fl, h]

theorem fl_fl (i : Fin n) (s : Profile n 2) : fl i (fl i s) = s := by
  funext j; by_cases h : j = i
  · subst h; simp [fl]
  · simp [fl, h]

theorem fl_join (i : Fin n) (t : Fin 2) (r : Others n 2 i) : fl i (join i t r) = join i (Fin.rev t) r := by
  funext j; by_cases h : j = i
  · subst h; simp [fl, join]
  · simp [fl, join, h]

theorem others_fl (i : Fin n) (s : Profile n 2) : others (fl i s) i = others s i := by
  funext j; simp [others, fl, Function.update_of_ne j.2]

theorem others_join (i : Fin n) (t : Fin 2) (r : Others n 2 i) : others (join i t r) i = r := by
  funext j; simp [others, join, j.2]

theorem join_at (i : Fin n) (t : Fin 2) (r : Others n 2 i) : join i t r i = t := by simp [join]

theorem rev_of_ne {t t' : Fin 2} (h : t ≠ t') : t' = Fin.rev t := by
  revert t t'; decide

theorem rev_val_add (t : Fin 2) : (Fin.rev t).val + t.val = 1 := by
  fin_cases t <;> rfl

/-- the parity sign of a profile -/
noncomputable def par (s : Profile n 2) : ℝ := (-1) ^ (∑ j, (s j).val)

theorem par_fl (i : Fin n) (s : Profile n 2) : par (fl i s) = - par s := by
  have hsum : ∑ j, (fl i s j).val + ∑ j, (s j).val = 2 * (∑ j ∈ univ.erase i, (s j).val) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have e : ∑ j ∈ univ.erase i, (fl i s j).val = ∑ j ∈ univ.erase i, (s j).val :=
      Finset.sum_congr rfl fun j hj => by rw [fl_ne i s j (Finset.ne_of_mem_erase hj)]
    rw [e, fl_self]
    have := rev_val_add (s i)
    omega
  unfold par
  have h1 : (-1 : ℝ) ^ (∑ j, (fl i s j).val) * (-1) ^ (∑ j, (s j).val) = -1 := by
    rw [← pow_add, hsum, pow_succ, pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (∑ j, (s j).val) * (-1) ^ (∑ j, (s j).val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (∑ j, (fl i s j).val)
      = (-1) ^ (∑ j, (fl i s j).val) * ((-1) ^ (∑ j, (s j).val) * (-1) ^ (∑ j, (s j).val)) := by
        rw [h2, mul_one]
    _ = - (-1) ^ (∑ j, (s j).val) := by rw [← mul_assoc, h1]; ring

theorem par_ne (s : Profile n 2) : par s ≠ 0 := by
  unfold par; exact pow_ne_zero _ (by norm_num)

/-! ### The fractional entries and the tight links of a table `x` -/

section defs
variable (σ : SignalOrders n 2) (x : AllocRule n 2)

def fr (q : Ix n) : Prop := 0 < x q.1 q.2 ∧ x q.1 q.2 < 1

noncomputable def FF : Finset (Ix n) := univ.filter (fr x)

noncomputable def VV : Finset (Profile n 2) := (FF x).image Prod.snd

def flp (q : Ix n) : Ix n := (q.1, fl q.1 q.2)

def rel (q : Ix n) : Prop :=
  σ q.1 (others q.2 q.1) (q.2 q.1) (Fin.rev (q.2 q.1)) ∨
    σ q.1 (others q.2 q.1) (Fin.rev (q.2 q.1)) (q.2 q.1)

def lk (q : Ix n) : Prop := fr x q ∧ rel σ q ∧ x q.1 q.2 = x (flp q).1 (flp q).2

noncomputable def LL : Finset (Ix n) := univ.filter fun q => lk σ x q ∧ q.2 q.1 = 0

end defs

theorem flp_flp (q : Ix n) : flp (flp q) = q := by
  obtain ⟨i, s⟩ := q; simp [flp, fl_fl]

theorem flp_inj : Function.Injective (flp (n := n)) := fun a b h => by
  rw [← flp_flp a, h, flp_flp]

section facts
variable {σ : SignalOrders n 2} {x : AllocRule n 2}

theorem lk_flp {q : Ix n} (h : lk σ x q) : lk σ x (flp q) := by
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨h0, h1⟩, hr, he⟩ := h
  simp only [flp] at he ⊢
  refine ⟨⟨he ▸ h0, he ▸ h1⟩, ?_, ?_⟩
  · simp only [rel, others_fl, fl_self, Fin.rev_rev] at hr ⊢
    exact hr.symm
  · simp only [flp, fl_fl]; exact he.symm

theorem fr_flp_of_lk {q : Ix n} (h : lk σ x q) : fr x (flp q) := (lk_flp h).1

theorem mem_FF {q : Ix n} : q ∈ FF x ↔ fr x q := by simp [FF]

theorem mem_LL {q : Ix n} : q ∈ LL σ x ↔ lk σ x q ∧ q.2 q.1 = 0 := by simp [LL]

theorem LL_sub : LL σ x ⊆ FF x := fun q hq => mem_FF.2 (mem_LL.1 hq).1.1

theorem LL_img_sub : (LL σ x).image flp ⊆ FF x := by
  intro q hq
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
  exact mem_FF.2 (fr_flp_of_lk (mem_LL.1 hl).1)

theorem LL_disj : Disjoint (LL σ x) ((LL σ x).image flp) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq'
  have a := (mem_LL.1 hl).2
  have b := (mem_LL.1 hq).2
  simp only [flp, fl_self, a] at b
  exact absurd b (by decide)

theorem card_LL : 2 * (LL σ x).card ≤ (FF x).card := by
  have := Finset.card_le_card (Finset.union_subset (LL_sub (σ := σ) (x := x)) (LL_img_sub (σ := σ)))
  rw [Finset.card_union_of_disjoint LL_disj, Finset.card_image_of_injective _ flp_inj] at this
  omega

end facts

end InterdepComplexity.P46
end

-- ===== Solutions/P46/K2b.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P46
open Finset Classical

variable {n : ℕ} {σ : SignalOrders n 2} {x : AllocRule n 2}

theorem mem_VV {v : Profile n 2} : v ∈ VV x ↔ ∃ i, fr x (i, v) := by
  simp only [VV, Finset.mem_image, mem_FF]
  constructor
  · rintro ⟨⟨i, w⟩, h, rfl⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨(i, v), h, rfl⟩

theorem two_frac (hT : x ∈ truthfulPolytope σ) {i : Fin n} {v : Profile n 2} (h : fr x (i, v)) :
    ∃ j, j ≠ i ∧ fr x (j, v) := by
  by_contra hc
  push Not at hc
  have h01 : ∀ j, j ≠ i → x j v = 0 ∨ x j v = 1 := by
    intro j hj
    have := hc j hj
    have a := hT.1 j v
    have b := le_one_of_mem hT j v
    simp only [fr, not_and, not_lt] at this
    rcases eq_or_lt_of_le a with e | e
    · exact Or.inl e.symm
    · exact Or.inr (le_antisymm b (this e))
  have hs := hT.2.1 v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  have hS : ∑ j ∈ univ.erase i, x j v = 1 - x i v := by linarith
  obtain ⟨h0, h1⟩ := h
  by_cases hex : ∃ j, j ≠ i ∧ x j v = 1
  · obtain ⟨j, hj, e⟩ := hex
    have := Finset.single_le_sum (f := fun j => x j v) (fun j _ => hT.1 j v)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    simp only [e] at this
    linarith
  · push Not at hex
    have : ∑ j ∈ univ.erase i, x j v = 0 :=
      Finset.sum_eq_zero fun j hj => (h01 j (Finset.ne_of_mem_erase hj)).resolve_right
        (hex j (Finset.ne_of_mem_erase hj))
    linarith

theorem card_VV (hT : x ∈ truthfulPolytope σ) : 2 * (VV x).card ≤ (FF x).card := by
  have hmap : ((FF x : Set (Ix n))).MapsTo Prod.snd (VV x) := fun q hq =>
    Finset.mem_image.2 ⟨q, hq, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨i, hi⟩ := mem_VV.1 hv
  obtain ⟨j, hji, hj⟩ := two_frac hT hi
  apply Finset.one_lt_card.2
  refine ⟨(i, v), ?_, (j, v), ?_, ?_⟩
  · simp [Finset.mem_filter, mem_FF, hi]
  · simp [Finset.mem_filter, mem_FF, hj]
  · intro e; exact hji (congrArg Prod.fst e).symm

/-! ### The linear system -/

variable (σ x)

/-- the rows: one per profile with a fractional entry, one per link representative -/
abbrev RR := {v // v ∈ VV x} ⊕ {l // l ∈ LL σ x}

/-- extension by zero off the fractional entries -/
noncomputable def EE : ({q // q ∈ FF x} → ℝ) →ₗ[ℝ] (Ix n → ℝ) where
  toFun d q := if h : q ∈ FF x then d ⟨q, h⟩ else 0
  map_add' a b := by funext q; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- the constraint rows -/
noncomputable def GG : (Ix n → ℝ) →ₗ[ℝ] (RR σ x → ℝ) where
  toFun D r := Sum.elim (fun v => ∑ i, D (i, v.1)) (fun l => D l.1 - D (flp l.1)) r
  map_add' a b := by
    funext r; rcases r with v | l
    · simp [Finset.sum_add_distrib]
    · simp only [Sum.elim_inr, Pi.add_apply]; ring
  map_smul' c a := by
    funext r; rcases r with v | l
    · simp [Finset.mul_sum]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- a linear functional with coefficients `c` -/
noncomputable def lin {R : Type} [Fintype R] (c : R → ℝ) : (R → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ r, c r * u r
  map_add' u w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

variable {σ x}

theorem EE_apply (d : {q // q ∈ FF x} → ℝ) (q : Ix n) :
    EE x d q = if h : q ∈ FF x then d ⟨q, h⟩ else 0 := rfl

theorem EE_zero (d : {q // q ∈ FF x} → ℝ) {q : Ix n} (h : q ∉ FF x) : EE x d q = 0 := by
  rw [EE_apply, dif_neg h]

theorem ker_ne (hT : x ∈ truthfulPolytope σ) (hne : (FF x).Nonempty) :
    LinearMap.ker (GG σ x ∘ₗ EE x) ≠ ⊥ := by
  have hdim : Module.finrank ℝ ({q // q ∈ FF x} → ℝ) = (FF x).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hdimR : Module.finrank ℝ (RR σ x → ℝ) = (VV x).card + (LL σ x).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  by_cases hA : (VV x).card + (LL σ x).card < (FF x).card
  · apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [hdim, hdimR]; exact hA
  · have hV := card_VV hT
    have hL := card_LL (σ := σ) (x := x)
    have hF : (FF x).card = (VV x).card + (LL σ x).card := by omega
    have hU : LL σ x ∪ (LL σ x).image flp = FF x := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset LL_sub LL_img_sub)
      rw [Finset.card_union_of_disjoint LL_disj, Finset.card_image_of_injective _ flp_inj]
      omega
    -- the dependency among the rows
    let c : RR σ x → ℝ := Sum.elim (fun v => par v.1) (fun l => - par l.1.2)
    have hlam : ∀ d, lin c (GG σ x (EE x d)) = 0 := by
      intro d
      set D := EE x d with hD
      show ∑ r, c r * GG σ x D r = 0
      rw [Fintype.sum_sum_type]
      simp only [c, GG, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort (VV x) (fun v => par v * ∑ i, D (i, v)),
        Finset.sum_coe_sort (LL σ x) (fun l => -par l.2 * (D l - D (flp l)))]
      have e1 : ∑ v ∈ VV x, par v * ∑ i, D (i, v) = ∑ q ∈ FF x, par q.2 * D q := by
        have : ∑ v ∈ VV x, par v * ∑ i, D (i, v) = ∑ q ∈ (univ : Finset (Fin n)) ×ˢ VV x, par q.2 * D q := by
          rw [Finset.sum_product_right]
          exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
        rw [this]
        symm
        apply Finset.sum_subset
        · intro q hq
          exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨q, hq, rfl⟩⟩
        · intro q _ hq
          rw [hD, EE_zero d hq, mul_zero]
      rw [e1, ← hU, Finset.sum_union LL_disj, Finset.sum_image (fun a _ b _ h => flp_inj h)]
      have e2 : ∀ l : Ix n, par (flp l).2 = - par l.2 := fun l => par_fl l.1 l.2
      simp only [e2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun l _ => by ring
    obtain ⟨q0, hq0⟩ := hne
    have hv0 : q0.2 ∈ VV x := Finset.mem_image.2 ⟨q0, hq0, rfl⟩
    have hsurj : LinearMap.range (lin c) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨(y / par q0.2) • Pi.single (Sum.inl ⟨q0.2, hv0⟩) 1, ?_⟩
      show ∑ r, c r * ((y / par q0.2) • Pi.single (Sum.inl ⟨q0.2, hv0⟩ : RR σ x) (1 : ℝ)) r = y
      rw [Finset.sum_eq_single (Sum.inl ⟨q0.2, hv0⟩)]
      · simp only [c, Sum.elim_inl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        field_simp [par_ne q0.2]
      · intro r _ hr
        simp [Pi.single_apply, hr]
      · simp
    have hrk := (lin c).finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, hdimR] at hrk
    have hle : LinearMap.range (GG σ x ∘ₗ EE x) ≤ LinearMap.ker (lin c) := by
      rintro _ ⟨d, rfl⟩; exact hlam d
    have h1 := Submodule.finrank_mono hle
    have h2 := (GG σ x ∘ₗ EE x).finrank_range_add_finrank_ker
    rw [hdim] at h2
    intro hbot
    rw [hbot, finrank_bot] at h2
    omega

end InterdepComplexity.P46
end

-- ===== Solutions/P46/K2c.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P46
open Finset Classical

variable {n : ℕ}

theorem exists_pos_lb {ι : Type} [Fintype ι] (f : ι → ℝ) : ∃ δ > 0, ∀ i, 0 < f i → δ ≤ f i := by
  by_cases hs : (univ.filter fun i => 0 < f i).Nonempty
  · obtain ⟨i, hi, hmin⟩ := (univ.filter fun i => 0 < f i).exists_min_image f hs
    refine ⟨f i, (Finset.mem_filter.1 hi).2, fun j hj => hmin j (Finset.mem_filter.2 ⟨mem_univ _, hj⟩)⟩
  · refine ⟨1, one_pos, fun i hi => ?_⟩
    exact absurd ⟨i, Finset.mem_filter.2 ⟨mem_univ _, hi⟩⟩ hs

theorem two_signals (σ : SignalOrders n 2) (hσ : ∀ i r, IsStrictOrder (Fin 2) (σ i r)) :
    HasIntegralVertices (truthfulPolytope σ) := by
  intro x hx i0 s0
  have hT : x ∈ truthfulPolytope σ := extremePoints_subset hx
  by_contra hz
  push Not at hz
  have hq0 : fr x (i0, s0) := by
    refine ⟨lt_of_le_of_ne (hT.1 i0 s0) (fun e => hz 0 (by simp [← e])), ?_⟩
    exact lt_of_le_of_ne (le_one_of_mem hT i0 s0) (fun e => hz 1 (by simp [e]))
  have hne : (FF x).Nonempty := ⟨(i0, s0), mem_FF.2 hq0⟩
  obtain ⟨d, hdk, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ker_ne hT hne)
  rw [LinearMap.mem_ker] at hdk
  set D := EE x d with hD
  -- properties of the direction `D`
  have Doff : ∀ q, q ∉ FF x → D q = 0 := fun q hq => EE_zero d hq
  have Dsum : ∀ s, ∑ i, D (i, s) = 0 := by
    intro s
    by_cases hv : s ∈ VV x
    · have := congrFun hdk (Sum.inl ⟨s, hv⟩)
      exact this
    · refine Finset.sum_eq_zero fun i _ => Doff _ fun h => hv (Finset.mem_image.2 ⟨_, h, rfl⟩)
  have DLL : ∀ l ∈ LL σ x, D l = D (flp l) := by
    intro l hl
    have := congrFun hdk (Sum.inr ⟨l, hl⟩)
    change D l - D (flp l) = 0 at this
    linarith
  have Dlk : ∀ q, lk σ x q → D q = D (flp q) := by
    intro q hq
    by_cases h0 : q.2 q.1 = 0
    · exact DLL q (mem_LL.2 ⟨hq, h0⟩)
    · have h1 : q.2 q.1 = 1 := by
        have := q.2 q.1; revert h0; generalize q.2 q.1 = t; revert t; decide
      have hm : flp q ∈ LL σ x := by
        refine mem_LL.2 ⟨lk_flp hq, ?_⟩
        simp only [flp, fl_self, h1]; rfl
      have := DLL _ hm
      rw [flp_flp] at this
      exact this.symm
  have Dnz : ∃ q, D q ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hd0
    funext p
    have := hc p.1
    rw [hD, EE_apply, dif_pos p.2] at this
    simpa using this
  -- the size of the perturbation
  obtain ⟨δ1, hδ1, hb1⟩ := exists_pos_lb fun q : Ix n => x q.1 q.2
  obtain ⟨δ2, hδ2, hb2⟩ := exists_pos_lb fun p : Ix n × Ix n => |x p.1.1 p.1.2 - x p.2.1 p.2.2|
  set M := ∑ q, |D q| + 1 with hM
  have hMpos : 0 < M := by positivity
  have hDM : ∀ q, |D q| ≤ M := fun q => by
    have := Finset.single_le_sum (f := fun q => |D q|) (fun q _ => abs_nonneg _) (mem_univ q)
    linarith
  set δ := min δ1 δ2 with hδ
  have hδpos : 0 < δ := lt_min hδ1 hδ2
  set ε := δ / (2 * M) with hε
  have hεpos : 0 < ε := by positivity
  have small : ∀ c, |c| ≤ ε → ∀ q, |c * D q| ≤ δ / 2 := by
    intro c hc q
    rw [abs_mul]
    calc |c| * |D q| ≤ ε * M := mul_le_mul hc (hDM q) (abs_nonneg _) hεpos.le
      _ = δ / 2 := by rw [hε]; field_simp
  let Dr : AllocRule n 2 := fun i s => D (i, s)
  have pert : ∀ c, |c| ≤ ε → x + c • Dr ∈ truthfulPolytope σ := by
    intro c hc
    have ev : ∀ i s, (x + c • Dr) i s = x i s + c * D (i, s) := fun i s => rfl
    refine ⟨fun i s => ?_, fun s => ?_, fun i r t t' hσtt => ?_⟩
    · rw [ev]
      by_cases hq : (i, s) ∈ FF x
      · have hpos := (mem_FF.1 hq).1
        have := hb1 (i, s) hpos
        have := small c hc (i, s)
        have := neg_abs_le (c * D (i, s))
        have : δ ≤ δ1 := min_le_left _ _
        simp only at *
        linarith
      · rw [Doff _ hq, mul_zero, add_zero]; exact hT.1 i s
    · simp only [ev, Finset.sum_add_distrib, ← Finset.mul_sum, Dsum, mul_zero, add_zero]
      exact hT.2.1 s
    · rw [ev, ev]
      have hmono := hT.2.2 i r t t' hσtt
      have htt : t ≠ t' := by
        rintro rfl; exact (hσ i r).irrefl t hσtt
      have ht' := rev_of_ne htt
      rcases lt_or_eq_of_le hmono with hlt | heq
      · have := hb2 ((i, join i t r), (i, join i t' r)) (by simp only; rw [abs_pos]; linarith)
        simp only at this
        rw [abs_sub_comm, abs_of_pos (by linarith)] at this
        have : δ ≤ δ2 := min_le_right _ _
        have a1 := small c hc (i, join i t r)
        have a2 := small c hc (i, join i t' r)
        have := le_abs_self (c * D (i, join i t r))
        have := neg_abs_le (c * D (i, join i t' r))
        linarith
      · have hfl : flp (i, join i t r) = (i, join i t' r) := by
          simp only [flp, fl_join, ht']
        suffices hDe : D (i, join i t r) = D (i, join i t' r) by rw [heq, hDe]
        by_cases hq : (i, join i t r) ∈ FF x
        · have hlk : lk σ x (i, join i t r) := by
            refine ⟨mem_FF.1 hq, ?_, ?_⟩
            · left
              simp only [others_join, join_at]
              rw [← ht']; exact hσtt
            · rw [hfl]; exact heq
          rw [Dlk _ hlk, hfl]
        · have hq' : (i, join i t' r) ∉ FF x := by
            intro h; apply hq; rw [mem_FF] at h ⊢
            simp only [fr] at h ⊢; rw [heq]; exact h
          rw [Doff _ hq, Doff _ hq']
  have h1 := pert ε (by rw [abs_of_pos hεpos])
  have h2 := pert (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  rw [neg_smul, ← sub_eq_add_neg] at h2
  have := eq_of_perturb σ hx h1 h2
  obtain ⟨q, hq⟩ := Dnz
  have := congrFun (congrFun this q.1) q.2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Dr] at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hεpos.ne'
  · exact hq h

end InterdepComplexity.P46
end

-- ===== Solutions/P46/Final.lean =====
section
set_option autoImplicit false

open InterdepComplexity InterdepComplexity.P46 in
theorem solution {n k : ℕ} (σ : SignalOrders n k)
    (hσ : ∀ i r, IsStrictOrder (Fin k) (σ i r)) (h : n = 2 ∨ k = 2) :
    HasIntegralVertices (truthfulPolytope σ) := by
  rcases h with rfl | rfl
  · exact two_agents σ
  · exact two_signals σ hσ
end
