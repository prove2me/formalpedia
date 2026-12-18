-- Prove2me | solution 1 for KidneyCore.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:05:45.633238+00:00
-- url     : https://prove2.me/submissions/d77825e0-00bb-419e-ad91-caa4c71f5b96

import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

set_option linter.unusedSectionVars false

namespace KidneyCore
namespace T1

/-! Part A: exchanges built from 2-cycles of an involution. -/

def twoCycle {W : Type*} {G : CompatibilityGraph W} (u w : W) (hne : u ≠ w)
    (h1 : G.edge u w) (h2 : G.edge w u) : DirectedCycle G where
  length := 2
  length_ge_two := le_refl 2
  length_le_bound := G.cycleBound_ge_two
  vertex := ![u, w]
  vertex_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  compatible := by
    intro i
    fin_cases i
    · simpa [cyclicSucc] using h1
    · simpa [cyclicSucc] using h2

lemma twoCycle_covers {W : Type*} {G : CompatibilityGraph W} (u w : W) (hne : u ≠ w)
    (h1 : G.edge u w) (h2 : G.edge w u) (x : W) :
    (twoCycle u w hne h1 h2).Covers x ↔ x = u ∨ x = w := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left; simpa [twoCycle] using hi.symm
    · right; simpa [twoCycle] using hi.symm
  · rintro (h | h)
    · exact ⟨⟨0, by simp [twoCycle]⟩, by simp [twoCycle, h]⟩
    · exact ⟨⟨1, by simp [twoCycle]⟩, by simp [twoCycle, h]⟩

theorem exists_exchange_of_invol {W : Type*} [Fintype W] [LinearOrder W]
    (G : CompatibilityGraph W) (P : W → Prop) [DecidablePred P] (σ : W → W)
    (hP : ∀ v, P v → P (σ v)) (hinv : ∀ v, P v → σ (σ v) = v)
    (hne : ∀ v, P v → σ v ≠ v) (hedge : ∀ v, P v → G.edge v (σ v)) :
    ∃ Y : Exchange G, ∀ w, Y.Covers w ↔ P w := by
  classical
  let mk : W → Option (DirectedCycle G) := fun v =>
    if h : P v ∧ v < σ v then
      some (twoCycle v (σ v) (ne_of_lt h.2)
        (hedge v h.1) (by have := hedge (σ v) (hP v h.1); rwa [hinv v h.1] at this))
    else none
  have mk_spec : ∀ v c, mk v = some c → P v ∧ v < σ v ∧ ∀ x, c.Covers x ↔ x = v ∨ x = σ v := by
    intro v c hc
    simp only [mk] at hc
    split_ifs at hc with h
    · cases hc
      exact ⟨h.1, h.2, fun x => twoCycle_covers _ _ _ _ _ x⟩
  have mem_iff : ∀ c, c ∈ (Finset.univ.toList).filterMap mk ↔ ∃ v, mk v = some c := by
    intro c; simp
  refine ⟨⟨(Finset.univ.toList).filterMap mk, ?_⟩, ?_⟩
  · intro c₁ h₁ c₂ h₂ hne' x ⟨hx1, hx2⟩
    obtain ⟨v1, hv1⟩ := (mem_iff c₁).1 h₁
    obtain ⟨v2, hv2⟩ := (mem_iff c₂).1 h₂
    obtain ⟨P1, l1, cov1⟩ := mk_spec v1 c₁ hv1
    obtain ⟨P2, l2, cov2⟩ := mk_spec v2 c₂ hv2
    have e1 := (cov1 x).1 hx1
    have e2 := (cov2 x).1 hx2
    have s1 := hinv v1 P1
    have s2 := hinv v2 P2
    have hv : v1 ≠ v2 := by
      rintro rfl; rw [hv1] at hv2; exact hne' (Option.some_injective _ hv2)
    rcases e1 with rfl | rfl <;> rcases e2 with h | h
    · exact hv h
    · rw [h, s2] at l1; exact absurd (l1.trans l2) (lt_irrefl _)
    · rw [← h, s1] at l2; exact absurd (l1.trans l2) (lt_irrefl _)
    · apply hv
      have := congrArg σ h; rwa [s1, s2] at this
  · intro w
    constructor
    · rintro ⟨c, hc, hcov⟩
      obtain ⟨v, hv⟩ := (mem_iff c).1 hc
      obtain ⟨Pv, -, cov⟩ := mk_spec v c hv
      rcases (cov w).1 hcov with rfl | rfl
      · exact Pv
      · exact hP _ Pv
    · intro hw
      rcases lt_or_gt_of_ne (hne w hw).symm with hlt | hlt
      · obtain ⟨c, hc⟩ : ∃ c, mk w = some c := by
          simp only [mk, dif_pos (And.intro hw hlt)]; exact ⟨_, rfl⟩
        exact ⟨c, (mem_iff _).2 ⟨w, hc⟩, ((mk_spec w c hc).2.2 w).2 (Or.inl rfl)⟩
      · have hP' := hP w hw
        have hlt' : σ w < σ (σ w) := by rw [hinv w hw]; exact hlt
        obtain ⟨c, hc⟩ : ∃ c, mk (σ w) = some c := by
          simp only [mk, dif_pos (And.intro hP' hlt')]; exact ⟨_, rfl⟩
        exact ⟨c, (mem_iff _).2 ⟨σ w, hc⟩, ((mk_spec _ c hc).2.2 w).2 (Or.inr (hinv w hw).symm)⟩

/-! Part B: segment matchings on a cycle of length `L`. -/

def adj (L p q : ℕ) : Prop := q = p + 1 ∨ (p + 1 = L ∧ q = 0)

def off (L s p : ℕ) : ℕ := if s ≤ p then p - s else p + L - s
def inSeg (L s ℓ p : ℕ) : Prop := off L s p < ℓ
def partnerOff (o : ℕ) : ℕ := if o % 2 = 0 then o + 1 else o - 1
def posOf (L s o : ℕ) : ℕ := if s + o < L then s + o else s + o - L
def partner (L s p : ℕ) : ℕ := posOf L s (partnerOff (off L s p))

section seg
variable {L s ℓ p : ℕ} (hs : s < L) (hℓ : ℓ % 2 = 0) (hℓL : ℓ < L) (hp : p < L)
include hs hℓ hℓL hp

lemma partner_lt (h : inSeg L s ℓ p) : partner L s p < L := by
  unfold inSeg off at h; unfold partner posOf partnerOff off
  split_ifs at * <;> omega

lemma partner_inSeg (h : inSeg L s ℓ p) : inSeg L s ℓ (partner L s p) := by
  unfold inSeg off at *; unfold partner posOf partnerOff off
  split_ifs at * <;> omega

lemma partner_partner (h : inSeg L s ℓ p) : partner L s (partner L s p) = p := by
  unfold inSeg off at h; unfold partner posOf partnerOff off
  split_ifs at * <;> omega

lemma partner_ne (h : inSeg L s ℓ p) : partner L s p ≠ p := by
  unfold inSeg off at h; unfold partner posOf partnerOff off
  split_ifs at * <;> omega

lemma partner_adj (h : inSeg L s ℓ p) :
    adj L p (partner L s p) ∨ adj L (partner L s p) p := by
  unfold inSeg off at h; unfold adj partner posOf partnerOff off
  split_ifs at * <;> omega

end seg

end T1
end KidneyCore

namespace KidneyCore
namespace T1

abbrev Cm (a : ℕ) := Option (Fin 3) × Fin a

def own (oc : Option (Fin 3)) (p : ℕ) : Fin 3 :=
  match oc with
  | none => if p < 1 then 0 else if p < 2 then 1 else 2
  | some o => if p < 2 then o + 1 else if p < 4 then o + 2 else o

def flipIdx {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val % 2 = 0 ∧ i.val + 1 < n then ⟨i.val + 1, h.2⟩
  else if h' : i.val % 2 = 1 then ⟨i.val - 1, by omega⟩ else i

lemma flipIdx_val {n : ℕ} (i : Fin n) : (flipIdx i).val =
    if i.val % 2 = 0 ∧ i.val + 1 < n then i.val + 1
    else if i.val % 2 = 1 then i.val - 1 else i.val := by
  unfold flipIdx; split_ifs <;> rfl

lemma flipIdx_flipIdx {n : ℕ} (hn : n % 2 = 0) (i : Fin n) : flipIdx (flipIdx i) = i := by
  have := i.isLt
  have h2 := (flipIdx i).isLt
  ext
  rw [flipIdx_val (flipIdx i)]
  rw [flipIdx_val i] at h2 ⊢
  split_ifs at * <;> omega

lemma flipIdx_ne {n : ℕ} (hn : n % 2 = 0) (i : Fin n) : flipIdx i ≠ i := by
  have := i.isLt
  intro h
  have := congrArg Fin.val h
  rw [flipIdx_val] at this
  split_ifs at this <;> omega

section econ
variable {V : Type} [Fintype V] [LinearOrder V] {a L : ℕ} (e : V ≃ Cm a × Fin L)
  (Δ : ℕ) (hΔ : 2 ≤ Δ)

def G : CompatibilityGraph V where
  edge u v := (e u).1 = (e v).1 ∧
    (adj L (e u).2.val (e v).2.val ∨ adj L (e v).2.val (e u).2.val)
  cycleBound := Δ
  cycleBound_ge_two := hΔ

def econ : Economy (Fin 3) V where
  graph := G e Δ hΔ
  owner v := own (e v).1.1 (e v).2.val
  utilityBearing _ := True
  hasRealDonor _ := True

theorem seg_exchange (hL : 0 < L) (seg : Cm a → ℕ × ℕ) (hs : ∀ c, (seg c).1 < L)
    (hℓ : ∀ c, (seg c).2 % 2 = 0) (hℓL : ∀ c, (seg c).2 < L) :
    ∃ Y : Exchange (econ e Δ hΔ).graph, ∀ v,
      Y.Covers v ↔ inSeg L (seg (e v).1).1 (seg (e v).1).2 (e v).2.val := by
  classical
  let σ : V → V := fun v =>
    e.symm ((e v).1, ⟨partner L (seg (e v).1).1 (e v).2.val % L, Nat.mod_lt _ hL⟩)
  have hσ : ∀ v (hv : inSeg L (seg (e v).1).1 (seg (e v).1).2 (e v).2.val),
      e (σ v) = ((e v).1, ⟨partner L (seg (e v).1).1 (e v).2.val,
        partner_lt (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv⟩) := by
    intro v hv
    simp only [σ, Equiv.apply_symm_apply, Prod.mk.injEq, true_and]
    ext; simp only
    exact Nat.mod_eq_of_lt (partner_lt (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv)
  refine exists_exchange_of_invol _ (fun v => inSeg L (seg (e v).1).1 (seg (e v).1).2 (e v).2.val)
    σ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [hσ v hv]
    exact partner_inSeg (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv
  · intro v hv
    apply e.injective
    have h1 := hσ v hv
    have hv' : inSeg L (seg (e (σ v)).1).1 (seg (e (σ v)).1).2 (e (σ v)).2.val := by
      rw [h1]; exact partner_inSeg (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv
    rw [hσ _ hv']
    simp only [h1]
    refine Prod.ext rfl (Fin.ext ?_)
    exact partner_partner (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv
  · intro v hv heq
    have h1 := hσ v hv
    rw [heq] at h1
    have := congrArg (fun z => z.2.val) h1
    simp only at this
    exact partner_ne (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv this.symm
  · intro v hv
    show (e v).1 = (e (σ v)).1 ∧ _
    rw [hσ v hv]
    exact ⟨rfl, partner_adj (hs _) (hℓ _) (hℓL _) (e v).2.isLt hv⟩

/-! Part D: parity of donor-free cycles. -/

lemma cyclicSucc_val {n : ℕ} (h : 0 < n) (i : Fin n) :
    (cyclicSucc h i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  simp only [cyclicSucc]
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cyclicSucc_bij {n : ℕ} (h : 0 < n) : Function.Bijective (cyclicSucc h) := by
  apply Function.Injective.bijective_of_finite
  intro i j hij
  have := congrArg Fin.val hij
  rw [cyclicSucc_val, cyclicSucc_val] at this
  ext; split_ifs at this <;> omega

variable {e Δ hΔ}

lemma adj_of_edge {k : ℕ} (A : Augmentation (D := Fin k) (econ e Δ hΔ)) {u v : V}
    (h : A.graph.edge (Sum.inl u) (Sum.inl v)) :
    (e u).1 = (e v).1 ∧ (adj L (e u).2.val (e v).2.val ∨ adj L (e v).2.val (e u).2.val) :=
  (A.extends_original u v).1 h

theorem cycle_even (hLΔ : Δ < L) {k : ℕ} (A : Augmentation (D := Fin k) (econ e Δ hΔ))
    (γ : DirectedCycle A.graph) (w : Fin γ.length → V)
    (hw : ∀ j, γ.vertex j = Sum.inl (w j)) : γ.length % 2 = 0 := by
  let n := γ.length
  classical
  have hn0 : 0 < n := by have := γ.length_ge_two; omega
  have hnΔ : n ≤ Δ := by
    have := γ.length_le_bound; rw [A.same_bound] at this; exact this
  let P : Fin n → ℕ := fun j => (e (w j)).2.val
  let sc : Fin n → Fin n := cyclicSucc (by omega)
  have hedge : ∀ j, adj L (P j) (P (sc j)) ∨ adj L (P (sc j)) (P j) := by
    intro j
    have := γ.compatible j
    rw [hw, hw] at this
    exact (adj_of_edge A this).2
  let b : Fin n → ℤ := fun j => if adj L (P j) (P (sc j)) then 1 else 0
  have hstep : ∀ j, ((P (sc j) : ℤ) : ZMod L) = (P j : ZMod L) + ((2 * b j - 1 : ℤ) : ZMod L) := by
    intro j
    simp only [b]
    split_ifs with h1
    · rcases h1 with h1 | ⟨h1, h2⟩
      · rw [h1]; push_cast; ring
      · rw [h2]; push_cast
        have : ((P j : ℕ) : ZMod L) + 1 = 0 := by
          have := congrArg (fun z : ℕ => (z : ZMod L)) h1
          simpa using this
        linear_combination -this
    · rcases hedge j with h2 | h2
      · exact absurd h2 h1
      · rcases h2 with h2 | ⟨h2, h3⟩
        · rw [h2]; push_cast; ring
        · rw [h3]; push_cast
          have : ((P (sc j) : ℕ) : ZMod L) + 1 = 0 := by
            have := congrArg (fun z : ℕ => (z : ZMod L)) h2
            simpa using this
          linear_combination this
  have hsum : ((∑ j, (2 * b j - 1) : ℤ) : ZMod L) = 0 := by
    have h1 : ∑ j, ((P (sc j) : ℤ) : ZMod L) = ∑ j, ((P j : ℤ) : ZMod L) :=
      Function.Bijective.sum_comp (cyclicSucc_bij (by omega)) (fun j => ((P j : ℤ) : ZMod L))
    simp only [hstep, Finset.sum_add_distrib] at h1
    push_cast at h1 ⊢
    have := add_eq_left.1 (h1.trans (by simp))
    simpa using this
  set B := ∑ j, b j with hB
  have hz : (∑ j, (2 * b j - 1) : ℤ) = 2 * B - n := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hB]
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => by simp only [b]; split_ifs <;> norm_num)
  have hBn : B ≤ n := by
    have : B ≤ ∑ _j : Fin n, (1 : ℤ) :=
      Finset.sum_le_sum (fun j _ => by simp only [b]; split_ifs <;> norm_num)
    simpa using this
  rw [hz] at hsum
  have hdvd : (L : ℤ) ∣ 2 * B - n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hsum
  have h0 : 2 * B - n = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
  omega


/-! Part E: an untouched component has an uncovered vertex. -/

lemma donorFree_inl {k : ℕ} {A : Augmentation (D := Fin k) (econ e Δ hΔ)}
    (γ : DirectedCycle A.graph) (hγ : ∀ d, ¬γ.Covers (Sum.inr d)) :
    ∃ w : Fin γ.length → V, ∀ j, γ.vertex j = Sum.inl (w j) := by
  have : ∀ j, ∃ w, γ.vertex j = Sum.inl w := by
    intro j
    rcases h : γ.vertex j with w | d
    · exact ⟨w, rfl⟩
    · exact absurd ⟨j, h⟩ (hγ d)
  choose w hw using this
  exact ⟨w, hw⟩

lemma cycle_comp {k : ℕ} (A : Augmentation (D := Fin k) (econ e Δ hΔ))
    (γ : DirectedCycle A.graph) (w : Fin γ.length → V)
    (hw : ∀ j, γ.vertex j = Sum.inl (w j)) (j j' : Fin γ.length) :
    (e (w j)).1 = (e (w j')).1 := by
  have hn0 : 0 < γ.length := by have := γ.length_ge_two; omega
  have key : ∀ t (ht : t < γ.length), (e (w ⟨t, ht⟩)).1 = (e (w ⟨0, hn0⟩)).1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      have := γ.compatible ⟨t, by omega⟩
      rw [hw, hw] at this
      have hs : cyclicSucc (by omega) (⟨t, by omega⟩ : Fin γ.length) = ⟨t + 1, ht⟩ := by
        ext; rw [cyclicSucc_val]; split_ifs <;> simp_all <;> omega
      rw [hs] at this
      exact ((adj_of_edge A this).1).symm
  rw [key j.val j.isLt, key j'.val j'.isLt]

theorem exists_uncovered (hLodd : L % 2 = 1) (hLΔ : Δ < L) {k : ℕ}
    (A : Augmentation (D := Fin k) (econ e Δ hΔ)) (X : Exchange A.graph) (c : Cm a)
    (hc : ∀ v, (e v).1 = c → ∀ γ ∈ X.cycles, γ.Covers (Sum.inl v) → ∀ d, ¬γ.Covers (Sum.inr d)) :
    ∃ v, (e v).1 = c ∧ ¬X.Covers (Sum.inl v) := by
  classical
  by_contra hcon
  push_neg at hcon
  let Rel : V → V → Prop := fun v v' => ∃ γ ∈ X.cycles, ∃ i : Fin γ.length,
    γ.vertex i = Sum.inl v ∧ γ.vertex (flipIdx i) = Sum.inl v'
  -- data of a cycle through a vertex of `c`
  have hdata : ∀ v, (e v).1 = c → ∀ γ ∈ X.cycles, γ.Covers (Sum.inl v) →
      ∃ w : Fin γ.length → V, (∀ j, γ.vertex j = Sum.inl (w j)) ∧ γ.length % 2 = 0 ∧
        ∀ j, (e (w j)).1 = c := by
    intro v hv γ hγ hcov
    obtain ⟨w, hw⟩ := donorFree_inl γ (hc v hv γ hγ hcov)
    refine ⟨w, hw, cycle_even hLΔ A γ w hw, fun j => ?_⟩
    obtain ⟨i, hi⟩ := hcov
    rw [hw] at hi
    rw [cycle_comp A γ w hw j i, Sum.inl_injective hi, hv]
  have hex : ∀ v, (e v).1 = c → ∃ v', (e v').1 = c ∧ Rel v v' := by
    intro v hv
    obtain ⟨γ, hγ, i, hi⟩ := hcon v hv
    obtain ⟨w, hw, -, hcw⟩ := hdata v hv γ hγ ⟨i, hi⟩
    exact ⟨w (flipIdx i), hcw _, γ, hγ, i, hi, hw _⟩
  have hfun : ∀ v v1 v2, Rel v v1 → Rel v v2 → v1 = v2 := by
    rintro v v1 v2 ⟨γ1, h1, i1, a1, b1⟩ ⟨γ2, h2, i2, a2, b2⟩
    by_cases hγ : γ1 = γ2
    · subst hγ
      have : i1 = i2 := γ1.vertex_injective (a1.trans a2.symm)
      subst this
      exact Sum.inl_injective (b1.symm.trans b2)
    · exact absurd ⟨⟨i1, a1⟩, ⟨i2, a2⟩⟩ (X.vertex_disjoint γ1 h1 γ2 h2 hγ (Sum.inl v))
  have hsymm : ∀ v v', (e v).1 = c → Rel v v' → Rel v' v := by
    rintro v v' hv ⟨γ, hγ, i, a1, b1⟩
    obtain ⟨w, hw, hev, -⟩ := hdata v hv γ hγ ⟨i, a1⟩
    exact ⟨γ, hγ, flipIdx i, b1, by rw [flipIdx_flipIdx hev]; exact a1⟩
  have hirr : ∀ v v', (e v).1 = c → Rel v v' → v ≠ v' := by
    rintro v v' hv ⟨γ, hγ, i, a1, b1⟩ heq
    obtain ⟨w, hw, hev, -⟩ := hdata v hv γ hγ ⟨i, a1⟩
    subst heq
    exact flipIdx_ne hev i (γ.vertex_injective (b1.trans a1.symm))
  have hmem : ∀ p : Fin L, (e (e.symm (c, p))).1 = c := by intro p; simp
  let g : Fin L → Fin L := fun p => (e (Classical.choose (hex _ (hmem p)))).2
  have hg_spec : ∀ p, e.symm (c, g p) = Classical.choose (hex _ (hmem p)) := by
    intro p
    apply e.injective
    simp only [Equiv.apply_symm_apply, g]
    exact Prod.ext (Classical.choose_spec (hex _ (hmem p))).1.symm rfl
  have hRel : ∀ p, Rel (e.symm (c, p)) (e.symm (c, g p)) := by
    intro p; rw [hg_spec]; exact (Classical.choose_spec (hex _ (hmem p))).2
  have hgg : ∀ p, g (g p) = p := by
    intro p
    have h1 := hRel (g p)
    have h2 := hsymm _ _ (hmem p) (hRel p)
    have := hfun _ _ _ h1 h2
    have := congrArg (fun v => (e v).2) this
    simpa using this
  have hgne : ∀ p, g p ≠ p := by
    intro p hp
    have := hirr _ _ (hmem p) (hRel p)
    rw [hp] at this
    exact this rfl
  have hsum : ∑ _p : Fin L, (1 : ZMod 2) = 0 :=
    Finset.sum_ninvolution g (fun _ => by decide) (fun p _ => hgne p)
      (fun _ => Finset.mem_univ _) hgg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rw [ZMod.natCast_eq_zero_iff] at hsum
  omega

/-! Part F: counting touched components. -/

def Touched {k : ℕ} {A : Augmentation (D := Fin k) (econ e Δ hΔ)} (X : Exchange A.graph)
    (c : Cm a) : Prop :=
  ∃ v, (e v).1 = c ∧ ∃ γ ∈ X.cycles, γ.Covers (Sum.inl v) ∧ ∃ d, γ.Covers (Sum.inr d)

theorem touched_card (c0 : Cm a) {k : ℕ} (A : Augmentation (D := Fin k) (econ e Δ hΔ))
    (X : Exchange A.graph) [DecidablePred (Touched X)] :
    (Finset.univ.filter (Touched X)).card ≤ k * Δ := by
  classical
  let T : Fin k → Finset (Cm a) := fun d => Finset.univ.filter (fun c =>
    ∃ v, (e v).1 = c ∧ ∃ γ ∈ X.cycles, γ.Covers (Sum.inl v) ∧ γ.Covers (Sum.inr d))
  have hsub : Finset.univ.filter (Touched X) ⊆ Finset.univ.biUnion T := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Touched] at hc
    obtain ⟨v, hv, γ, hγ, h1, d, h2⟩ := hc
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Finset.mem_filter]
    exact ⟨d, v, hv, γ, hγ, h1, h2⟩
  have hT : ∀ d, (T d).card ≤ Δ := by
    intro d
    by_cases h : ∃ γ ∈ X.cycles, γ.Covers (Sum.inr d)
    · obtain ⟨γ0, hγ0, hcov0⟩ := h
      let f : V ⊕ Fin k → Cm a := Sum.elim (fun v => (e v).1) (fun _ => c0)
      have : T d ⊆ Finset.univ.image (fun j : Fin γ0.length => f (γ0.vertex j)) := by
        intro c hc
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨v, hv, γ, hγ, h1, h2⟩ := hc
        have : γ = γ0 := by
          by_contra hne
          exact X.vertex_disjoint γ hγ γ0 hγ0 hne (Sum.inr d) ⟨h2, hcov0⟩
        subst this
        obtain ⟨j, hj⟩ := h1
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨j, by rw [hj]; simp [f, hv]⟩
      calc (T d).card ≤ _ := Finset.card_le_card this
        _ ≤ (Finset.univ : Finset (Fin γ0.length)).card := Finset.card_image_le
        _ = γ0.length := by simp
        _ ≤ Δ := by have := γ0.length_le_bound; rw [A.same_bound] at this; exact this
    · have : T d = ∅ := by
        ext c
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨v, -, γ, hγ, -, h2⟩
        exact h ⟨γ, hγ, h2⟩
      rw [this]; simp
  calc (Finset.univ.filter (Touched X)).card ≤ (Finset.univ.biUnion T).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ d, (T d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d : Fin k, Δ := Finset.sum_le_sum (fun d _ => hT d)
    _ = k * Δ := by simp

open Classical in
theorem uncovered_lower (hLodd : L % 2 = 1) (hLΔ : Δ < L) (c0 : Cm a) {k : ℕ}
    (A : Augmentation (D := Fin k) (econ e Δ hΔ)) (X : Exchange A.graph) :
    4 * a ≤ (Finset.univ.filter (fun v => ¬X.Covers (Sum.inl v))).card + k * Δ := by
  classical
  have h1 := touched_card c0 A X
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cm a)))
    (Touched X)
  have hcard : (Finset.univ : Finset (Cm a)).card = 4 * a := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_option]
  have hU : Finset.univ.filter (fun c => ¬Touched X c) ⊆
      (Finset.univ.filter (fun v => ¬X.Covers (Sum.inl v))).image (fun v => (e v).1) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨v, hv, hnc⟩ := exists_uncovered hLodd hLΔ A X c (by
      intro v hv γ hγ hcov d hd
      exact hc ⟨v, hv, γ, hγ, hcov, d, hd⟩)
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, hnc, hv⟩
  have h2 := (Finset.card_le_card hU).trans Finset.card_image_le
  omega

end econ

end T1
end KidneyCore

namespace KidneyCore
namespace T1

/-! Part G: local segment facts. -/

def segS (L : ℕ) (i : Fin 3) : Option (Fin 3) → ℕ × ℕ
  | none => if i = 2 then (2, L - 3) else (0, 0)
  | some o => if i = o + 1 then (0, 2) else if i = o + 2 then (2, 2) else (4, L - 5)

def uposS (L : ℕ) (i : Fin 3) : Option (Fin 3) → ℕ
  | none => if i = 0 then 0 else if i = 1 then 1 else L - 1
  | some _ => L - 1

lemma segS_valid {L : ℕ} (hL5 : 7 ≤ L) (hodd : L % 2 = 1) (i : Fin 3) (oc : Option (Fin 3)) :
    (segS L i oc).1 < L ∧ (segS L i oc).2 % 2 = 0 ∧ (segS L i oc).2 < L := by
  rcases oc with _ | o <;> simp only [segS] <;> split_ifs <;> simp <;> omega

lemma single_local {L : ℕ} (hL5 : 7 ≤ L) (hodd : L % 2 = 1) (i : Fin 3) (oc : Option (Fin 3))
    (p : ℕ) (hp : p < L) :
    (inSeg L (segS L i oc).1 (segS L i oc).2 p → own oc p = i) ∧
    (own oc p = i → ¬inSeg L (segS L i oc).1 (segS L i oc).2 p →
      p = uposS L i oc ∧ (oc = none ∨ oc = some i)) := by
  fin_cases i <;> rcases oc with _ | o
  all_goals try fin_cases o
  all_goals simp only [segS, uposS, own, inSeg, off]
  all_goals simp
  all_goals split_ifs <;> omega


def segP (L : ℕ) (h : Fin 3) (fl : Bool) : Option (Fin 3) → ℕ × ℕ
  | none => if h = 2 then (0, 2) else if h = 0 then (1, L - 1) else (2, L - 1)
  | some o => if h = o then (0, 4) else if h = o + 1 then (if fl then (2, L - 3) else (3, L - 3))
      else (if fl then (5, L - 3) else (4, L - 3))

def uposP (L : ℕ) (h : Fin 3) (fl : Bool) : Option (Fin 3) → ℕ
  | none => 0
  | some o => if h = o + 1 then (if fl then L - 1 else 2) else (if fl then 4 else 1)

def other (h o : Fin 3) : Fin 3 := if h = o + 1 then o + 2 else o + 1

lemma segP_valid {L : ℕ} (hL5 : 7 ≤ L) (hodd : L % 2 = 1) (h : Fin 3) (fl : Bool)
    (oc : Option (Fin 3)) :
    (segP L h fl oc).1 < L ∧ (segP L h fl oc).2 % 2 = 0 ∧ (segP L h fl oc).2 < L := by
  fin_cases h <;> rcases oc with _ | o
  all_goals try fin_cases o
  all_goals cases fl
  all_goals simp [segP]
  all_goals try omega

lemma pair_local {L : ℕ} (hL5 : 7 ≤ L) (hodd : L % 2 = 1) (h : Fin 3) (fl : Bool)
    (oc : Option (Fin 3)) (p : ℕ) (hp : p < L) :
    (inSeg L (segP L h fl oc).1 (segP L h fl oc).2 p → own oc p ≠ h) ∧
    (own oc p ≠ h → ¬inSeg L (segP L h fl oc).1 (segP L h fl oc).2 p →
      ∃ o, oc = some o ∧ o ≠ h ∧ p = uposP L h fl oc ∧
        own oc p = (if fl then o else other h o)) := by
  fin_cases h <;> rcases oc with _ | o
  all_goals try fin_cases o
  all_goals cases fl
  all_goals simp only [segP, uposP, own, inSeg, off, other]
  all_goals simp
  all_goals split_ifs <;> omega

/-! Part H: utilities and coalition blocks. -/

section main
variable {V : Type} [Fintype V] [LinearOrder V] {a L : ℕ} {e : V ≃ Cm a × Fin L}
  {Δ : ℕ} {hΔ : 2 ≤ Δ}

omit [Fintype V] in
@[simp] lemma econ_ub (v : V) : (econ e Δ hΔ).utilityBearing v ↔ True := Iff.rfl

open Classical in
lemma aug_add {k : ℕ} (A : Augmentation (D := Fin k) (econ e Δ hΔ)) (X : Exchange A.graph)
    (i : Fin 3) :
    augmentedUtility (econ e Δ hΔ) A X i +
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i ∧ ¬X.Covers (Sum.inl v))).card =
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i)).card := by
  unfold augmentedUtility
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i)) (fun v => X.Covers (Sum.inl v))
  rw [Finset.filter_filter, Finset.filter_filter] at this
  rw [← this]
  congr 2
  ext v; simp only [econ_ub, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
lemma org_add (Y : Exchange (econ e Δ hΔ).graph) (i : Fin 3) :
    organizationUtility (econ e Δ hΔ) Y i +
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i ∧ ¬Y.Covers v)).card =
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i)).card := by
  unfold organizationUtility
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i)) (fun v => Y.Covers v)
  rw [Finset.filter_filter, Finset.filter_filter] at this
  rw [← this]
  congr 2
  ext v; simp only [econ_ub, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
theorem single_block (hL7 : 7 ≤ L) (hodd : L % 2 = 1) {k : ℕ}
    (A : Augmentation (D := Fin k) (econ e Δ hΔ)) (X : Exchange A.graph) (i : Fin 3)
    (hu : 2 * a <
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i ∧ ¬X.Covers (Sum.inl v))).card) :
    BlocksAugmented (econ e Δ hΔ) A {i} X := by
  have hL0 : 0 < L := by omega
  obtain ⟨Y, hY⟩ := seg_exchange e Δ hΔ hL0 (fun c => segS L i c.1)
    (fun c => (segS_valid hL7 hodd i c.1).1) (fun c => (segS_valid hL7 hodd i c.1).2.1)
    (fun c => (segS_valid hL7 hodd i c.1).2.2)
  refine ⟨⟨i, rfl⟩, Y, ?_, ?_⟩
  · intro v hv
    have := (single_local hL7 hodd i (e v).1.1 (e v).2.val (e v).2.isLt).1 ((hY v).1 hv)
    exact this
  · intro j hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    have h1 := aug_add A X j
    have h2 := org_add Y j
    have hy : (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = j ∧ ¬Y.Covers v)).card
        ≤ 2 * a := by
      have ht : (({none, some j} : Finset (Option (Fin 3))) ×ˢ
          (Finset.univ : Finset (Fin a))).card = 2 * a := by
        rw [Finset.card_product, Finset.card_pair (by simp)]; simp
      rw [← ht]
      apply Finset.card_le_card_of_injOn (fun v => (e v).1)
      · intro v hv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
        have hn : ¬inSeg L (segS L j (e v).1.1).1 (segS L j (e v).1.1).2 (e v).2.val :=
          fun h => hv.2 ((hY v).2 h)
        have := (single_local hL7 hodd j (e v).1.1 (e v).2.val (e v).2.isLt).2 hv.1 hn
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_univ, Set.mem_univ, and_true]
        exact this.2
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv1 hv2
        have hp : ∀ v, (econ e Δ hΔ).owner v = j ∧ ¬Y.Covers v →
            (e v).2.val = uposS L j (e v).1.1 := by
          intro v hv
          have hn : ¬inSeg L (segS L j (e v).1.1).1 (segS L j (e v).1.1).2 (e v).2.val :=
            fun h => hv.2 ((hY v).2 h)
          exact ((single_local hL7 hodd j (e v).1.1 (e v).2.val (e v).2.isLt).2 hv.1 hn).1
        apply e.injective
        refine Prod.ext heq (Fin.ext ?_)
        rw [hp v1 hv1, hp v2 hv2]
        simp only at heq
        rw [heq]
    omega

def iota (i : Fin 3) (c : Cm a) : ℕ := c.2.val + (if c.1 = some i then 0 else a)

def flagFn (i : Fin 3) (x : ℕ) (c : Cm a) : Bool :=
  match c.1 with
  | none => true
  | some o => decide ((iota i c < x) ↔ o = i)

lemma fin3_aux (i i' h : Fin 3) (hii' : i ≠ i') (hih : i ≠ h) (hi'h : i' ≠ h) :
    (∀ j, j ≠ h → j = i ∨ j = i') ∧
    (∀ o, o ≠ h → o ≠ i → o = i') ∧
    (∀ (P : Bool) o, o ≠ h →
      (((if decide ((P = true) ↔ o = i) then o else other h o) = i) ↔ P = true)) ∧
    (∀ (P : Bool) o, o ≠ h →
      (((if decide ((P = true) ↔ o = i) then o else other h o) = i') ↔ P = false)) := by
  revert i i' h; decide

open Classical in
theorem pair_block (hL7 : 7 ≤ L) (hodd : L % 2 = 1) {k : ℕ}
    (A : Augmentation (D := Fin k) (econ e Δ hΔ)) (X : Exchange A.graph) (i i' h : Fin 3)
    (hii' : i ≠ i') (hih : i ≠ h) (hi'h : i' ≠ h) (x : ℕ) (hx : x ≤ 2 * a)
    (hu1 : x <
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i ∧ ¬X.Covers (Sum.inl v))).card)
    (hu2 : 2 * a - x <
      (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i' ∧ ¬X.Covers (Sum.inl v))).card) :
    BlocksAugmented (econ e Δ hΔ) A {j | j ≠ h} X := by
  have hL0 : 0 < L := by omega
  obtain ⟨F1, F2, F3, F4⟩ := fin3_aux i i' h hii' hih hi'h
  let seg : Cm a → ℕ × ℕ := fun c => segP L h (flagFn i x c) c.1
  obtain ⟨Y, hY⟩ := seg_exchange e Δ hΔ hL0 seg
    (fun c => (segP_valid hL7 hodd h _ c.1).1) (fun c => (segP_valid hL7 hodd h _ c.1).2.1)
    (fun c => (segP_valid hL7 hodd h _ c.1).2.2)
  -- the uncovered vertices of S
  have hunc : ∀ v, (econ e Δ hΔ).owner v ≠ h → ¬Y.Covers v →
      ∃ o, (e v).1.1 = some o ∧ o ≠ h ∧ (e v).2.val = uposP L h (flagFn i x (e v).1) (e v).1.1 ∧
        (econ e Δ hΔ).owner v =
          (if flagFn i x (e v).1 then o else other h o) := by
    intro v hv hnc
    have hn : ¬inSeg L (seg (e v).1).1 (seg (e v).1).2 (e v).2.val := fun h' => hnc ((hY v).2 h')
    exact (pair_local hL7 hodd h (flagFn i x (e v).1) (e v).1.1 (e v).2.val (e v).2.isLt).2 hv hn
  have hflag : ∀ (c : Cm a) o, c.1 = some o →
      flagFn i x c = decide ((decide (iota i c < x) = true) ↔ o = i) := by
    intro c o hc
    simp only [flagFn, hc, decide_eq_true_eq]
  -- injectivity of iota on flexible components
  have hinj : ∀ (c1 c2 : Cm a) o1 o2, c1.1 = some o1 → c2.1 = some o2 → o1 ≠ h → o2 ≠ h →
      iota i c1 = iota i c2 → c1 = c2 := by
    intro c1 c2 o1 o2 h1 h2 n1 n2 heq
    have r1 := c1.2.isLt
    have r2 := c2.2.isLt
    simp only [iota, h1, h2, Option.some.injEq] at heq
    by_cases e1 : o1 = i <;> by_cases e2 : o2 = i
    · simp only [e1, e2, if_true] at heq
      exact Prod.ext (by rw [h1, h2, e1, e2]) (Fin.ext (by omega))
    · simp only [e1, e2, if_true, if_false] at heq; omega
    · simp only [e1, e2, if_true, if_false] at heq; omega
    · simp only [e1, e2, if_false] at heq
      exact Prod.ext (by rw [h1, h2, F2 o1 n1 e1, F2 o2 n2 e2]) (Fin.ext (by omega))
  have hpos : ∀ v1 v2, (e v1).1 = (e v2).1 →
      (e v1).2.val = uposP L h (flagFn i x (e v1).1) (e v1).1.1 →
      (e v2).2.val = uposP L h (flagFn i x (e v2).1) (e v2).1.1 → v1 = v2 := by
    intro v1 v2 hc p1 p2
    apply e.injective
    refine Prod.ext hc (Fin.ext ?_)
    rw [p1, p2, hc]
  refine ⟨⟨i, hih⟩, Y, ?_, ?_⟩
  · intro v hv
    exact (pair_local hL7 hodd h (flagFn i x (e v).1) (e v).1.1 (e v).2.val (e v).2.isLt).1
      ((hY v).1 hv)
  · intro j hj
    have h1 := aug_add A X j
    have h2 := org_add Y j
    rcases F1 j hj with rfl | rfl
    · -- org i : at most `x` uncovered
      have hy : (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = j ∧ ¬Y.Covers v)).card
          ≤ x := by
        rw [← Finset.card_range x]
        apply Finset.card_le_card_of_injOn (fun v => iota j (e v).1)
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
          obtain ⟨o, ho, hoh, -, how⟩ := hunc v (by rw [hv.1]; exact hih) hv.2
          rw [hflag _ o ho, hv.1] at how
          have := (F3 (decide (iota j (e v).1 < x)) o hoh).1 how.symm
          simp only [Finset.coe_range, Set.mem_Iio]
          simpa using this
        · intro v1 hv1 v2 hv2 heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv1 hv2
          obtain ⟨o1, ho1, n1, p1, -⟩ := hunc v1 (by rw [hv1.1]; exact hih) hv1.2
          obtain ⟨o2, ho2, n2, p2, -⟩ := hunc v2 (by rw [hv2.1]; exact hih) hv2.2
          exact hpos v1 v2 (hinj _ _ o1 o2 ho1 ho2 n1 n2 heq) p1 p2
      omega
    · -- org i' : at most `2a - x` uncovered
      have hy : (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = j ∧ ¬Y.Covers v)).card
          ≤ 2 * a - x := by
        rw [← Finset.card_range (2 * a - x)]
        apply Finset.card_le_card_of_injOn (fun v => iota i (e v).1 - x)
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
          obtain ⟨o, ho, hoh, -, how⟩ := hunc v (by rw [hv.1]; exact hi'h) hv.2
          rw [hflag _ o ho, hv.1] at how
          have := (F4 (decide (iota i (e v).1 < x)) o hoh).1 how.symm
          have hlt : iota i (e v).1 < 2 * a := by
            have := (e v).1.2.isLt
            simp only [iota]; split_ifs <;> omega
          simp only [Finset.coe_range, Set.mem_Iio]
          simp at this
          omega
        · intro v1 hv1 v2 hv2 heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv1 hv2
          obtain ⟨o1, ho1, n1, p1, w1⟩ := hunc v1 (by rw [hv1.1]; exact hi'h) hv1.2
          obtain ⟨o2, ho2, n2, p2, w2⟩ := hunc v2 (by rw [hv2.1]; exact hi'h) hv2.2
          rw [hflag _ o1 ho1, hv1.1] at w1
          rw [hflag _ o2 ho2, hv2.1] at w2
          have g1 := (F4 _ o1 n1).1 w1.symm
          have g2 := (F4 _ o2 n2).1 w2.symm
          simp at g1 g2
          simp only at heq
          exact hpos v1 v2 (hinj _ _ o1 o2 ho1 ho2 n1 n2 (by omega)) p1 p2
      omega

open Classical in
theorem blocks (hL7 : 7 ≤ L) (hodd : L % 2 = 1) (hLΔ : Δ < L) (ha : 0 < a) {k : ℕ}
    (hk : k * Δ + 2 ≤ a) (A : Augmentation (D := Fin k) (econ e Δ hΔ)) (X : Exchange A.graph) :
    ∃ S, BlocksAugmented (econ e Δ hΔ) A S X := by
  let u : Fin 3 → ℕ := fun i =>
    (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i ∧ ¬X.Covers (Sum.inl v))).card
  have hlow := uncovered_lower hodd hLΔ ((none, ⟨0, ha⟩) : Cm a) A X
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun v => ¬X.Covers (Sum.inl v)))
    (t := (Finset.univ : Finset (Fin 3))) (f := (econ e Δ hΔ).owner)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hsum : (Finset.univ.filter (fun v => ¬X.Covers (Sum.inl v))).card = u 0 + u 1 + u 2 := by
    rw [hfib, Fin.sum_univ_three]
    simp only [u, Finset.filter_filter]
    have hc : ∀ i : Fin 3,
        (Finset.univ.filter (fun v => ¬X.Covers (Sum.inl v) ∧ (econ e Δ hΔ).owner v = i)).card =
        (Finset.univ.filter (fun v => (econ e Δ hΔ).owner v = i ∧ ¬X.Covers (Sum.inl v))).card :=
      fun i => by congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hc, hc, hc]
  by_cases hs : ∃ i, 2 * a < u i
  · obtain ⟨i, hi⟩ := hs
    exact ⟨{i}, single_block hL7 hodd A X i hi⟩
  · push_neg at hs
    have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
    have key : ∀ i i' h : Fin 3, i ≠ i' → i ≠ h → i' ≠ h → 2 * a + 2 ≤ u i + u i' →
        ∃ S, BlocksAugmented (econ e Δ hΔ) A S X := by
      intro i i' h a1 a2 a3 hp
      have hi := hs i
      have hi' := hs i'
      exact ⟨_, pair_block hL7 hodd A X i i' h a1 a2 a3 (u i - 1) (by omega)
        (by show u i - 1 < u i; omega) (by show 2 * a - (u i - 1) < u i'; omega)⟩
    by_cases c1 : 2 * a + 2 ≤ u 0 + u 1
    · exact key 0 1 2 (by decide) (by decide) (by decide) c1
    by_cases c2 : 2 * a + 2 ≤ u 1 + u 2
    · exact key 1 2 0 (by decide) (by decide) (by decide) c2
    by_cases c3 : 2 * a + 2 ≤ u 0 + u 2
    · exact key 0 2 1 (by decide) (by decide) (by decide) c3
    omega

end main

/-- Theorem 1 with an explicit construction. -/
theorem main : ∀ Δ : ℕ, 2 ≤ Δ → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
        ∃ E : Economy (Fin 3) (Fin m), E.WellFormed ∧ E.graph.cycleBound = Δ ∧
          ¬ HasSupplementedCoreAtMost E (linearDonorBudget C m) := by
  intro Δ hΔ
  set L := 2 * Δ + 3 with hL
  refine ⟨1 / (8 * Δ * L), by positivity, fun N => ?_⟩
  set a := N + 8 with ha
  have hcard : Fintype.card (Cm a × Fin L) = 4 * a * L := by
    simp [Fintype.card_prod, Fintype.card_option]
  let e : Fin (4 * a * L) ≃ Cm a × Fin L := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨4 * a * L, ?_, econ e Δ hΔ, ?_, rfl, ?_⟩
  · have : 1 ≤ L := by omega
    nlinarith
  · refine ⟨fun v h => trivial, fun u v _ h => absurd trivial h, fun u v h => absurd trivial h⟩
  · rintro ⟨k, hk, A, X, hX⟩
    apply hX
    have hk' : k * Δ + 2 ≤ a := by
      unfold linearDonorBudget at hk
      have h1 := (Int.le_toNat (Int.floor_nonneg.2 (by positivity))).1 hk
      have h2 : (k : ℝ) ≤ (1 / (8 * Δ * L) : ℝ) * ((4 * a * L : ℕ) : ℝ) := by
        have h3 := Int.floor_le ((1 / (8 * Δ * L) : ℝ) * ((4 * a * L : ℕ) : ℝ))
        have h4 : ((k : ℤ) : ℝ) ≤ _ := Int.cast_le.2 h1
        push_cast at h3 h4 ⊢
        linarith
      have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
      have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have h3 : (k : ℝ) * (2 * Δ) ≤ a := by
        have : (1 / (8 * Δ * L) : ℝ) * ((4 * a * L : ℕ) : ℝ) = a / (2 * Δ) := by
          push_cast; field_simp; ring
        rw [this, le_div_iff₀ (by positivity)] at h2
        exact h2
      have h4 : k * (2 * Δ) ≤ a := by exact_mod_cast h3
      have : 8 ≤ a := by omega
      nlinarith
    exact blocks (by omega) (by omega) (by omega) (by omega) hk' A X

end T1
end KidneyCore

open KidneyCore in
theorem solution :
    ∀ Δ : ℕ, 2 ≤ Δ → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
        ∃ E : Economy (Fin 3) (Fin m), E.WellFormed ∧ E.graph.cycleBound = Δ ∧
          ¬ HasSupplementedCoreAtMost E (linearDonorBudget C m) :=
  KidneyCore.T1.main

