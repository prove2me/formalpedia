-- Prove2me | solution 1 for CoRSuccGap.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T15:48:28.958216+00:00
-- url     : https://prove2.me/submissions/fda674c7-7bd7-446d-86c8-4fcf0e2d1bcd

import Mathlib
import Definitions.hex_19.hex_33.Def_CoRSuccGap_TwoWitness
import Definitions.hex_71.hex_ae.Def_CoRSuccGap_ColorDet
import Definitions.hex_09.hex_ef.Def_CoRSuccGap_predict
import Definitions.hex_06.hex_20.Def_CoRSuccGap_Gk
import Definitions.hex_27.hex_e0.Def_CoRSuccGap_refGk

/-!
This file is assembled from the modules
  P2M.CoRSuccGap.Basic
  P2M.CoRSuccGap.Lemma36
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.CoRSuccGap.Basic ====================

section

/-!
# Colour-determined relations: basic facts

Uezato–Nakamura, *An Exponential Succinctness Gap between Three-Variable Logic and the Calculus
of Relations*, arXiv:2609.26778, §3.1–§3.2 (pp. 17–20).

Labels of pairs, tables of colour-determined relations, the consequences of the two-witness
property that the later files use, and the fold of a colour at the hub.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

/-! ### Consequences of the two-witness property -/

section witness

variable {V : Type*} {Λ : Type*}

/-- One witness outside `{u, v}` for every pair of colours. -/
theorem tw_witness {χ : Sym2 V → Λ} (hχ : TwoWitness χ) {u v : V} (huv : u ≠ v) (μ ν : Λ) :
    ∃ z, z ≠ u ∧ z ≠ v ∧ χ s(u, z) = μ ∧ χ s(z, v) = ν := by
  obtain ⟨z₁, _, _, h₁, _⟩ := hχ u v huv μ ν
  exact ⟨z₁, h₁⟩

/-- A witness outside `{u, v}` that also avoids a third vertex `h`. -/
theorem tw_witness_avoid {χ : Sym2 V → Λ} (hχ : TwoWitness χ) {u v : V} (huv : u ≠ v) (h : V)
    (μ ν : Λ) : ∃ z, z ≠ u ∧ z ≠ v ∧ z ≠ h ∧ χ s(u, z) = μ ∧ χ s(z, v) = ν := by
  obtain ⟨z₁, z₂, h12, h₁, h₂⟩ := hχ u v huv μ ν
  by_cases hz : z₁ = h
  · refine ⟨z₂, h₂.1, h₂.2.1, ?_, h₂.2.2⟩
    intro e
    exact h12 (hz.trans e.symm)
  · exact ⟨z₁, h₁.1, h₁.2.1, hz, h₁.2.2⟩

/-- Every colour occurs on an edge at every vertex (when there are two vertices). -/
theorem tw_color {χ : Sym2 V → Λ} (hχ : TwoWitness χ) {u v : V} (huv : u ≠ v) (μ : Λ) :
    ∃ z, z ≠ u ∧ χ s(u, z) = μ := by
  obtain ⟨z, hzu, _, hz, _⟩ := tw_witness hχ huv μ μ
  exact ⟨z, hzu, hz⟩

end witness

/-! ### Labels and tables -/

section labels

variable {V : Type*} {Λ : Type*} [DecidableEq V]

theorem lab_self (χ : Sym2 V → Λ) (u : V) : lab χ u u = none := by
  simp [lab]

theorem lab_of_ne (χ : Sym2 V → Λ) {u v : V} (h : u ≠ v) : lab χ u v = some (χ s(u, v)) := by
  simp [lab, h]

theorem lab_comm (χ : Sym2 V → Λ) (u v : V) : lab χ u v = lab χ v u := by
  by_cases h : u = v
  · rw [h]
  · rw [lab_of_ne χ h, lab_of_ne χ (Ne.symm h), Sym2.eq_swap]

theorem lab_eq_none {χ : Sym2 V → Λ} {u v : V} : lab χ u v = none ↔ u = v := by
  by_cases h : u = v
  · simp [lab, h]
  · simp [lab, h]

theorem lab_eq_some {χ : Sym2 V → Λ} {u v : V} {μ : Λ} :
    lab χ u v = some μ ↔ u ≠ v ∧ χ s(u, v) = μ := by
  by_cases h : u = v
  · simp [lab, h]
  · simp [lab, h]

theorem mem_supp {χ : Sym2 V → Λ} {X : V → V → Prop} {μ : Λ} :
    μ ∈ supp χ X ↔ tab χ X (some μ) := Iff.rfl

/-- The table entry of a colour-determined relation is its value at any pair with that label. -/
theorem tab_iff_of_lab {χ : Sym2 V → Λ} {X : V → V → Prop} (hX : ColorDet χ X) {a b : V}
    {ℓ : Option Λ} (hab : lab χ a b = ℓ) : tab χ X ℓ ↔ X a b := by
  constructor
  · rintro ⟨a', b', h', hx⟩
    exact (hX a' b' a b (h'.trans hab.symm)).mp hx
  · intro hx
    exact ⟨a, b, hab, hx⟩

theorem colorDet_iff_tab {χ : Sym2 V → Λ} {X : V → V → Prop} (hX : ColorDet χ X) (u v : V) :
    X u v ↔ tab χ X (lab χ u v) :=
  (tab_iff_of_lab hX rfl).symm

theorem colorDet_of_table {χ : Sym2 V → Λ} {X : V → V → Prop} (T : Option Λ → Prop)
    (h : ∀ u v, X u v ↔ T (lab χ u v)) : ColorDet χ X := by
  intro u v u' v' hl
  rw [h u v, h u' v', hl]

/-! ### Closure under the pointwise operations and converse -/

theorem colorDet_false (χ : Sym2 V → Λ) : ColorDet χ (fun _ _ => False) :=
  fun _ _ _ _ _ => Iff.rfl

theorem colorDet_true (χ : Sym2 V → Λ) : ColorDet χ (fun _ _ => True) :=
  fun _ _ _ _ _ => Iff.rfl

theorem colorDet_eq (χ : Sym2 V → Λ) : ColorDet χ (fun a b : V => a = b) := by
  intro u v u' v' hl
  show u = v ↔ u' = v'
  rw [← lab_eq_none (χ := χ) (u := u) (v := v), ← lab_eq_none (χ := χ) (u := u') (v := v'), hl]

theorem colorDet_or {χ : Sym2 V → Λ} {X Y : V → V → Prop} (hX : ColorDet χ X)
    (hY : ColorDet χ Y) : ColorDet χ (fun a b => X a b ∨ Y a b) := by
  intro u v u' v' hl
  show X u v ∨ Y u v ↔ X u' v' ∨ Y u' v'
  exact or_congr (hX u v u' v' hl) (hY u v u' v' hl)

theorem colorDet_and {χ : Sym2 V → Λ} {X Y : V → V → Prop} (hX : ColorDet χ X)
    (hY : ColorDet χ Y) : ColorDet χ (fun a b => X a b ∧ Y a b) := by
  intro u v u' v' hl
  show X u v ∧ Y u v ↔ X u' v' ∧ Y u' v'
  exact and_congr (hX u v u' v' hl) (hY u v u' v' hl)

theorem colorDet_not {χ : Sym2 V → Λ} {X : V → V → Prop} (hX : ColorDet χ X) :
    ColorDet χ (fun a b => ¬ X a b) := by
  intro u v u' v' hl
  show ¬ X u v ↔ ¬ X u' v'
  exact not_congr (hX u v u' v' hl)

theorem colorDet_conv {χ : Sym2 V → Λ} {X : V → V → Prop} (hX : ColorDet χ X) :
    ColorDet χ (fun a b => X b a) := by
  intro u v u' v' hl
  show X v u ↔ X v' u'
  exact hX v u v' u' ((lab_comm χ v u).trans (hl.trans (lab_comm χ u' v')))

end labels

/-! ### The fold of a colour at the hub -/

section fold

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- An edge whose colour is not `lam` keeps its colour. -/
theorem fold_of_ne (χ : Sym2 V → Finset (Fin k)) (h : V) (lam : Finset (Fin k)) {e : Sym2 V}
    (he : χ e ≠ lam) : fold χ h lam e = χ e := by
  simp only [fold]
  exact if_neg (fun hc => he hc.2)

/-- The colour of an edge at the hub is never `lam` after the fold of `lam`. -/
theorem fold_hub_ne (χ : Sym2 V → Finset (Fin k)) (h : V) (lam : Finset (Fin k))
    (hc : lamᶜ ≠ lam) (z : V) : fold χ h lam s(h, z) ≠ lam := by
  simp only [fold]
  split_ifs with hcond
  · exact hc
  · intro e
    exact hcond ⟨Sym2.mem_mk_left h z, e⟩

/-- If `lamᶜ = lam` (which happens only for `k = 0`) the fold changes nothing. -/
theorem fold_eq_of_compl_eq (χ : Sym2 V → Finset (Fin k)) (h : V) {lam : Finset (Fin k)}
    (hc : lamᶜ = lam) : fold χ h lam = χ := by
  funext e
  simp only [fold]
  split_ifs with hcond
  · rw [hc]
    exact hcond.2.symm
  · rfl

theorem compl_ne_self (hk : 1 ≤ k) (lam : Finset (Fin k)) : lamᶜ ≠ lam := by
  intro e
  have i : Fin k := ⟨0, hk⟩
  by_cases hi : i ∈ lam
  · have h' : i ∈ lamᶜ := by
      rw [e]
      exact hi
    exact (Finset.mem_compl.mp h') hi
  · have h' : i ∈ lamᶜ := Finset.mem_compl.mpr hi
    rw [e] at h'
    exact hi h'

/-- Every label of the folded colouring is the label of some pair of the original colouring. -/
theorem exists_lab_eq_fold {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ) (h : V)
    (lam : Finset (Fin k)) (u v : V) : ∃ a b, lab χ a b = lab (fold χ h lam) u v := by
  by_cases huv : u = v
  · refine ⟨u, u, ?_⟩
    rw [huv, lab_self, lab_self]
  · obtain ⟨z, hzu, hz⟩ := tw_color hχ huv (fold χ h lam s(u, v))
    refine ⟨u, z, ?_⟩
    rw [lab_of_ne χ (Ne.symm hzu), lab_of_ne _ huv, hz]

/-- The prediction of a colour-determined relation at `(u, v)` is its value at any pair whose
label is the folded label of `(u, v)`. -/
theorem predict_iff {χ : Sym2 V → Finset (Fin k)} {h : V} {lam : Finset (Fin k)}
    {X : V → V → Prop} (hX : ColorDet χ X) {u v a b : V}
    (hab : lab χ a b = lab (fold χ h lam) u v) : predict χ h lam X u v ↔ X a b :=
  tab_iff_of_lab hX hab

theorem predict_self (χ : Sym2 V → Finset (Fin k)) (h : V) (lam : Finset (Fin k))
    (X : V → V → Prop) (u : V) : predict χ h lam X u u ↔ tab χ X none := by
  show tab χ X (lab (fold χ h lam) u u) ↔ _
  rw [lab_self]

theorem predict_of_ne (χ : Sym2 V → Finset (Fin k)) (h : V) (lam : Finset (Fin k))
    (X : V → V → Prop) {u v : V} (huv : u ≠ v) :
    predict χ h lam X u v ↔ tab χ X (some (fold χ h lam s(u, v))) := by
  show tab χ X (lab (fold χ h lam) u v) ↔ _
  rw [lab_of_ne _ huv]

end fold

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.Lemma36 ====================

section

/-!
# Lemma 3.6: the tests for `G_k`

Uezato–Nakamura, arXiv:2609.26778, Lemma 3.6, p. 22. On the reference structure `G_k` holds at a
pair `(u, v)` of distinct vertices exactly when `u` has an edge whose colour is the complement of
the colour of `(u, v)`. After the fold of `λ` the hub has no edge of colour `λ`, so `G_k` fails
at a pair `(ℏ, v)` of colour `λᶜ`.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- The input relations of the reference structure are colour-determined. -/
theorem refGk_colorDet (χ : Sym2 V → Finset (Fin k)) (r : GSym k) : ColorDet χ (refGk χ r) := by
  cases r with
  | P i =>
    refine colorDet_of_table (fun ℓ => ∃ μ, ℓ = some μ ∧ i ∈ μ) ?_
    intro u v
    show (u ≠ v ∧ i ∈ χ s(u, v)) ↔ ∃ μ, lab χ u v = some μ ∧ i ∈ μ
    constructor
    · rintro ⟨huv, hi⟩
      exact ⟨_, lab_of_ne χ huv, hi⟩
    · rintro ⟨μ, hμ, hi⟩
      obtain ⟨huv, e⟩ := lab_eq_some.mp hμ
      exact ⟨huv, by rw [e]; exact hi⟩
  | Q i =>
    refine colorDet_of_table (fun ℓ => ∃ μ, ℓ = some μ ∧ i ∉ μ) ?_
    intro u v
    show (u ≠ v ∧ i ∉ χ s(u, v)) ↔ ∃ μ, lab χ u v = some μ ∧ i ∉ μ
    constructor
    · rintro ⟨huv, hi⟩
      exact ⟨_, lab_of_ne χ huv, hi⟩
    · rintro ⟨μ, hμ, hi⟩
      obtain ⟨huv, e⟩ := lab_eq_some.mp hμ
      exact ⟨huv, by rw [e]; exact hi⟩

omit [DecidableEq V] in
/-- On the reference structure `G_k` holds at every pair of distinct vertices. -/
theorem gk_ref {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ) {x y : V} (hxy : x ≠ y) :
    Gk k (refGk χ) x y := by
  obtain ⟨z, hzx, hz⟩ := tw_color hχ hxy (χ s(x, y))ᶜ
  refine ⟨z, fun i => ?_⟩
  by_cases hi : i ∈ χ s(x, y)
  · refine Or.inl ⟨⟨hxy, hi⟩, ⟨Ne.symm hzx, ?_⟩⟩
    rw [hz]
    exact fun hc => (Finset.mem_compl.mp hc) hi
  · refine Or.inr ⟨⟨hxy, hi⟩, ⟨Ne.symm hzx, ?_⟩⟩
    rw [hz]
    exact Finset.mem_compl.mpr hi

/-- A prediction of `P_i` holds only at distinct vertices whose folded colour contains `i`. -/
theorem predict_P_imp {χ : Sym2 V → Finset (Fin k)} {h : V} {lam : Finset (Fin k)} {i : Fin k}
    {u w : V} (hp : predict χ h lam (refGk χ (GSym.P i)) u w) :
    u ≠ w ∧ i ∈ fold χ h lam s(u, w) := by
  obtain ⟨a, b, hab, hne, hi⟩ := hp
  have huw : u ≠ w := by
    intro e
    rw [e, lab_self, lab_eq_none] at hab
    exact hne hab
  rw [lab_of_ne χ hne, lab_of_ne _ huw] at hab
  exact ⟨huw, by rw [← Option.some.inj hab]; exact hi⟩

/-- A prediction of `Q_i` holds only at distinct vertices whose folded colour omits `i`. -/
theorem predict_Q_imp {χ : Sym2 V → Finset (Fin k)} {h : V} {lam : Finset (Fin k)} {i : Fin k}
    {u w : V} (hp : predict χ h lam (refGk χ (GSym.Q i)) u w) :
    u ≠ w ∧ i ∉ fold χ h lam s(u, w) := by
  obtain ⟨a, b, hab, hne, hi⟩ := hp
  have huw : u ≠ w := by
    intro e
    rw [e, lab_self, lab_eq_none] at hab
    exact hne hab
  rw [lab_of_ne χ hne, lab_of_ne _ huw] at hab
  exact ⟨huw, by rw [← Option.some.inj hab]; exact hi⟩

/-- After the fold of `lam`, `G_k` fails at a pair `(h, v)` of colour `lamᶜ`. -/
theorem gk_fold_not (hk : 1 ≤ k) (χ : Sym2 V → Finset (Fin k)) (h : V) (lam : Finset (Fin k))
    {v : V} (hv : χ s(h, v) = lamᶜ) :
    ¬ Gk k (fun r => predict χ h lam (refGk χ r)) h v := by
  have hc : lamᶜ ≠ lam := compl_ne_self hk lam
  have hfv : fold χ h lam s(h, v) = lamᶜ := by
    rw [fold_of_ne χ h lam (by rw [hv]; exact hc), hv]
  rintro ⟨z, hz⟩
  have key : ∀ i : Fin k, h ≠ z ∧ (i ∈ fold χ h lam s(h, z) ↔ i ∈ lam) := by
    intro i
    rcases hz i with ⟨hP, hQ⟩ | ⟨hQ, hP⟩
    · have h1 := (predict_P_imp hP).2
      have h2 := predict_Q_imp hQ
      rw [hfv] at h1
      exact ⟨h2.1, ⟨fun hmem => absurd hmem h2.2, fun hmem => absurd hmem (Finset.mem_compl.mp h1)⟩⟩
    · have h1 := (predict_Q_imp hQ).2
      have h2 := predict_P_imp hP
      rw [hfv] at h1
      refine ⟨h2.1, ⟨fun _ => ?_, fun _ => h2.2⟩⟩
      by_contra hni
      exact h1 (Finset.mem_compl.mpr hni)
  have hfz : fold χ h lam s(h, z) = lam := Finset.ext fun i => (key i).2
  exact fold_hub_ne χ h lam hc z hfz

/-- **Lemma 3.6** in the form of the platform statement. -/
theorem lemma_3_6_main {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (χ : Sym2 V → Finset (Fin k)) (hχ : TwoWitness χ) (h : V) :
    (∀ (lam : Finset (Fin k)) (v : V), v ≠ h → χ s(h, v) = lamᶜ →
      Gk k (refGk χ) h v ∧ ¬ Gk k (fun r => predict χ h lam (refGk χ r)) h v) ∧
    GkForall k (refGk χ) ∧
    (Nontrivial V → ∀ lam : Finset (Fin k),
      ¬ GkForall k (fun r => predict χ h lam (refGk χ r))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam v hvh hv
    exact ⟨gk_ref hχ (Ne.symm hvh), gk_fold_not hk χ h lam hv⟩
  · intro x y
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (gk_ref hχ hxy)
  · intro hV lam hall
    obtain ⟨v₀, hv₀⟩ := exists_ne h
    obtain ⟨v, hvh, hv⟩ := tw_color hχ (Ne.symm hv₀) lamᶜ
    rcases hall h v with e | hG
    · exact hvh e.symm
    · exact gk_fold_not hk χ h lam hv hG

end CoRSuccGap.Dev

end

-- ==================== the statement ====================

section

open CoRSuccGap

theorem solution {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (χ : Sym2 V → Finset (Fin k)) (hχ : TwoWitness χ) (h : V) :
    (∀ (lam : Finset (Fin k)) (v : V), v ≠ h → χ s(h, v) = lamᶜ →
      Gk k (refGk χ) h v ∧ ¬ Gk k (fun r => predict χ h lam (refGk χ r)) h v) ∧
    GkForall k (refGk χ) ∧
    (Nontrivial V → ∀ lam : Finset (Fin k),
      ¬ GkForall k (fun r => predict χ h lam (refGk χ r))) :=
  CoRSuccGap.Dev.lemma_3_6_main hk χ hχ h

end
