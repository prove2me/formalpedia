-- Prove2me | solution 1 for CoRSuccGap.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T15:48:26.517322+00:00
-- url     : https://prove2.me/submissions/8d928964-92b9-4a0d-9b7d-f7d6fbb1300b

import Mathlib
import Definitions.hex_19.hex_33.Def_CoRSuccGap_TwoWitness
import Definitions.hex_71.hex_ae.Def_CoRSuccGap_ColorDet
import Definitions.hex_09.hex_ef.Def_CoRSuccGap_predict
import Definitions.hex_28.hex_91.Def_CoRSuccGap_Circuit

/-!
This file is assembled from the modules
  P2M.CoRSuccGap.Basic
  P2M.CoRSuccGap.Lemma32
  P2M.CoRSuccGap.Prop33
  P2M.CoRSuccGap.GateVal
  P2M.CoRSuccGap.Lemma34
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

-- ==================== P2M.CoRSuccGap.Lemma32 ====================

section

/-!
# Lemma 3.2: closure of colour-determined relations and the colour table (CT)

Uezato–Nakamura, arXiv:2609.26778, Lemma 3.2, p. 19.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

variable {V : Type*} {Λ : Type*} [DecidableEq V]

/-- The colour table (CT) of a composition at an off-diagonal pair. -/
theorem comp_offdiag {χ : Sym2 V → Λ} (hχ : TwoWitness χ) {X Y : V → V → Prop}
    (hX : ColorDet χ X) (hY : ColorDet χ Y) {u v : V} (huv : u ≠ v) :
    (∃ c, X u c ∧ Y c v) ↔
      (tab χ X none ∧ tab χ Y (some (χ s(u, v)))) ∨
        (tab χ X (some (χ s(u, v))) ∧ tab χ Y none) ∨
          ((supp χ X).Nonempty ∧ (supp χ Y).Nonempty) := by
  constructor
  · rintro ⟨c, hx, hy⟩
    by_cases hcu : c = u
    · rw [hcu] at hx hy
      exact Or.inl ⟨⟨u, u, lab_self χ u, hx⟩, ⟨u, v, lab_of_ne χ huv, hy⟩⟩
    · by_cases hcv : c = v
      · rw [hcv] at hx hy
        exact Or.inr (Or.inl ⟨⟨u, v, lab_of_ne χ huv, hx⟩, ⟨v, v, lab_self χ v, hy⟩⟩)
      · exact Or.inr (Or.inr
          ⟨⟨χ s(u, c), mem_supp.mpr ⟨u, c, lab_of_ne χ (Ne.symm hcu), hx⟩⟩,
            ⟨χ s(c, v), mem_supp.mpr ⟨c, v, lab_of_ne χ hcv, hy⟩⟩⟩)
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨⟨μ₁, h₁⟩, ⟨μ₂, h₂⟩⟩)
    · exact ⟨u, (tab_iff_of_lab hX (lab_self χ u)).mp hx,
        (tab_iff_of_lab hY (lab_of_ne χ huv)).mp hy⟩
    · exact ⟨v, (tab_iff_of_lab hX (lab_of_ne χ huv)).mp hx,
        (tab_iff_of_lab hY (lab_self χ v)).mp hy⟩
    · obtain ⟨z, hzu, hzv, hz1, hz2⟩ := tw_witness hχ huv μ₁ μ₂
      refine ⟨z, (tab_iff_of_lab hX ?_).mp (mem_supp.mp h₁),
        (tab_iff_of_lab hY ?_).mp (mem_supp.mp h₂)⟩
      · rw [lab_of_ne χ (Ne.symm hzu), hz1]
      · rw [lab_of_ne χ hzv, hz2]

/-- The colour table (CT) of a composition on the diagonal. -/
theorem comp_diag {χ : Sym2 V → Λ} (hχ : TwoWitness χ) {X Y : V → V → Prop}
    (hX : ColorDet χ X) (hY : ColorDet χ Y) (u : V) :
    (∃ c, X u c ∧ Y c u) ↔
      (tab χ X none ∧ tab χ Y none) ∨ (supp χ X ∩ supp χ Y).Nonempty := by
  constructor
  · rintro ⟨c, hx, hy⟩
    by_cases hcu : c = u
    · rw [hcu] at hx hy
      exact Or.inl ⟨⟨u, u, lab_self χ u, hx⟩, ⟨u, u, lab_self χ u, hy⟩⟩
    · refine Or.inr ⟨χ s(u, c), mem_supp.mpr ⟨u, c, lab_of_ne χ (Ne.symm hcu), hx⟩,
        mem_supp.mpr ⟨c, u, ?_, hy⟩⟩
      rw [lab_comm χ c u, lab_of_ne χ (Ne.symm hcu)]
  · rintro (⟨hx, hy⟩ | ⟨μ, hμX, hμY⟩)
    · exact ⟨u, (tab_iff_of_lab hX (lab_self χ u)).mp hx,
        (tab_iff_of_lab hY (lab_self χ u)).mp hy⟩
    · obtain ⟨a, b, hab, -⟩ := mem_supp.mp hμX
      have hne : a ≠ b := (lab_eq_some.mp hab).1
      obtain ⟨v, hv⟩ : ∃ v, u ≠ v := by
        by_cases hau : a = u
        · exact ⟨b, fun e => hne (hau.trans e)⟩
        · exact ⟨a, fun e => hau e.symm⟩
      obtain ⟨z, hzu, hz⟩ := tw_color hχ hv μ
      refine ⟨z, (tab_iff_of_lab hX ?_).mp (mem_supp.mp hμX),
        (tab_iff_of_lab hY ?_).mp (mem_supp.mp hμY)⟩
      · rw [lab_of_ne χ (Ne.symm hzu), hz]
      · rw [lab_comm χ z u, lab_of_ne χ (Ne.symm hzu), hz]

/-- Colour-determined relations are closed under composition. -/
theorem colorDet_comp {χ : Sym2 V → Λ} (hχ : TwoWitness χ) {X Y : V → V → Prop}
    (hX : ColorDet χ X) (hY : ColorDet χ Y) :
    ColorDet χ (fun a b => ∃ c, X a c ∧ Y c b) := by
  intro u v u' v' hl
  show (∃ c, X u c ∧ Y c v) ↔ (∃ c, X u' c ∧ Y c v')
  by_cases huv : u = v
  · have huv' : u' = v' := lab_eq_none.mp (hl.symm.trans (lab_eq_none.mpr huv))
    rw [← huv, ← huv', comp_diag hχ hX hY u, comp_diag hχ hX hY u']
  · have h' := lab_eq_some.mp (hl.symm.trans (lab_of_ne χ huv))
    rw [comp_offdiag hχ hX hY huv, comp_offdiag hχ hX hY h'.1, h'.2]

/-- **Lemma 3.2** in the form of the platform statement. -/
theorem lemma_3_2_main {V : Type*} {Λ : Type*} [DecidableEq V] (χ : Sym2 V → Λ)
    (hχ : TwoWitness χ) :
    (ColorDet χ (fun _ _ => False) ∧ ColorDet χ (fun _ _ => True) ∧
      ColorDet χ (fun a b => a = b)) ∧
    (∀ X Y : V → V → Prop, ColorDet χ X → ColorDet χ Y →
      ColorDet χ (fun a b => X a b ∨ Y a b) ∧ ColorDet χ (fun a b => X a b ∧ Y a b) ∧
      ColorDet χ (fun a b => ¬ X a b) ∧ ColorDet χ (fun a b => X b a) ∧
      ColorDet χ (fun a b => ∃ c, X a c ∧ Y c b)) ∧
    (∀ X Y : V → V → Prop, ColorDet χ X → ColorDet χ Y →
      (∀ (μ : Λ) (u v : V), u ≠ v → χ s(u, v) = μ →
        ((∃ c, X u c ∧ Y c v) ↔
          (tab χ X none ∧ tab χ Y (some μ)) ∨ (tab χ X (some μ) ∧ tab χ Y none) ∨
            ((supp χ X).Nonempty ∧ (supp χ Y).Nonempty))) ∧
      (∀ u : V, ((∃ c, X u c ∧ Y c u) ↔
          (tab χ X none ∧ tab χ Y none) ∨ (supp χ X ∩ supp χ Y).Nonempty))) := by
  refine ⟨⟨colorDet_false χ, colorDet_true χ, colorDet_eq χ⟩, ?_, ?_⟩
  · intro X Y hX hY
    exact ⟨colorDet_or hX hY, colorDet_and hX hY, colorDet_not hX, colorDet_conv hX,
      colorDet_comp hχ hX hY⟩
  · intro X Y hX hY
    refine ⟨?_, fun u => comp_diag hχ hX hY u⟩
    intro μ u v huv hμ
    rw [← hμ]
    exact comp_offdiag hχ hX hY huv

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.Prop33 ====================

section

/-!
# Proposition 3.3: prediction commutes with the Boolean operations, converse and the constants

Uezato–Nakamura, arXiv:2609.26778, Proposition 3.3, p. 20.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

/-- **Proposition 3.3** in the form of the platform statement. -/
theorem proposition_3_3_main {V : Type*} [DecidableEq V] {k : ℕ} (χ : Sym2 V → Finset (Fin k))
    (hχ : TwoWitness χ) (h : V) (lam : Finset (Fin k)) (X Y : V → V → Prop)
    (hX : ColorDet χ X) (hY : ColorDet χ Y) :
    predict χ h lam (fun a b => X a b ∨ Y a b) =
        (fun a b => predict χ h lam X a b ∨ predict χ h lam Y a b) ∧
    predict χ h lam (fun a b => X a b ∧ Y a b) =
        (fun a b => predict χ h lam X a b ∧ predict χ h lam Y a b) ∧
    predict χ h lam (fun a b => ¬ X a b) = (fun a b => ¬ predict χ h lam X a b) ∧
    predict χ h lam (fun a b => X b a) = (fun a b => predict χ h lam X b a) ∧
    predict χ h lam (fun _ _ => False) = (fun _ _ => False) ∧
    predict χ h lam (fun _ _ => True) = (fun _ _ => True) ∧
    predict χ h lam (fun a b => a = b) = (fun a b => a = b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun a b => X a b ∨ Y a b) u v ↔
      predict χ h lam X u v ∨ predict χ h lam Y u v
    rw [predict_iff (colorDet_or hX hY) hab, predict_iff hX hab, predict_iff hY hab]
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun a b => X a b ∧ Y a b) u v ↔
      predict χ h lam X u v ∧ predict χ h lam Y u v
    rw [predict_iff (colorDet_and hX hY) hab, predict_iff hX hab, predict_iff hY hab]
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun a b => ¬ X a b) u v ↔ ¬ predict χ h lam X u v
    rw [predict_iff (colorDet_not hX) hab, predict_iff hX hab]
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun a b => X b a) u v ↔ predict χ h lam X v u
    have hba : lab χ b a = lab (fold χ h lam) v u :=
      (lab_comm χ b a).trans (hab.trans (lab_comm _ u v))
    rw [predict_iff (colorDet_conv hX) hab, predict_iff hX hba]
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun _ _ => False) u v ↔ False
    rw [predict_iff (colorDet_false χ) hab]
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun _ _ => True) u v ↔ True
    rw [predict_iff (colorDet_true χ) hab]
  · funext u v
    obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
    apply propext
    show predict χ h lam (fun a b => a = b) u v ↔ u = v
    rw [predict_iff (colorDet_eq χ) hab, ← lab_eq_none (χ := χ) (u := a) (v := b), hab,
      lab_eq_none]

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.GateVal ====================

section

/-!
# Gate values of a relational circuit

The unfolding equation of `Circuit.gateVal` (which is defined by well-founded recursion on the
gate index), used by the inductions along the gates.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

/-- The value of a gate in terms of the values of the earlier gates. -/
theorem gateVal_eq {σ : Type*} (C : Circuit σ) {D : Type*} (M : σ → D → D → Prop) (i : ℕ)
    (hi : i < C.size) :
    C.gateVal M ⟨i, hi⟩ =
      (C.gate ⟨i, hi⟩).evalWith M (fun j => C.gateVal M ⟨j.val, lt_trans j.isLt hi⟩) := by
  rw [Circuit.gateVal]

/-- The value of a gate depends only on the values of its operands. -/
theorem evalWith_congr {σ : Type*} {ι : Type*} {D : Type*} (M : σ → D → D → Prop) (g : Gate σ ι)
    {val val' : ι → D → D → Prop} (h : ∀ x, val x = val' x) :
    g.evalWith M val = g.evalWith M val' := by
  have e : val = val' := funext h
  rw [e]

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.Lemma34 ====================

section

/-!
# Lemma 3.4: unnoticed folds

Uezato–Nakamura, arXiv:2609.26778, Lemma 3.4, p. 20: if no composition gate of a circuit notices
the fold of `λ`, then on the folded structure every gate computes the prediction of its value on
the reference structure.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

section

variable {V : Type*} [DecidableEq V]

/-- On a structure all of whose input relations are colour-determined, every gate value is
colour-determined (Lemma 3.2 along the gates). -/
theorem gateVal_colorDet {σ : Type*} {Λ : Type*} {χ : Sym2 V → Λ} (hχ : TwoWitness χ)
    (C : Circuit σ) (M₀ : σ → V → V → Prop) (hM₀ : ∀ r, ColorDet χ (M₀ r)) :
    ∀ (n : ℕ) (hn : n < C.size), ColorDet χ (C.gateVal M₀ ⟨n, hn⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have ih' : ∀ j : Fin n, ColorDet χ (C.gateVal M₀ ⟨j.val, lt_trans j.isLt hn⟩) :=
      fun j => ih j.val j.isLt _
    rw [gateVal_eq]
    generalize C.gate ⟨n, hn⟩ = g
    cases g with
    | rel R => exact hM₀ R
    | zero => exact colorDet_false χ
    | one => exact colorDet_true χ
    | id => exact colorDet_eq χ
    | union x y => exact colorDet_or (ih' x) (ih' y)
    | inter x y => exact colorDet_and (ih' x) (ih' y)
    | compl x => exact colorDet_not (ih' x)
    | conv x => exact colorDet_conv (ih' x)
    | comp x y => exact colorDet_comp hχ (ih' x) (ih' y)

/-- If no composition gate notices the fold, every gate computes its prediction. -/
theorem gateVal_predict {σ : Type*} {k : ℕ} {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ)
    (h : V) (lam : Finset (Fin k)) (C : Circuit σ) (M₀ : σ → V → V → Prop)
    (hM₀ : ∀ r, ColorDet χ (M₀ r))
    (hno : ∀ (i : Fin C.size) (a b : Fin i), C.gate i = Gate.comp a b →
      ¬ NoticesComp χ h lam (C.gateVal M₀ ⟨a.val, a.isLt.trans i.isLt⟩)
          (C.gateVal M₀ ⟨b.val, b.isLt.trans i.isLt⟩)) :
    ∀ (n : ℕ) (hn : n < C.size),
      C.gateVal (fun r => predict χ h lam (M₀ r)) ⟨n, hn⟩ =
        predict χ h lam (C.gateVal M₀ ⟨n, hn⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hcd : ∀ j : Fin n, ColorDet χ (C.gateVal M₀ ⟨j.val, lt_trans j.isLt hn⟩) :=
      fun j => gateVal_colorDet hχ C M₀ hM₀ j.val _
    have ih' : ∀ j : Fin n,
        C.gateVal (fun r => predict χ h lam (M₀ r)) ⟨j.val, lt_trans j.isLt hn⟩ =
          predict χ h lam (C.gateVal M₀ ⟨j.val, lt_trans j.isLt hn⟩) :=
      fun j => ih j.val j.isLt _
    have hno' := hno ⟨n, hn⟩
    rw [gateVal_eq C (fun r => predict χ h lam (M₀ r)) n hn, gateVal_eq C M₀ n hn]
    generalize C.gate ⟨n, hn⟩ = g at hno' ⊢
    have p33 := fun X Y hX hY => proposition_3_3_main χ hχ h lam X Y hX hY
    cases g with
    | rel R => rfl
    | zero =>
      exact (p33 _ _ (colorDet_false χ) (colorDet_false χ)).2.2.2.2.1.symm
    | one =>
      exact (p33 _ _ (colorDet_false χ) (colorDet_false χ)).2.2.2.2.2.1.symm
    | id =>
      exact (p33 _ _ (colorDet_false χ) (colorDet_false χ)).2.2.2.2.2.2.symm
    | union x y =>
      have e := (p33 _ _ (hcd x) (hcd y)).1
      rw [← ih' x, ← ih' y] at e
      exact e.symm
    | inter x y =>
      have e := (p33 _ _ (hcd x) (hcd y)).2.1
      rw [← ih' x, ← ih' y] at e
      exact e.symm
    | compl x =>
      have e := (p33 _ _ (hcd x) (hcd x)).2.2.1
      rw [← ih' x] at e
      exact e.symm
    | conv x =>
      have e := (p33 _ _ (hcd x) (hcd x)).2.2.2.1
      rw [← ih' x] at e
      exact e.symm
    | comp x y =>
      have e : (fun u v => ∃ w, predict χ h lam (C.gateVal M₀ ⟨x.val, lt_trans x.isLt hn⟩) u w ∧
            predict χ h lam (C.gateVal M₀ ⟨y.val, lt_trans y.isLt hn⟩) w v) =
          predict χ h lam (fun u v => ∃ w, C.gateVal M₀ ⟨x.val, lt_trans x.isLt hn⟩ u w ∧
            C.gateVal M₀ ⟨y.val, lt_trans y.isLt hn⟩ w v) := by
        by_contra hne
        exact hno' x y rfl hne
      rw [← ih' x, ← ih' y] at e
      exact e

end

/-- **Lemma 3.4** in the form of the platform statement. -/
theorem lemma_3_4_main {σ : Type*} {V : Type*} [DecidableEq V] {k : ℕ}
    (χ : Sym2 V → Finset (Fin k)) (hχ : TwoWitness χ) (h : V) (lam : Finset (Fin k))
    (C : Circuit σ) (M₀ : σ → V → V → Prop) (hM₀ : ∀ r, ColorDet χ (M₀ r))
    (hno : ∀ (i : Fin C.size) (a b : Fin i), C.gate i = Gate.comp a b →
      ¬ NoticesComp χ h lam (C.gateVal M₀ ⟨a.val, a.isLt.trans i.isLt⟩)
          (C.gateVal M₀ ⟨b.val, b.isLt.trans i.isLt⟩)) :
    (∀ i : Fin C.size,
        C.gateVal (fun r => predict χ h lam (M₀ r)) i = predict χ h lam (C.gateVal M₀ i)) ∧
    (∀ u v : V, lab (fold χ h lam) u v = lab χ u v →
        (C.eval (fun r => predict χ h lam (M₀ r)) u v ↔ C.eval M₀ u v)) := by
  have h1 : ∀ i : Fin C.size,
      C.gateVal (fun r => predict χ h lam (M₀ r)) i = predict χ h lam (C.gateVal M₀ i) :=
    fun i => gateVal_predict hχ h lam C M₀ hM₀ hno i.val i.isLt
  refine ⟨h1, ?_⟩
  intro u v hl
  show C.gateVal (fun r => predict χ h lam (M₀ r)) C.output u v ↔ C.gateVal M₀ C.output u v
  rw [h1 C.output]
  show tab χ (C.gateVal M₀ C.output) (lab (fold χ h lam) u v) ↔ _
  rw [hl]
  exact (colorDet_iff_tab (gateVal_colorDet hχ C M₀ hM₀ C.output.val C.output.isLt) u v).symm

end CoRSuccGap.Dev

end

-- ==================== the statement ====================

section

open CoRSuccGap

theorem solution {σ : Type*} {V : Type*} [DecidableEq V] {k : ℕ}
    (χ : Sym2 V → Finset (Fin k)) (hχ : TwoWitness χ) (h : V) (lam : Finset (Fin k))
    (C : Circuit σ) (M₀ : σ → V → V → Prop) (hM₀ : ∀ r, ColorDet χ (M₀ r))
    (hno : ∀ (i : Fin C.size) (a b : Fin i), C.gate i = Gate.comp a b →
      ¬ NoticesComp χ h lam (C.gateVal M₀ ⟨a.val, a.isLt.trans i.isLt⟩)
          (C.gateVal M₀ ⟨b.val, b.isLt.trans i.isLt⟩)) :
    (∀ i : Fin C.size,
        C.gateVal (fun r => predict χ h lam (M₀ r)) i = predict χ h lam (C.gateVal M₀ i)) ∧
    (∀ u v : V, lab (fold χ h lam) u v = lab χ u v →
        (C.eval (fun r => predict χ h lam (M₀ r)) u v ↔ C.eval M₀ u v)) :=
  CoRSuccGap.Dev.lemma_3_4_main χ hχ h lam C M₀ hM₀ hno

end
