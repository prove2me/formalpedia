-- Prove2me | solution 1 for CoRSuccGap.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T15:48:23.684125+00:00
-- url     : https://prove2.me/submissions/b5b89af3-e78c-4985-a053-16b386ca5db3

import Mathlib
import Definitions.hex_19.hex_33.Def_CoRSuccGap_TwoWitness
import Definitions.hex_71.hex_ae.Def_CoRSuccGap_ColorDet
import Definitions.hex_09.hex_ef.Def_CoRSuccGap_predict
import Definitions.hex_28.hex_91.Def_CoRSuccGap_Circuit
import Definitions.hex_06.hex_20.Def_CoRSuccGap_Gk
import Definitions.hex_27.hex_e0.Def_CoRSuccGap_refGk
import Definitions.hex_fd.hex_eb.Def_CoRSuccGap_Term

/-!
This file is assembled from the modules
  P2M.CoRSuccGap.Basic
  P2M.CoRSuccGap.Lemma32
  P2M.CoRSuccGap.Prop33
  P2M.CoRSuccGap.GateVal
  P2M.CoRSuccGap.Lemma34
  P2M.CoRSuccGap.Lemma35
  P2M.CoRSuccGap.Lemma36
  P2M.CoRSuccGap.Coloring
  P2M.CoRSuccGap.TermCircuit
  P2M.CoRSuccGap.Theorem11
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

-- ==================== P2M.CoRSuccGap.Lemma35 ====================

section

/-!
# Lemma 3.5: when a composition notices a fold

Uezato–Nakamura, arXiv:2609.26778, Lemma 3.5, p. 21: the composition `X; Y` of
colour-determined relations notices the fold of `λ` only if `S_X = {λ}`, `S_Y = {λ}` or
`S_X ∩ S_Y = {λ}`; hence it notices at most two folds.

The proof compares the two sides pair by pair. Witnesses at the endpoints contribute the same
to both sides. If none of the three conditions holds, an outside witness can always be chosen
on edges whose colours differ from `λ`, and the fold does not recolour such edges.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

/-- A nonempty set other than `{a}` has an element other than `a`. -/
theorem exists_ne_of_ne_singleton {α : Type*} {S : Set α} {a : α} (hne : S.Nonempty)
    (hS : S ≠ {a}) : ∃ x ∈ S, x ≠ a := by
  by_contra hcon
  have hall : ∀ x ∈ S, x = a := fun x hx => by_contra fun hxa => hcon ⟨x, hx, hxa⟩
  apply hS
  ext x
  constructor
  · intro hx
    exact hall x hx
  · intro hx
    obtain ⟨y, hy⟩ := hne
    have hxa : x = a := hx
    rw [hxa, ← hall y hy]
    exact hy

/-- Three distinct elements cannot each satisfy one of `S = {·}`, `T = {·}`, `S ∩ T = {·}`. -/
theorem three_conditions {α : Type*} {S T : Set α} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (Ha : S = {a} ∨ T = {a} ∨ S ∩ T = {a}) (Hb : S = {b} ∨ T = {b} ∨ S ∩ T = {b})
    (Hc : S = {c} ∨ T = {c} ∨ S ∩ T = {c}) : False := by
  have e1 : ∀ {R : Set α} {x y : α}, R = {x} → R = {y} → x = y := by
    intro R x y hx hy
    have hmem : x ∈ R := by
      rw [hx]
      exact Set.mem_singleton x
    rw [hy] at hmem
    exact hmem
  have e4 : ∀ {x y : α}, S = {x} → S ∩ T = {y} → y = x := by
    intro x y hx hy
    have hmem : y ∈ S ∩ T := by
      rw [hy]
      exact Set.mem_singleton y
    have hmem' : y ∈ S := hmem.1
    rw [hx] at hmem'
    exact hmem'
  rcases Ha with Ha | Ha | Ha <;> rcases Hb with Hb | Hb | Hb <;> rcases Hc with Hc | Hc | Hc
  all_goals first
    | exact hab (e1 Ha Hb)
    | exact hac (e1 Ha Hc)
    | exact hbc (e1 Hb Hc)
    | exact hab (e4 Ha Hb).symm
    | exact hab (e4 Hb Ha)
    | exact hac (e4 Ha Hc).symm
    | exact hac (e4 Hc Ha)
    | exact hbc (e4 Hb Hc).symm
    | exact hbc (e4 Hc Hb)

section

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- If none of the three conditions of Lemma 3.5 holds, the composition of the predictions is
the prediction of the composition. -/
theorem predict_comp_eq {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ) (h : V)
    (lam : Finset (Fin k)) {X Y : V → V → Prop} (hX : ColorDet χ X) (hY : ColorDet χ Y)
    (h1 : supp χ X ≠ {lam}) (h2 : supp χ Y ≠ {lam}) (h3 : supp χ X ∩ supp χ Y ≠ {lam}) :
    (fun u v => ∃ w, predict χ h lam X u w ∧ predict χ h lam Y w v) =
      predict χ h lam (fun u v => ∃ w, X u w ∧ Y w v) := by
  funext u v
  apply propext
  obtain ⟨a, b, hab⟩ := exists_lab_eq_fold hχ h lam u v
  show (∃ w, predict χ h lam X u w ∧ predict χ h lam Y w v) ↔
    predict χ h lam (fun u v => ∃ w, X u w ∧ Y w v) u v
  rw [predict_iff (colorDet_comp hχ hX hY) hab]
  by_cases huv : u = v
  · -- a diagonal pair
    have hab' : a = b := lab_eq_none.mp (hab.trans (lab_eq_none.mpr huv))
    rw [← hab', ← huv, comp_diag hχ hX hY a]
    constructor
    · rintro ⟨w, hxw, hyw⟩
      by_cases hwu : w = u
      · rw [hwu] at hxw hyw
        exact Or.inl ⟨(predict_self χ h lam X u).mp hxw, (predict_self χ h lam Y u).mp hyw⟩
      · have hy' := (predict_of_ne χ h lam Y hwu).mp hyw
        rw [Sym2.eq_swap] at hy'
        exact Or.inr ⟨fold χ h lam s(u, w),
          mem_supp.mpr ((predict_of_ne χ h lam X (Ne.symm hwu)).mp hxw), mem_supp.mpr hy'⟩
    · rintro (⟨hx, hy⟩ | hne)
      · exact ⟨u, (predict_self χ h lam X u).mpr hx, (predict_self χ h lam Y u).mpr hy⟩
      · obtain ⟨μ, ⟨hμX, hμY⟩, hμ⟩ := exists_ne_of_ne_singleton hne h3
        obtain ⟨a', b', hab'', -⟩ := mem_supp.mp hμX
        have hne' : a' ≠ b' := (lab_eq_some.mp hab'').1
        obtain ⟨v', hv'⟩ : ∃ v', u ≠ v' := by
          by_cases hau : a' = u
          · exact ⟨b', fun e => hne' (hau.trans e)⟩
          · exact ⟨a', fun e => hau e.symm⟩
        obtain ⟨w, hwu, hw⟩ := tw_color hχ hv' μ
        have hf : fold χ h lam s(u, w) = μ := by
          rw [fold_of_ne χ h lam (by rw [hw]; exact hμ), hw]
        refine ⟨w, (predict_of_ne χ h lam X (Ne.symm hwu)).mpr ?_,
          (predict_of_ne χ h lam Y hwu).mpr ?_⟩
        · rw [hf]
          exact mem_supp.mp hμX
        · rw [Sym2.eq_swap, hf]
          exact mem_supp.mp hμY
  · -- an off-diagonal pair
    have hab' := lab_eq_some.mp (hab.trans (lab_of_ne _ huv))
    rw [comp_offdiag hχ hX hY hab'.1, hab'.2]
    constructor
    · rintro ⟨w, hxw, hyw⟩
      by_cases hwu : w = u
      · rw [hwu] at hxw hyw
        exact Or.inl ⟨(predict_self χ h lam X u).mp hxw, (predict_of_ne χ h lam Y huv).mp hyw⟩
      · by_cases hwv : w = v
        · rw [hwv] at hxw hyw
          exact Or.inr (Or.inl
            ⟨(predict_of_ne χ h lam X huv).mp hxw, (predict_self χ h lam Y v).mp hyw⟩)
        · exact Or.inr (Or.inr
            ⟨⟨_, mem_supp.mpr ((predict_of_ne χ h lam X (Ne.symm hwu)).mp hxw)⟩,
              ⟨_, mem_supp.mpr ((predict_of_ne χ h lam Y hwv).mp hyw)⟩⟩)
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hSX, hSY⟩)
      · exact ⟨u, (predict_self χ h lam X u).mpr hx, (predict_of_ne χ h lam Y huv).mpr hy⟩
      · exact ⟨v, (predict_of_ne χ h lam X huv).mpr hx, (predict_self χ h lam Y v).mpr hy⟩
      · obtain ⟨μ₁, hμ₁, hne₁⟩ := exists_ne_of_ne_singleton hSX h1
        obtain ⟨μ₂, hμ₂, hne₂⟩ := exists_ne_of_ne_singleton hSY h2
        obtain ⟨z, hzu, hzv, hz1, hz2⟩ := tw_witness hχ huv μ₁ μ₂
        refine ⟨z, (predict_of_ne χ h lam X (Ne.symm hzu)).mpr ?_,
          (predict_of_ne χ h lam Y hzv).mpr ?_⟩
        · rw [fold_of_ne χ h lam (by rw [hz1]; exact hne₁), hz1]
          exact mem_supp.mp hμ₁
        · rw [fold_of_ne χ h lam (by rw [hz2]; exact hne₂), hz2]
          exact mem_supp.mp hμ₂

/-- A composition that notices the fold of `lam` satisfies one of the three conditions. -/
theorem notices_imp {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ) (h : V)
    {X Y : V → V → Prop} (hX : ColorDet χ X) (hY : ColorDet χ Y) (lam : Finset (Fin k))
    (hn : NoticesComp χ h lam X Y) :
    supp χ X = {lam} ∨ supp χ Y = {lam} ∨ supp χ X ∩ supp χ Y = {lam} := by
  by_contra hcon
  exact hn (predict_comp_eq hχ h lam hX hY (fun e => hcon (Or.inl e))
    (fun e => hcon (Or.inr (Or.inl e))) (fun e => hcon (Or.inr (Or.inr e))))

/-- When the fold changes nothing, nothing is noticed. -/
theorem not_notices_of_fold_eq {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ) {h : V}
    {lam : Finset (Fin k)} (hf : fold χ h lam = χ) {X Y : V → V → Prop} (hX : ColorDet χ X)
    (hY : ColorDet χ Y) : ¬ NoticesComp χ h lam X Y := by
  have hp : ∀ Z : V → V → Prop, ColorDet χ Z → predict χ h lam Z = Z := by
    intro Z hZ
    funext u v
    apply propext
    show tab χ Z (lab (fold χ h lam) u v) ↔ Z u v
    rw [hf]
    exact (colorDet_iff_tab hZ u v).symm
  intro hn
  apply hn
  rw [hp X hX, hp Y hY, hp _ (colorDet_comp hχ hX hY)]

/-- A composition notices at most two folds. -/
theorem notices_ncard_le_two {χ : Sym2 V → Finset (Fin k)} (hχ : TwoWitness χ) (h : V)
    {X Y : V → V → Prop} (hX : ColorDet χ X) (hY : ColorDet χ Y) :
    {lam : Finset (Fin k) | NoticesComp χ h lam X Y}.ncard ≤ 2 := by
  by_contra hcon
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite _)).mp (not_le.mp hcon)
  exact three_conditions hab hac hbc (notices_imp hχ h hX hY a ha) (notices_imp hχ h hX hY b hb)
    (notices_imp hχ h hX hY c hc)

end

/-- **Lemma 3.5** in the form of the platform statement. -/
theorem lemma_3_5_main {V : Type*} [DecidableEq V] {k : ℕ} (χ : Sym2 V → Finset (Fin k))
    (hχ : TwoWitness χ) (h : V) (X Y : V → V → Prop) (hX : ColorDet χ X) (hY : ColorDet χ Y) :
    (∀ lam : Finset (Fin k), NoticesComp χ h lam X Y →
      supp χ X = {lam} ∨ supp χ Y = {lam} ∨ supp χ X ∩ supp χ Y = {lam}) ∧
    {lam : Finset (Fin k) | NoticesComp χ h lam X Y}.ncard ≤ 2 ∧
    ((supp χ X = ∅ ∨ supp χ X = Set.univ ∨ supp χ Y = ∅ ∨ supp χ Y = Set.univ) →
      {lam : Finset (Fin k) | NoticesComp χ h lam X Y}.ncard ≤ 1) ∧
    ((supp χ X = ∅ ∨ supp χ X = Set.univ) → (supp χ Y = ∅ ∨ supp χ Y = Set.univ) →
      ∀ lam : Finset (Fin k), ¬ NoticesComp χ h lam X Y) := by
  have key := fun lam hn => notices_imp hχ h hX hY lam hn
  have hsing : ∀ {x y : Finset (Fin k)}, (Set.univ : Set (Finset (Fin k))) = {x} → y = x := by
    intro x y hx
    have hy : y ∈ (Set.univ : Set (Finset (Fin k))) := Set.mem_univ y
    rw [hx] at hy
    exact hy
  have hemp : ∀ {x : Finset (Fin k)}, (∅ : Set (Finset (Fin k))) ≠ {x} := by
    intro x hx
    have hmem : x ∈ (∅ : Set (Finset (Fin k))) := by
      rw [hx]
      exact Set.mem_singleton x
    exact hmem
  have huniq : ∀ {R : Set (Finset (Fin k))} {x y : Finset (Fin k)}, R = {x} → R = {y} → x = y := by
    intro R x y hx hy
    have hmem : x ∈ R := by
      rw [hx]
      exact Set.mem_singleton x
    rw [hy] at hmem
    exact hmem
  refine ⟨key, notices_ncard_le_two hχ h hX hY, ?_, ?_⟩
  · -- at most one fold when one of the supports is empty or full
    intro hS
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro a ha b hb
    have Ha := key a ha
    have Hb := key b hb
    rcases hS with hS | hS | hS | hS
    · -- `S_X = ∅`
      rw [hS, Set.empty_inter] at Ha Hb
      rcases Ha with Ha | Ha | Ha
      · exact absurd Ha hemp
      · rcases Hb with Hb | Hb | Hb
        · exact absurd Hb hemp
        · exact huniq Ha Hb
        · exact absurd Hb hemp
      · exact absurd Ha hemp
    · -- `S_X = univ`
      rw [hS, Set.univ_inter] at Ha Hb
      rcases Ha with Ha | Ha | Ha
      · exact (hsing Ha).symm
      · rcases Hb with Hb | Hb | Hb
        · exact hsing Hb
        · exact huniq Ha Hb
        · exact huniq Ha Hb
      · rcases Hb with Hb | Hb | Hb
        · exact hsing Hb
        · exact huniq Ha Hb
        · exact huniq Ha Hb
    · -- `S_Y = ∅`
      rw [hS, Set.inter_empty] at Ha Hb
      rcases Ha with Ha | Ha | Ha
      · rcases Hb with Hb | Hb | Hb
        · exact huniq Ha Hb
        · exact absurd Hb hemp
        · exact absurd Hb hemp
      · exact absurd Ha hemp
      · exact absurd Ha hemp
    · -- `S_Y = univ`
      rw [hS, Set.inter_univ] at Ha Hb
      rcases Ha with Ha | Ha | Ha
      · rcases Hb with Hb | Hb | Hb
        · exact huniq Ha Hb
        · exact hsing Hb
        · exact huniq Ha Hb
      · exact (hsing Ha).symm
      · rcases Hb with Hb | Hb | Hb
        · exact huniq Ha Hb
        · exact hsing Hb
        · exact huniq Ha Hb
  · -- no fold when both supports are empty or full
    intro hSX hSY lam hn
    by_cases hc : lamᶜ = lam
    · exact not_notices_of_fold_eq hχ (fold_eq_of_compl_eq χ h hc) hX hY hn
    · have huniv : (Set.univ : Set (Finset (Fin k))) ≠ {lam} := fun e => hc (hsing e)
      have H := key lam hn
      rcases hSX with hSX | hSX <;> rcases hSY with hSY | hSY
      · rw [hSX, hSY, Set.empty_inter] at H
        rcases H with H | H | H <;> exact hemp H
      · rw [hSX, hSY, Set.empty_inter] at H
        rcases H with H | H | H
        · exact hemp H
        · exact huniv H
        · exact hemp H
      · rw [hSX, hSY, Set.inter_empty] at H
        rcases H with H | H | H
        · exact huniv H
        · exact hemp H
        · exact hemp H
      · rw [hSX, hSY, Set.inter_univ] at H
        rcases H with H | H | H <;> exact huniv H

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

-- ==================== P2M.CoRSuccGap.Coloring ====================

section

/-!
# An explicit finite two-witness colouring

Uezato–Nakamura, arXiv:2609.26778, Proposition A.1 (Appendix A, p. 44), after Jipsen, Maddux and
Tuza: the points of an affine plane over a finite field, a pair of points being coloured by the
colour class of the direction of the line through them.

Here the field is a prime field `ZMod p` and only the finite slopes are used: every colour is the
colour of at least three slopes, and the pairs on a vertical line get a fixed colour. For distinct
points `u`, `v` and slopes `a ≠ b`, both different from the slope of `uv`, the line through `u` of
slope `a` meets the line through `v` of slope `b` in a point outside `{u, v}`.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

section plane

variable {F : Type*} [Field F]

/-- The line through `u` of slope `a` meets the line through `v` of slope `b` in a point `z`
with a first coordinate different from those of `u` and `v`. -/
theorem witness_point {u v : F × F} (huv : u ≠ v) {a b : F} (hab : a ≠ b)
    (ha : u.1 ≠ v.1 → (v.2 - u.2) / (v.1 - u.1) ≠ a)
    (hb : u.1 ≠ v.1 → (v.2 - u.2) / (v.1 - u.1) ≠ b) :
    ∃ z : F × F, z.1 ≠ u.1 ∧ z.1 ≠ v.1 ∧ (z.2 - u.2) / (z.1 - u.1) = a ∧
      (v.2 - z.2) / (v.1 - z.1) = b := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  obtain ⟨x, hx⟩ : ∃ x : F, (a - b) * x = v.2 - u.2 + a * u.1 - b * v.1 :=
    ⟨(v.2 - u.2 + a * u.1 - b * v.1) / (a - b), by field_simp⟩
  have hxu : x ≠ u.1 := by
    intro e
    rw [e] at hx
    have h1 : v.2 - u.2 = b * (v.1 - u.1) := by linear_combination (-1 : F) * hx
    by_cases h0 : u.1 = v.1
    · apply huv
      have h2 : v.2 - u.2 = 0 := by rw [h1, h0, sub_self, mul_zero]
      exact Prod.ext h0 (sub_eq_zero.mp h2).symm
    · have hne : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      exact hb h0 (by rw [h1, mul_div_assoc, div_self hne, mul_one])
  have hxv : x ≠ v.1 := by
    intro e
    rw [e] at hx
    have h1 : v.2 - u.2 = a * (v.1 - u.1) := by linear_combination (-1 : F) * hx
    by_cases h0 : u.1 = v.1
    · apply huv
      have h2 : v.2 - u.2 = 0 := by rw [h1, h0, sub_self, mul_zero]
      exact Prod.ext h0 (sub_eq_zero.mp h2).symm
    · have hne : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      exact ha h0 (by rw [h1, mul_div_assoc, div_self hne, mul_one])
  refine ⟨(x, u.2 + a * (x - u.1)), hxu, hxv, ?_, ?_⟩
  · have hne : x - u.1 ≠ 0 := sub_ne_zero.mpr hxu
    show (u.2 + a * (x - u.1) - u.2) / (x - u.1) = a
    rw [add_sub_cancel_left, mul_div_assoc, div_self hne, mul_one]
  · have hne : v.1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxv)
    have hnum : v.2 - (u.2 + a * (x - u.1)) = b * (v.1 - x) := by
      linear_combination (-1 : F) * hx
    show (v.2 - (u.2 + a * (x - u.1))) / (v.1 - x) = b
    rw [hnum, mul_div_assoc, div_self hne, mul_one]

variable [DecidableEq F] {Λ : Type*}

/-- The colour of an ordered pair of points: the colour of the slope of the line through them,
and a fixed colour `d` when the line is vertical. -/
def slopeCol (c : F → Λ) (d : Λ) (u v : F × F) : Λ :=
  if u.1 = v.1 then d else c ((v.2 - u.2) / (v.1 - u.1))

theorem slopeCol_comm (c : F → Λ) (d : Λ) (u v : F × F) :
    slopeCol c d u v = slopeCol c d v u := by
  unfold slopeCol
  by_cases h : u.1 = v.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 1
    rw [← neg_sub v.2 u.2, ← neg_sub v.1 u.1, neg_div_neg_eq]

/-- The colouring of the pairs of points of the plane. -/
def planeCol (c : F → Λ) (d : Λ) : Sym2 (F × F) → Λ :=
  Sym2.lift ⟨slopeCol c d, slopeCol_comm c d⟩

theorem planeCol_mk (c : F → Λ) (d : Λ) (u v : F × F) :
    planeCol c d s(u, v) = slopeCol c d u v := rfl

end plane

/-- Among three distinct elements, two avoid a property that holds for at most one element. -/
theorem exists_two_good {α : Type*} (f : Fin 3 → α) (hf : Function.Injective f) (bad : α → Prop)
    (hbad : ∀ x y, bad x → bad y → x = y) : ∃ i j, f i ≠ f j ∧ ¬ bad (f i) ∧ ¬ bad (f j) := by
  have h01 : f 0 ≠ f 1 := fun e => absurd (hf e) (by decide)
  have h02 : f 0 ≠ f 2 := fun e => absurd (hf e) (by decide)
  have h12 : f 1 ≠ f 2 := fun e => absurd (hf e) (by decide)
  by_cases b0 : bad (f 0)
  · exact ⟨1, 2, h12, fun b1 => h01 (hbad _ _ b0 b1), fun b2 => h02 (hbad _ _ b0 b2)⟩
  · by_cases b1 : bad (f 1)
    · exact ⟨0, 2, h02, b0, fun b2 => h12 (hbad _ _ b1 b2)⟩
    · exact ⟨0, 1, h01, b0, b1⟩

/-- Among three distinct elements, one avoids a given element and a property that holds for at
most one element. -/
theorem exists_good_ne {α : Type*} (f : Fin 3 → α) (hf : Function.Injective f) (x : α)
    (bad : α → Prop) (hbad : ∀ x y, bad x → bad y → x = y) : ∃ i, f i ≠ x ∧ ¬ bad (f i) := by
  have h01 : f 0 ≠ f 1 := fun e => absurd (hf e) (by decide)
  have h02 : f 0 ≠ f 2 := fun e => absurd (hf e) (by decide)
  have h12 : f 1 ≠ f 2 := fun e => absurd (hf e) (by decide)
  by_contra hcon
  have hall : ∀ i, f i ≠ x → bad (f i) := fun i hi => by_contra fun hb => hcon ⟨i, hi, hb⟩
  by_cases e0 : f 0 = x
  · have n1 : f 1 ≠ x := fun e1 => h01 (e0.trans e1.symm)
    have n2 : f 2 ≠ x := fun e2 => h02 (e0.trans e2.symm)
    exact h12 (hbad _ _ (hall 1 n1) (hall 2 n2))
  · by_cases e1 : f 1 = x
    · have n2 : f 2 ≠ x := fun e2 => h12 (e1.trans e2.symm)
      exact h02 (hbad _ _ (hall 0 e0) (hall 2 n2))
    · exact h01 (hbad _ _ (hall 0 e0) (hall 1 e1))

/-- If every colour is the colour of three distinct slopes, the colouring of the plane has the
two-witness property. -/
theorem planeCol_twoWitness {F : Type*} [Field F] [DecidableEq F] {Λ : Type*} (c : F → Λ) (d : Λ)
    (e : Λ → Fin 3 → F) (hinj : ∀ μ, Function.Injective (e μ)) (hce : ∀ μ i, c (e μ i) = μ) :
    TwoWitness (planeCol c d) := by
  intro u v huv μ ν
  have hbad : ∀ x y : F, (u.1 ≠ v.1 ∧ (v.2 - u.2) / (v.1 - u.1) = x) →
      (u.1 ≠ v.1 ∧ (v.2 - u.2) / (v.1 - u.1) = y) → x = y :=
    fun x y hx hy => hx.2.symm.trans hy.2
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_good (e μ) (hinj μ) _ hbad
  obtain ⟨i', hi'x, hi'⟩ := exists_good_ne (e ν) (hinj ν) (e μ i) _ hbad
  obtain ⟨j', hj'x, hj'⟩ := exists_good_ne (e ν) (hinj ν) (e μ j) _ hbad
  obtain ⟨z₁, h1u, h1v, h1a, h1b⟩ := witness_point huv (Ne.symm hi'x)
    (fun h0 hs => hi ⟨h0, hs⟩) (fun h0 hs => hi' ⟨h0, hs⟩)
  obtain ⟨z₂, h2u, h2v, h2a, h2b⟩ := witness_point huv (Ne.symm hj'x)
    (fun h0 hs => hj ⟨h0, hs⟩) (fun h0 hs => hj' ⟨h0, hs⟩)
  refine ⟨z₁, z₂, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ez
    apply hij
    rw [← h1a, ← h2a, ez]
  · intro ez
    exact h1u (by rw [ez])
  · intro ez
    exact h1v (by rw [ez])
  · rw [planeCol_mk, slopeCol, if_neg (Ne.symm h1u), h1a, hce]
  · rw [planeCol_mk, slopeCol, if_neg h1v, h1b, hce]
  · intro ez
    exact h2u (by rw [ez])
  · intro ez
    exact h2v (by rw [ez])
  · rw [planeCol_mk, slopeCol, if_neg (Ne.symm h2u), h2a, hce]
  · rw [planeCol_mk, slopeCol, if_neg h2v, h2b, hce]

/-- For every nonempty finite palette there is a two-witness colouring of a finite set with at
least two elements. -/
theorem exists_twoWitness (Λ : Type) [Fintype Λ] [Nonempty Λ] :
    ∃ (V : Type) (_ : Fintype V) (χ : Sym2 V → Λ), TwoWitness χ ∧ ∃ a b : V, a ≠ b := by
  classical
  obtain ⟨p, hp3, hp⟩ := Nat.exists_infinite_primes (3 * Fintype.card Λ)
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Λ × Fin 3) ≤ Fintype.card (ZMod p) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]
    exact hp3
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨d⟩ := ‹Nonempty Λ›
  have : Nonempty (Λ × Fin 3) := ⟨(d, 0)⟩
  refine ⟨ZMod p × ZMod p, inferInstance,
    planeCol (fun x => (Function.invFun e x).1) d, ?_, ⟨(0, 0), (1, 0), ?_⟩⟩
  · apply planeCol_twoWitness _ d (fun μ i => e (μ, i))
    · intro μ i j hij
      exact (Prod.mk.inj (e.injective hij)).2
    · intro μ i
      show (Function.invFun e (e (μ, i))).1 = μ
      rw [Function.leftInverse_invFun e.injective (μ, i)]
  · intro h
    exact zero_ne_one (congrArg Prod.fst h)

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.TermCircuit ====================

section

/-!
# A term is a circuit without sharing

Uezato–Nakamura, arXiv:2609.26778, proof of Theorem 1.1, p. 22: "A term is a circuit without
sharing, so the same bound holds for its number of compositions."

The gates of a term are appended to a circuit one at a time (`snoc`), in post-order; the gates
that are already there keep their values.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

variable {σ : Type*}

/-- Re-index the operands of a gate. -/
def gateMap {ι ι' : Type*} (f : ι → ι') : Gate σ ι → Gate σ ι'
  | .rel R => .rel R
  | .zero => .zero
  | .one => .one
  | .id => .id
  | .union a b => .union (f a) (f b)
  | .inter a b => .inter (f a) (f b)
  | .compl a => .compl (f a)
  | .conv a => .conv (f a)
  | .comp a b => .comp (f a) (f b)

theorem gateMap_evalWith {ι ι' : Type*} {D : Type*} (M : σ → D → D → Prop) (f : ι → ι')
    (val : ι' → D → D → Prop) (g : Gate σ ι) :
    (gateMap f g).evalWith M val = g.evalWith M (fun x => val (f x)) := by
  cases g <;> rfl

theorem gateMap_isComp {ι ι' : Type*} (f : ι → ι') (g : Gate σ ι) :
    (gateMap f g).isComp = g.isComp := by
  cases g <;> rfl

/-- Append one gate, which reads gates of `C` and becomes the output. -/
def snoc (C : Circuit σ) (g : Gate σ (Fin C.size)) : Circuit σ where
  size := C.size + 1
  gate := fun i =>
    if h : i.val < C.size then C.gate ⟨i.val, h⟩
    else gateMap (fun x : Fin C.size => (⟨x.val, by have := x.isLt; omega⟩ : Fin i.val)) g
  output := ⟨C.size, Nat.lt_succ_self _⟩

theorem snoc_gate_lt (C : Circuit σ) (g : Gate σ (Fin C.size)) (i : ℕ) (h : i < C.size) :
    (snoc C g).gate ⟨i, Nat.lt_succ_of_lt h⟩ = C.gate ⟨i, h⟩ :=
  dif_pos h

theorem snoc_gate_last (C : Circuit σ) (g : Gate σ (Fin C.size)) :
    (snoc C g).gate ⟨C.size, Nat.lt_succ_self _⟩ =
      gateMap (fun x : Fin C.size => (⟨x.val, x.isLt⟩ : Fin C.size)) g :=
  dif_neg (lt_irrefl _)

/-- The gates of `C` keep their values in `snoc C g`. -/
theorem snoc_gateVal_lt (C : Circuit σ) (g : Gate σ (Fin C.size)) {D : Type*}
    (M : σ → D → D → Prop) : ∀ (i : ℕ) (h : i < C.size),
      (snoc C g).gateVal M ⟨i, Nat.lt_succ_of_lt h⟩ = C.gateVal M ⟨i, h⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h
    rw [gateVal_eq (snoc C g) M i (Nat.lt_succ_of_lt h), gateVal_eq C M i h, snoc_gate_lt C g i h]
    exact evalWith_congr M _ (fun j => ih j.val j.isLt (lt_trans j.isLt h))

/-- The output of `snoc C g` is the value of `g` on the gate values of `C`. -/
theorem snoc_eval (C : Circuit σ) (g : Gate σ (Fin C.size)) {D : Type*} (M : σ → D → D → Prop) :
    (snoc C g).eval M = g.evalWith M (fun x => C.gateVal M x) := by
  show (snoc C g).gateVal M ⟨C.size, Nat.lt_succ_self _⟩ = _
  rw [gateVal_eq (snoc C g) M C.size (Nat.lt_succ_self _), snoc_gate_last, gateMap_evalWith]
  exact evalWith_congr M g (fun x => snoc_gateVal_lt C g M x.val x.isLt)

theorem snoc_isComp_lt (C : Circuit σ) (g : Gate σ (Fin C.size)) (i : ℕ) (h : i < C.size) :
    ((snoc C g).gate ⟨i, Nat.lt_succ_of_lt h⟩).isComp = (C.gate ⟨i, h⟩).isComp :=
  congrArg Gate.isComp (snoc_gate_lt C g i h)

theorem snoc_isComp_last (C : Circuit σ) (g : Gate σ (Fin C.size)) :
    ((snoc C g).gate ⟨C.size, Nat.lt_succ_self _⟩).isComp = g.isComp := by
  rw [snoc_gate_last, gateMap_isComp]

/-- Appending a gate adds one composition gate exactly when the gate is a composition. -/
theorem snoc_numCompGates (C : Circuit σ) (g : Gate σ (Fin C.size)) :
    (snoc C g).numCompGates = C.numCompGates + (if g.isComp = true then 1 else 0) := by
  unfold Circuit.numCompGates
  rw [Finset.card_filter, Finset.card_filter]
  show (∑ i : Fin (C.size + 1), if ((snoc C g).gate i).isComp = true then 1 else 0) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show ((snoc C g).gate (Fin.castSucc i)).isComp = (C.gate i).isComp from
      snoc_isComp_lt C g i.val i.isLt]
  · rw [show ((snoc C g).gate (Fin.last C.size)).isComp = g.isComp from snoc_isComp_last C g]

/-- Appending the gates of a term to a circuit `C`: the result extends `C`, its output computes
the term, and the number of composition gates grows by the number of compositions of the term. -/
theorem term_to_circuit_aux (T : Term σ) : ∀ C : Circuit σ, ∃ C' : Circuit σ,
    ∃ hle : C.size ≤ C'.size,
      (∀ (D : Type) (M : σ → D → D → Prop) (i : Fin C.size),
        C'.gateVal M ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = C.gateVal M i) ∧
      (∀ (D : Type) (M : σ → D → D → Prop), C'.eval M = T.eval M) ∧
      C'.numCompGates = C.numCompGates + T.numComp := by
  induction T with
  | rel R =>
    intro C
    refine ⟨snoc C (Gate.rel R), Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C (Gate.rel R) M
    · exact snoc_numCompGates C (Gate.rel R)
  | zero =>
    intro C
    refine ⟨snoc C Gate.zero, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C Gate.zero M
    · exact snoc_numCompGates C Gate.zero
  | one =>
    intro C
    refine ⟨snoc C Gate.one, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C Gate.one M
    · exact snoc_numCompGates C Gate.one
  | id =>
    intro C
    refine ⟨snoc C Gate.id, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C Gate.id M
    · exact snoc_numCompGates C Gate.id
  | union T S ihT ihS =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ihT C
    obtain ⟨C₂, hle₂, hpre₂, hev₂, hnum₂⟩ := ihS C₁
    refine ⟨snoc C₂ (Gate.union ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ C₂.output),
      le_trans hle₁ (le_trans hle₂ (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₂ _ M i.val (lt_of_lt_of_le i.isLt (le_trans hle₁ hle₂))).trans
        ((hpre₂ D M ⟨i.val, lt_of_lt_of_le i.isLt hle₁⟩).trans (hpre₁ D M i))
    · intro D M
      have eT : C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ = T.eval M :=
        (hpre₂ D M C₁.output).trans (hev₁ D M)
      have eS : C₂.gateVal M C₂.output = S.eval M := hev₂ D M
      refine (snoc_eval C₂ _ M).trans ?_
      show (fun a b => C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ a b ∨
        C₂.gateVal M C₂.output a b) = fun a b => T.eval M a b ∨ S.eval M a b
      rw [eT, eS]
    · rw [snoc_numCompGates, hnum₂, hnum₁]
      show C.numCompGates + T.numComp + S.numComp + 0 = C.numCompGates + (T.numComp + S.numComp)
      omega
  | inter T S ihT ihS =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ihT C
    obtain ⟨C₂, hle₂, hpre₂, hev₂, hnum₂⟩ := ihS C₁
    refine ⟨snoc C₂ (Gate.inter ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ C₂.output),
      le_trans hle₁ (le_trans hle₂ (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₂ _ M i.val (lt_of_lt_of_le i.isLt (le_trans hle₁ hle₂))).trans
        ((hpre₂ D M ⟨i.val, lt_of_lt_of_le i.isLt hle₁⟩).trans (hpre₁ D M i))
    · intro D M
      have eT : C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ = T.eval M :=
        (hpre₂ D M C₁.output).trans (hev₁ D M)
      have eS : C₂.gateVal M C₂.output = S.eval M := hev₂ D M
      refine (snoc_eval C₂ _ M).trans ?_
      show (fun a b => C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ a b ∧
        C₂.gateVal M C₂.output a b) = fun a b => T.eval M a b ∧ S.eval M a b
      rw [eT, eS]
    · rw [snoc_numCompGates, hnum₂, hnum₁]
      show C.numCompGates + T.numComp + S.numComp + 0 = C.numCompGates + (T.numComp + S.numComp)
      omega
  | compl T ih =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ih C
    refine ⟨snoc C₁ (Gate.compl C₁.output), le_trans hle₁ (Nat.le_succ _), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₁ _ M i.val (lt_of_lt_of_le i.isLt hle₁)).trans (hpre₁ D M i)
    · intro D M
      have eT : C₁.gateVal M C₁.output = T.eval M := hev₁ D M
      refine (snoc_eval C₁ _ M).trans ?_
      show (fun a b => ¬ C₁.gateVal M C₁.output a b) = fun a b => ¬ T.eval M a b
      rw [eT]
    · rw [snoc_numCompGates, hnum₁]
      rfl
  | conv T ih =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ih C
    refine ⟨snoc C₁ (Gate.conv C₁.output), le_trans hle₁ (Nat.le_succ _), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₁ _ M i.val (lt_of_lt_of_le i.isLt hle₁)).trans (hpre₁ D M i)
    · intro D M
      have eT : C₁.gateVal M C₁.output = T.eval M := hev₁ D M
      refine (snoc_eval C₁ _ M).trans ?_
      show (fun a b => C₁.gateVal M C₁.output b a) = fun a b => T.eval M b a
      rw [eT]
    · rw [snoc_numCompGates, hnum₁]
      rfl
  | comp T S ihT ihS =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ihT C
    obtain ⟨C₂, hle₂, hpre₂, hev₂, hnum₂⟩ := ihS C₁
    refine ⟨snoc C₂ (Gate.comp ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ C₂.output),
      le_trans hle₁ (le_trans hle₂ (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₂ _ M i.val (lt_of_lt_of_le i.isLt (le_trans hle₁ hle₂))).trans
        ((hpre₂ D M ⟨i.val, lt_of_lt_of_le i.isLt hle₁⟩).trans (hpre₁ D M i))
    · intro D M
      have eT : C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ = T.eval M :=
        (hpre₂ D M C₁.output).trans (hev₁ D M)
      have eS : C₂.gateVal M C₂.output = S.eval M := hev₂ D M
      refine (snoc_eval C₂ _ M).trans ?_
      show (fun a b => ∃ c, C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ a c ∧
        C₂.gateVal M C₂.output c b) = fun a b => ∃ c, T.eval M a c ∧ S.eval M c b
      rw [eT, eS]
    · rw [snoc_numCompGates, hnum₂, hnum₁]
      show C.numCompGates + T.numComp + S.numComp + 1 =
        C.numCompGates + (T.numComp + S.numComp + 1)
      omega

/-- **A term is a circuit without sharing**, in the form of the platform statement. -/
theorem term_to_circuit_main {σ : Type*} (T : Term σ) :
    ∃ C : Circuit σ, (∀ (D : Type) (M : σ → D → D → Prop), C.eval M = T.eval M) ∧
      C.numCompGates = T.numComp := by
  obtain ⟨C, -, -, hev, hnum⟩ :=
    term_to_circuit_aux T (⟨1, fun _ => Gate.zero, ⟨0, Nat.one_pos⟩⟩ : Circuit σ)
  refine ⟨C, hev, ?_⟩
  have h0 : (⟨1, fun _ => Gate.zero, ⟨0, Nat.one_pos⟩⟩ : Circuit σ).numCompGates = 0 := by
    unfold Circuit.numCompGates
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact Bool.false_ne_true
  rw [hnum, h0, zero_add]

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.Theorem11 ====================

section

/-!
# Theorem 1.1: exponential lower bounds

Uezato–Nakamura, arXiv:2609.26778, Theorem 1.1, p. 2, proved on p. 22: every CoR circuit and
every CoR term that agrees with `G_k` on all finite nonempty structures has at least `2^(k-1)`
compositions.

The reference structure is taken on the explicit two-witness colouring of `Coloring.lean`. Each
of the `2^k` colours gives a test (Lemma 3.6), so the fold of each colour is noticed by some
composition gate (Lemma 3.4), and a composition gate notices at most two folds (Lemma 3.5).
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

theorem two_pow_eq (k : ℕ) (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, mul_comm]

/-- Gate `i` of `C` is a composition gate that notices the fold of `lam` at the hub `h`, on the
reference structure of the colouring `χ`. -/
def NoticesAt {V : Type*} [DecidableEq V] {k : ℕ} (χ : Sym2 V → Finset (Fin k)) (h : V)
    (C : Circuit (GSym k)) (i : Fin C.size) (lam : Finset (Fin k)) : Prop :=
  ∃ x y : Fin i, C.gate i = Gate.comp x y ∧
    NoticesComp χ h lam (C.gateVal (refGk χ) ⟨x.val, x.isLt.trans i.isLt⟩)
      (C.gateVal (refGk χ) ⟨y.val, y.isLt.trans i.isLt⟩)

/-- The circuit half of Theorem 1.1. -/
theorem circuit_bound (k : ℕ) (hk : 1 ≤ k) (C : Circuit (GSym k))
    (hC : ∀ (D : Type) [Fintype D] [Nonempty D] (M : GSym k → D → D → Prop),
      C.eval M = Gk k M) :
    2 ^ (k - 1) ≤ C.numCompGates := by
  classical
  obtain ⟨V, hfin, χ, hχ, a₀, b₀, hab⟩ := exists_twoWitness (Finset (Fin k))
  have : Fintype V := hfin
  have : Nonempty V := ⟨a₀⟩
  have hM₀ : ∀ r, ColorDet χ (refGk χ r) := refGk_colorDet χ
  have hcd : ∀ (n : ℕ) (hn : n < C.size), ColorDet χ (C.gateVal (refGk χ) ⟨n, hn⟩) :=
    gateVal_colorDet hχ C (refGk χ) hM₀
  -- the fold of every colour is noticed by some composition gate
  have key : ∀ lam : Finset (Fin k), ∃ i : Fin C.size, NoticesAt χ a₀ C i lam := by
    intro lam
    by_contra hcon
    have hno : ∀ (i : Fin C.size) (x y : Fin i), C.gate i = Gate.comp x y →
        ¬ NoticesComp χ a₀ lam (C.gateVal (refGk χ) ⟨x.val, x.isLt.trans i.isLt⟩)
          (C.gateVal (refGk χ) ⟨y.val, y.isLt.trans i.isLt⟩) :=
      fun i x y hg hn => hcon ⟨i, x, y, hg, hn⟩
    have h34 := (lemma_3_4_main χ hχ a₀ lam C (refGk χ) hM₀ hno).2
    obtain ⟨v, hva, hv⟩ := tw_color hχ hab lamᶜ
    have hc : lamᶜ ≠ lam := compl_ne_self hk lam
    have hl : lab (fold χ a₀ lam) a₀ v = lab χ a₀ v := by
      rw [lab_of_ne _ (Ne.symm hva), lab_of_ne χ (Ne.symm hva),
        fold_of_ne χ a₀ lam (by rw [hv]; exact hc)]
    have hiff := h34 a₀ v hl
    rw [hC V (refGk χ), hC V (fun r => predict χ a₀ lam (refGk χ r))] at hiff
    exact gk_fold_not hk χ a₀ lam hv (hiff.mpr (gk_ref hχ (Ne.symm hva)))
  -- a gate notices at most two folds
  have hN : ∀ i : Fin C.size,
      (Finset.univ.filter (fun lam => NoticesAt χ a₀ C i lam)).card ≤ 2 := by
    intro i
    by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc, hab', hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hcon)
    obtain ⟨x, y, hg, hna⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨x', y', hg', hnb⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨x'', y'', hg'', hnc⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨rfl, rfl⟩ := Gate.comp.inj (hg.symm.trans hg')
    obtain ⟨rfl, rfl⟩ := Gate.comp.inj (hg.symm.trans hg'')
    have hX := hcd x.val (x.isLt.trans i.isLt)
    have hY := hcd y.val (y.isLt.trans i.isLt)
    exact three_conditions hab' hac hbc (notices_imp hχ a₀ hX hY a hna)
      (notices_imp hχ a₀ hX hY b hnb) (notices_imp hχ a₀ hX hY c hnc)
  -- only composition gates notice folds
  have hcover : (Finset.univ : Finset (Finset (Fin k))) ⊆
      (Finset.univ.filter (fun i : Fin C.size => (C.gate i).isComp = true)).biUnion
        (fun i => Finset.univ.filter (fun lam => NoticesAt χ a₀ C i lam)) := by
    intro lam _
    obtain ⟨i, x, y, hg, hn⟩ := key lam
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hg, hn⟩⟩
    exact (congrArg Gate.isComp hg).trans rfl
  have hcount : 2 ^ k ≤ 2 * C.numCompGates := by
    calc 2 ^ k = (Finset.univ : Finset (Finset (Fin k))).card := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      _ ≤ ((Finset.univ.filter (fun i : Fin C.size => (C.gate i).isComp = true)).biUnion
            (fun i => Finset.univ.filter (fun lam => NoticesAt χ a₀ C i lam))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin C.size => (C.gate i).isComp = true),
            (Finset.univ.filter (fun lam => NoticesAt χ a₀ C i lam)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin C.size => (C.gate i).isComp = true), 2 :=
          Finset.sum_le_sum (fun i _ => hN i)
      _ = 2 * C.numCompGates := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rfl
  rw [two_pow_eq k hk] at hcount
  exact Nat.le_of_mul_le_mul_left hcount (by norm_num)

/-- **Theorem 1.1** in the form of the platform statement. -/
theorem theorem_1_1_main (k : ℕ) (hk : 1 ≤ k) :
    (∀ C : Circuit (GSym k),
      (∀ (D : Type) [Fintype D] [Nonempty D] (M : GSym k → D → D → Prop),
        C.eval M = Gk k M) →
      2 ^ (k - 1) ≤ C.numCompGates) ∧
    (∀ T : Term (GSym k),
      (∀ (D : Type) [Fintype D] [Nonempty D] (M : GSym k → D → D → Prop),
        T.eval M = Gk k M) →
      2 ^ (k - 1) ≤ T.numComp) := by
  refine ⟨fun C hC => circuit_bound k hk C hC, ?_⟩
  intro T hT
  obtain ⟨C, hCe, hCn⟩ := term_to_circuit_main T
  rw [← hCn]
  apply circuit_bound k hk C
  intro D _ _ M
  rw [hCe D M]
  exact hT D M

end CoRSuccGap.Dev

end

-- ==================== the statement ====================

section

open CoRSuccGap

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ C : Circuit (GSym k),
      (∀ (D : Type) [Fintype D] [Nonempty D] (M : GSym k → D → D → Prop),
        C.eval M = Gk k M) →
      2 ^ (k - 1) ≤ C.numCompGates) ∧
    (∀ T : Term (GSym k),
      (∀ (D : Type) [Fintype D] [Nonempty D] (M : GSym k → D → D → Prop),
        T.eval M = Gk k M) →
      2 ^ (k - 1) ≤ T.numComp) :=
  CoRSuccGap.Dev.theorem_1_1_main k hk

end
