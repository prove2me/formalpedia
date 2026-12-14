-- Prove2me | solution 1 for QRandSelfRed.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:20:59.182803+00:00
-- url     : https://prove2.me/submissions/b699b497-2202-43d5-9e00-ea1c74695d67

import Definitions.hex_d9.hex_ea.Def_QRandSelfRed_BR

open Matrix
open QRandSelfRed

namespace P2M_5786c52b

lemma unifProb_eq {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold unifProb
  rw [Finset.filter_congr_decidable Finset.univ P (fun a => Classical.propDecidable (P a))]

lemma unifProb_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    unifProb (fun a => P (e a)) = unifProb P := by
  classical
  rw [unifProb_eq, unifProb_eq, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by intro a; simp)

lemma unifProb_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    unifProb (fun x : α × β => P x.1) = unifProb P := by
  classical
  rw [unifProb_eq, unifProb_eq]
  have h1 : (Finset.univ.filter (fun x : α × β => P x.1)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩; simp
  rw [h1, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hb : (Fintype.card β : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := β); positivity
  push_cast
  field_simp

lemma unifProb_pi {T : Type} [Fintype T] (R : ℕ) (P : T → Prop) :
    unifProb (fun f : Fin R → T => ∀ r, P (f r)) = (unifProb P) ^ R := by
  classical
  rw [unifProb_eq, unifProb_eq]
  have h1 : (Finset.univ.filter (fun f : Fin R → T => ∀ r, P (f r))) =
      Fintype.piFinset (fun _ : Fin R => Finset.univ.filter P) := by
    ext f; simp [Fintype.mem_piFinset]
  rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow]

lemma unifProb_not {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    unifProb (fun x => ¬ P x) = 1 - unifProb P := by
  classical
  rw [unifProb_eq, unifProb_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) P
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := α); positivity
  rw [Finset.card_univ] at h
  have h' : ((Finset.univ.filter (fun x => ¬ P x)).card : ℝ) =
      (Fintype.card α : ℝ) - (Finset.univ.filter P).card := by
    rw [← h]; push_cast; ring
  rw [h']
  field_simp

lemma unifProb_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    unifProb P ≤ unifProb Q := by
  classical
  rw [unifProb_eq, unifProb_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun a _ => h a))

lemma unifProb_le_one {α : Type} [Fintype α] (P : α → Prop) : unifProb P ≤ 1 := by
  classical
  rw [unifProb_eq]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

variable {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}

lemma exists_alpha (V : Submodule 𝔽 (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    (v : Fin n → 𝔽) (hv : v ∈ WG V G) : ∃ α : Fin G.length → 𝔽, v - wAlpha G α ∈ V := by
  unfold WG at hv
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
  have hset : {g | ∃ h, (g, h) ∈ G} = Set.range (fun i : Fin G.length => (G.get i).1) := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨h, hmem⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      exact ⟨i, by rw [hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(G.get i).2, by rw [Prod.mk.eta]; exact List.get_mem _ _⟩
  rw [hset] at hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝔽).mp hz
  refine ⟨c, ?_⟩
  have : wAlpha G c = z := hc
  rw [this, ← hyz, add_sub_cancel_right]
  exact hy

/-- The BR success event for a single trial. -/
def brEvent (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) {t : ℕ}
    (u : Fin n → 𝔽) (ab : (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽)) : Prop :=
  (∀ i, ab.1 i ∈ goodSet M O) ∧ (∀ i, ab.2 i ∈ goodSet M O) ∧ brLast ab.1 ab.2 u ∈ goodSet M O

/-- Splitting a table into the `α₀`-slice (as `R` independent trials) and the rest. -/
def splitEquiv {d t R : ℕ} (α₀ : Fin d → 𝔽) :
    Table 𝔽 n d t R ≃ (Fin R → (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽)) ×
      ({α : Fin d → 𝔽 // α ≠ α₀} → Fin R × (Fin t ⊕ Fin (t - 1)) × Fin n → 𝔽) where
  toFun Ω := (fun r => (Ω.a α₀ r, Ω.b α₀ r), fun α p => Ω (α.1, p))
  invFun x := fun i => if h : i.1 = α₀ then
      Sum.elim (fun k => (x.1 i.2.1).1 k) (fun k => (x.1 i.2.1).2 k) i.2.2.1 i.2.2.2
    else x.2 ⟨i.1, h⟩ i.2
  left_inv Ω := by
    funext ⟨α, r, s, j⟩
    by_cases h : α = α₀
    · subst h; cases s <;> simp [Table.a, Table.b]
    · simp [h]
  right_inv x := by
    obtain ⟨f, g⟩ := x
    refine Prod.ext ?_ ?_
    · funext r
      refine Prod.ext ?_ ?_
      · funext k j; simp [Table.a]
      · funext k j; simp [Table.b]
    · funext ⟨α, hα⟩ p
      simp [hα]

lemma candidate_eq {t R : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽))
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (hG : Certified M G) (v : Fin n → 𝔽)
    (Ω : Table 𝔽 n G.length t R) (α₀ : Fin G.length → 𝔽) (r : Fin R)
    (hE : brEvent M O (v - wAlpha G α₀) (Ω.a α₀ r, Ω.b α₀ r)) :
    candidate O G Ω v α₀ r = M *ᵥ v := by
  obtain ⟨ha, hb, hl⟩ := hE
  simp only [goodSet, Set.mem_setOf_eq] at ha hb hl
  unfold candidate brSample
  have hh : hAlpha G α₀ = M *ᵥ wAlpha G α₀ := by
    unfold hAlpha wAlpha
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hG (G.get i) (List.get_mem _ _)]
  rw [hh, hl]
  simp only [ha, hb]
  unfold brLast
  simp only [Matrix.mulVec_sub, Matrix.mulVec_sum]
  abel

end P2M_5786c52b

open P2M_5786c52b in
theorem solution {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n t R : ℕ} (ht : 1 ≤ t)
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (V : Submodule 𝔽 (Fin n → 𝔽)) (hV : BRSampling M O ε t V)
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (hG : Certified M G) (v : Fin n → 𝔽)
    (hv : v ∈ WG V G) :
    unifProb (fun Ω : Table 𝔽 n G.length t R => M *ᵥ v ∈ candList O G Ω v) ≥
      1 - (1 - ε ^ (2 * t + 1)) ^ R := by
  obtain ⟨α₀, hα₀⟩ := exists_alpha V G v hv
  set u := v - wAlpha G α₀ with hu_def
  have hp : unifProb (brEvent (t := t) M O u) ≥ ε ^ (2 * t + 1) := hV u hα₀
  let E : Table 𝔽 n G.length t R → Prop :=
    fun Ω => ∃ r, brEvent (t := t) M O u ((splitEquiv (R := R) (t := t) α₀ Ω).1 r)
  have hsub : ∀ Ω, E Ω → M *ᵥ v ∈ candList O G Ω v := by
    rintro Ω ⟨r, hr⟩
    unfold candList
    rw [List.mem_map]
    refine ⟨(α₀, r), ?_, ?_⟩
    · unfold pairList; simp
    · exact candidate_eq M O G hG v Ω α₀ r hr
  have hE : unifProb E = 1 - (1 - unifProb (brEvent (t := t) M O u)) ^ R := by
    have h1 : unifProb E = 1 - unifProb (fun Ω => ¬ E Ω) := by
      rw [unifProb_not]; ring
    rw [h1]
    congr 1
    have h2 : (fun Ω => ¬ E Ω) = (fun Ω => (fun x : (Fin R → (Fin t → Fin n → 𝔽) ×
        (Fin (t - 1) → Fin n → 𝔽)) ×
        ({α : Fin G.length → 𝔽 // α ≠ α₀} → Fin R × (Fin t ⊕ Fin (t - 1)) × Fin n → 𝔽) =>
          ∀ r, ¬ brEvent (t := t) M O u (x.1 r)) (splitEquiv α₀ Ω)) := by
      funext Ω; simp only [E, not_exists]
    have h3 := unifProb_equiv (splitEquiv (R := R) (t := t) α₀)
      (fun x : (Fin R → (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽)) ×
        ({α : Fin G.length → 𝔽 // α ≠ α₀} → Fin R × (Fin t ⊕ Fin (t - 1)) × Fin n → 𝔽) =>
          ∀ r, ¬ brEvent (t := t) M O u (x.1 r))
    have h4 := unifProb_fst
      (β := {α : Fin G.length → 𝔽 // α ≠ α₀} → Fin R × (Fin t ⊕ Fin (t - 1)) × Fin n → 𝔽)
      (fun f : Fin R → (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽) =>
        ∀ r, ¬ brEvent (t := t) M O u (f r))
    have h5 := unifProb_pi R (fun ab : (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽) =>
        ¬ brEvent (t := t) M O u ab)
    rw [h2, h3, h4, h5, unifProb_not]
  have hp1 := unifProb_le_one (brEvent (t := t) M O u)
  have hpow : (1 - unifProb (brEvent (t := t) M O u)) ^ R ≤ (1 - ε ^ (2 * t + 1)) ^ R :=
    pow_le_pow_left₀ (by linarith) (by linarith) R
  have hfinal : 1 - (1 - ε ^ (2 * t + 1)) ^ R ≤ unifProb E := by
    rw [hE]; linarith
  exact le_trans hfinal (unifProb_mono hsub)
