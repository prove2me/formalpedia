-- Prove2me | solution 1 for RoundOptVSS.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:02:06.355155+00:00
-- url     : https://prove2.me/submissions/39f653ca-58df-4b09-bc50-0654deb7d182

import Mathlib
import Definitions.hex_ae.hex_ee.Def_RoundOptVSS_PackedIC

section
open scoped Polynomial ENNReal
open Polynomial Classical



namespace RoundOptVSS.Dev.P53

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem norm_of_mem (I : ICParams 𝔽) {α : 𝔽} (hα : α ∈ I.A) (y z : 𝔼) :
    norm I (some (algebraMap 𝔽 𝔼 α, y, z)) = (algebraMap 𝔽 𝔼 α, y, z) := by
  unfold norm
  exact if_pos ⟨α, hα, rfl⟩

theorem natDegree_cp (I : ICParams 𝔽) (d : 𝔽) (F G : 𝔼[X]) (hF : F.natDegree ≤ I.δ)
    (hG : G.natDegree ≤ I.δ) : (C (algebraMap 𝔽 𝔼 d) * F + G).natDegree ≤ I.δ := by
  refine (natDegree_add_le _ _).trans (max_le ?_ hG)
  exact (natDegree_C_mul_le _ _).trans hF

theorem p1 (I : ICParams 𝔽) (F G : 𝔼[X]) (hF : F.natDegree ≤ I.δ) (hG : G.natDegree ≤ I.δ)
    (d : 𝔽ˣ) (α : 𝔽) (hα : α ∈ I.A) :
    senderFinish I (val I F) F G (holderCheckpoint (d : 𝔽) F G) = .ok ∧
      Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) (some (senderKey α F G)) := by
  have hcp : CpValid I (holderCheckpoint (d : 𝔽) F G) :=
    ⟨d.ne_zero, natDegree_cp I _ F G hF hG⟩
  refine ⟨?_, ⟨hF, rfl⟩, hcp, Or.inl ?_⟩
  · unfold senderFinish; rw [if_pos ⟨hcp, rfl⟩]
  · unfold senderKey; rw [norm_of_mem I hα]

theorem p2 (I : ICParams 𝔽) (x : Fin I.h → 𝔼) (F G : 𝔼[X]) (cp : 𝔽 × 𝔼[X]) :
    senderFinish I x F G cp = .ok ∨ senderFinish I x F G cp = .fail x := by
  unfold senderFinish; split_ifs <;> simp


theorem p3_sub (I : ICParams 𝔽) (F G : 𝔼[X]) (hF : F.natDegree ≤ I.δ) (hG : G.natDegree ≤ I.δ)
    (k : Option (ICKey 𝔼)) :
    Subsingleton {d : 𝔽ˣ | ¬ Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) k} := by
  constructor
  rintro ⟨d1, h1⟩ ⟨d2, h2⟩
  have key : ∀ d : 𝔽ˣ, ¬ Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) k →
      F.eval (norm I k).1 ≠ (norm I k).2.1 ∧
      algebraMap 𝔽 𝔼 d * F.eval (norm I k).1 + G.eval (norm I k).1 =
        algebraMap 𝔽 𝔼 d * (norm I k).2.1 + (norm I k).2.2 := by
    intro d hd
    have hcp : CpValid I (holderCheckpoint (d : 𝔽) F G) := ⟨d.ne_zero, natDegree_cp I _ F G hF hG⟩
    by_contra hcon
    apply hd
    refine ⟨⟨hF, rfl⟩, hcp, ?_⟩
    by_cases h : F.eval (norm I k).1 = (norm I k).2.1
    · exact Or.inl h
    · right
      intro heq
      apply hcon
      refine ⟨h, ?_⟩
      simpa [holderCheckpoint] using heq
  obtain ⟨a1, e1⟩ := key d1 h1
  obtain ⟨-, e2⟩ := key d2 h2
  have : (algebraMap 𝔽 𝔼 d1 - algebraMap 𝔽 𝔼 d2) * (F.eval (norm I k).1 - (norm I k).2.1) = 0 := by
    linear_combination e1 - e2
  rcases mul_eq_zero.1 this with h | h
  · apply Subtype.ext
    apply Units.ext
    exact (algebraMap 𝔽 𝔼).injective (sub_eq_zero.1 h)
  · exact absurd (sub_eq_zero.1 h) a1

theorem p3 (I : ICParams 𝔽) (F G : 𝔼[X]) (hF : F.natDegree ≤ I.δ) (hG : G.natDegree ≤ I.δ)
    (k : Option (ICKey 𝔼)) :
    (PMF.uniformOfFintype 𝔽ˣ).toOuterMeasure
          {d | ¬ Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) k} ≤
        ((Fintype.card 𝔽 : ℝ≥0∞) - 1)⁻¹ := by
  have hsub := p3_sub I F G hF hG k
  have hM := PMF.toOuterMeasure_uniformOfFintype_apply (α := 𝔽ˣ)
    {d : 𝔽ˣ | ¬ Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) k}
  rw [hM]
  have h1 : Fintype.card {d : 𝔽ˣ | ¬ Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) k} ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.2 hsub
  have h2 : Fintype.card 𝔽ˣ = Fintype.card 𝔽 - 1 := by
    have := Fintype.card_eq_card_units_add_one (α := 𝔽); omega
  have hpos : 1 ≤ Fintype.card 𝔽 := Fintype.card_pos
  have h3 : ((Fintype.card 𝔽 : ℝ≥0∞) - 1) = ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.natCast_sub]; simp
  rw [h2, h3, div_eq_mul_inv]
  calc _ ≤ (1 : ℝ≥0∞) * ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        gcongr; exact_mod_cast h1
    _ = _ := one_mul _

theorem roots_card (I : ICParams 𝔽) (F P : 𝔼[X]) (hF : F.natDegree ≤ I.δ) (hP : P.natDegree ≤ I.δ)
    (hne : P ≠ F) :
    (I.A.filter fun α => P.eval (algebraMap 𝔽 𝔼 α) = F.eval (algebraMap 𝔽 𝔼 α)).card ≤ I.δ := by
  have hne' : P - F ≠ 0 := sub_ne_zero.2 hne
  calc _ ≤ (P - F).roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun α => algebraMap 𝔽 𝔼 α)
        · intro α hα
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hα
          simp [Multiset.mem_toFinset, mem_roots hne', hα.2]
        · intro a _ b _ h; exact (algebraMap 𝔽 𝔼).injective h
    _ ≤ (P - F).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P - F).natDegree := card_roots' _
    _ ≤ I.δ := (natDegree_sub_le _ _).trans (max_le hP hF)

theorem p4_core (I : ICParams 𝔽) (F G : 𝔼[X]) (cp : 𝔽 × 𝔼[X]) (x' : Fin I.h → 𝔼) (P : 𝔼[X])
    {α : 𝔽} (hα : α ∈ I.A) (hok : senderFinish I (val I F) F G cp = .ok)
    (hacc : Accepts I x' P cp (some (senderKey α F G))) :
    P.eval (algebraMap 𝔽 𝔼 α) = F.eval (algebraMap 𝔽 𝔼 α) := by
  unfold senderFinish at hok
  split_ifs at hok with h
  · obtain ⟨-, -, h2⟩ := hacc
    unfold senderKey at h2
    rw [norm_of_mem I hα] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exfalso; apply h2; rw [h.2]; simp

theorem measure_le (I : ICParams 𝔽) (hA : I.A.Nonempty) (S : Set 𝔽) [DecidablePred (· ∈ S)]
    (hS : (I.A.filter fun α => α ∈ S).card ≤ I.δ) :
    (PMF.uniformOfFinset I.A hA).toOuterMeasure S ≤ (I.δ : ℝ≥0∞) / I.A.card := by
  rw [PMF.toOuterMeasure_uniformOfFinset_apply]
  refine ENNReal.div_le_div_right ?_ _
  have h2 := (Nat.cast_le (α := ℝ≥0∞)).2 hS
  convert h2 using 1
  · rfl
  · congr 2
    ext x; simp

theorem bound_of (I : ICParams 𝔽) (F P : 𝔼[X]) (hF : F.natDegree ≤ I.δ) (hne : P ≠ F)
    (S : Set 𝔽) [DecidablePred (· ∈ S)]
    (hS : ∀ α ∈ I.A, α ∈ S → P.eval (algebraMap 𝔽 𝔼 α) = F.eval (algebraMap 𝔽 𝔼 α) ∧
      P.natDegree ≤ I.δ) :
    (I.A.filter fun α => α ∈ S).card ≤ I.δ := by
  rcases Finset.eq_empty_or_nonempty (I.A.filter fun α => α ∈ S) with h | ⟨α, hα⟩
  · rw [h]; simp
  · simp only [Finset.mem_filter] at hα
    refine le_trans (Finset.card_le_card ?_) (roots_card I F P hF (hS α hα.1 hα.2).2 hne)
    intro β hβ
    simp only [Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, (hS β hβ.1 hβ.2).1⟩

theorem p4 (I : ICParams 𝔽) (hI : I.Standing) (F G : 𝔼[X]) (hF : F.natDegree ≤ I.δ)
    (hG : G.natDegree ≤ I.δ) (cp : 𝔽 × 𝔼[X]) (x' : Fin I.h → 𝔼) (P : 𝔼[X]) :
    (PMF.uniformOfFinset I.A ⟨I.α0, hI.α0_mem⟩).toOuterMeasure
            {α | senderFinish I (val I F) F G cp = .ok ∧ x' ≠ val I F ∧
              Accepts I x' P cp (some (senderKey α F G))} ≤ (I.δ : ℝ≥0∞) / I.A.card ∧
        (P ≠ F → (PMF.uniformOfFinset I.A ⟨I.α0, hI.α0_mem⟩).toOuterMeasure
            {α | senderFinish I (val I F) F G cp = .ok ∧
              Accepts I x' P cp (some (senderKey α F G))} ≤ (I.δ : ℝ≥0∞) / I.A.card) := by
  constructor
  · apply measure_le
    by_cases hne : P = F
    · refine le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le _)
      apply Finset.filter_eq_empty_iff.2
      rintro α - ⟨-, hx, hacc⟩
      exact hx (by have := hacc.1.2; subst hne; exact this.symm)
    · refine bound_of I F P hF hne _ ?_
      rintro α hα ⟨hok, -, hacc⟩
      exact ⟨p4_core I F G cp x' P hα hok hacc, hacc.1.1⟩
  · intro hne
    apply measure_le
    refine bound_of I F P hF hne _ ?_
    rintro α hα ⟨hok, hacc⟩
    exact ⟨p4_core I F G cp x' P hα hok hacc, hacc.1.1⟩

theorem p6 (I : ICParams 𝔽) (hI : I.Standing) (ht : 1 ≤ I.t) :
    max ((Fintype.card 𝔽 : ℝ≥0∞) - 1)⁻¹ ((I.δ : ℝ≥0∞) / I.A.card) =
      (I.δ : ℝ≥0∞) / I.A.card := by
  apply max_eq_right
  have hδ : 1 ≤ I.δ := by have := hI.h_pos; unfold ICParams.δ; omega
  have hApos : 0 < I.A.card := Finset.card_pos.2 ⟨I.α0, hI.α0_mem⟩
  have hAle : I.A.card ≤ Fintype.card 𝔽 - 1 := by
    have : I.A ⊆ Finset.univ.erase (0 : 𝔽) := by
      intro a ha
      simp only [ICParams.A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [ha.1]
    have := Finset.card_le_card this
    simpa [Finset.card_erase_of_mem] using this
  have hpos : 1 ≤ Fintype.card 𝔽 := Fintype.card_pos
  have h3 : ((Fintype.card 𝔽 : ℝ≥0∞) - 1) = ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.natCast_sub]; simp
  rw [h3, div_eq_mul_inv]
  calc ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (I.A.card : ℝ≥0∞)⁻¹ := by
        apply ENNReal.inv_le_inv.2; exact_mod_cast hAle
    _ = 1 * (I.A.card : ℝ≥0∞)⁻¹ := (one_mul _).symm
    _ ≤ _ := by gcongr; exact_mod_cast hδ

end RoundOptVSS.Dev.P53



namespace RoundOptVSS.Dev.P53

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem polyOf_coeff {k : ℕ} (c : Fin k → 𝔼) (j : ℕ) :
    (polyOf c).coeff j = if h : j < k then c ⟨j, h⟩ else 0 := by
  unfold polyOf
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j < k
  · rw [dif_pos h, Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      have : j ≠ (b : ℕ) := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ (b : ℕ) := fun e => h (e ▸ b.2)
    simp [this]

theorem natDegree_polyOf_le {k : ℕ} (c : Fin k → 𝔼) : (polyOf c).natDegree ≤ k - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [polyOf_coeff, dif_neg (by omega)]

theorem polyOf_coef (Q : 𝔼[X]) (k : ℕ) (hQ : Q.natDegree < k) :
    polyOf (fun i : Fin k => Q.coeff i) = Q := by
  ext j
  rw [polyOf_coeff]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end RoundOptVSS.Dev.P53

namespace RoundOptVSS.Dev.P53
variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem exists_E (I : ICParams 𝔽) (hI : I.Standing) {n : ℕ} (V : Finset (Fin n))
    (hV : V.card ≤ I.t) (α : Fin n → 𝔽) (hα : ∀ w, α w ∈ I.A) (v : Fin I.h → 𝔼) :
    ∃ E : 𝔼[X], E.natDegree ≤ I.δ ∧ val I E = v ∧
      ∀ w ∈ V, E.eval (algebraMap 𝔽 𝔼 (α w)) = 0 := by
  let s : Finset 𝔽 := Finset.univ.image I.β ∪ V.image α
  let r : 𝔽 → 𝔼 := fun a => ∑ r', if I.β r' = a then v r' else 0
  have hinj : Set.InjOn (fun a : 𝔽 => algebraMap 𝔽 𝔼 a) (s : Set 𝔽) :=
    fun a _ b _ h => (algebraMap 𝔽 𝔼).injective h
  have hrβ : ∀ r', r (I.β r') = v r' := by
    intro r'
    simp only [r]
    rw [Finset.sum_eq_single r']
    · simp
    · intro b _ hb
      have : I.β b ≠ I.β r' := fun e => hb (hI.β_inj e)
      simp [this]
    · simp
  have hrα : ∀ w ∈ V, r (α w) = 0 := by
    intro w _
    simp only [r]
    apply Finset.sum_eq_zero
    intro b _
    have : I.β b ≠ α w := by
      intro e
      have := (hα w)
      simp only [ICParams.A, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2 b e.symm
    simp [this]
  refine ⟨Lagrange.interpolate s (fun a : 𝔽 => algebraMap 𝔽 𝔼 a) r, ?_, ?_, ?_⟩
  · have hdeg := Lagrange.degree_interpolate_lt r hinj
    have hcard : s.card ≤ I.δ + 1 := by
      have h1 : (Finset.univ.image I.β).card ≤ I.h := by
        calc _ ≤ (Finset.univ : Finset (Fin I.h)).card := Finset.card_image_le
          _ = I.h := by simp
      have h2 : (V.image α).card ≤ I.t := Finset.card_image_le.trans hV
      have h3 : s.card ≤ (Finset.univ.image I.β).card + (V.image α).card :=
        Finset.card_union_le _ _
      have := hI.h_pos
      have hδ : I.δ = I.h + I.t - 1 := rfl
      omega
    by_contra hcon
    replace hcon := not_le.1 hcon
    have hne : Lagrange.interpolate s (fun a : 𝔽 => algebraMap 𝔽 𝔼 a) r ≠ 0 := by
      intro h0; rw [h0] at hcon; simp at hcon
    have := (Polynomial.natDegree_lt_iff_degree_lt hne).2 hdeg
    omega
  · funext r'
    unfold val
    rw [Lagrange.eval_interpolate_at_node r hinj (by simp [s]), hrβ]
  · intro w hw
    rw [Lagrange.eval_interpolate_at_node r hinj (by simp [s]; right; exact ⟨w, hw, rfl⟩), hrα w hw]

end RoundOptVSS.Dev.P53



namespace RoundOptVSS.Dev.P53

theorem map_unif_apply {α β : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty) (g : α → β)
    (b : β) :
    ((PMF.uniformOfFinset s hs).map g) b =
      ((s.filter fun a => g a = b).card : ℝ≥0∞) / s.card := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFinset_apply]
  have : ∀ a : α, (if b = g a then (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) else 0) =
      if a ∈ s.filter (fun a => g a = b) then (s.card : ℝ≥0∞)⁻¹ else 0 := by
    intro a
    by_cases h1 : b = g a <;> by_cases h2 : a ∈ s <;> simp [h1, h2, eq_comm]
  simp only [this]
  rw [Finset.sum_ite_mem]
  simp [div_eq_mul_inv]

theorem uniformOn_map_eq {α β : Type} [Fintype α] [Nonempty α] (s t : Finset α) (g : α → β)
    (i j : α → α) (hi : ∀ a ∈ s, i a ∈ t) (hj : ∀ b ∈ t, j b ∈ s)
    (lij : ∀ a ∈ s, j (i a) = a) (rij : ∀ b ∈ t, i (j b) = b) (hg : ∀ a ∈ s, g (i a) = g a) :
    (uniformOn s).map g = (uniformOn t).map g := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact absurd (hj b hb) (by simp)
    subst this; rfl
  · have ht : t.Nonempty := by
      obtain ⟨a, ha⟩ := hs; exact ⟨i a, hi a ha⟩
    unfold uniformOn
    rw [dif_pos hs, dif_pos ht]
    ext b
    rw [map_unif_apply, map_unif_apply]
    have c1 : s.card = t.card := Finset.card_nbij' i j hi hj lij rij
    have c2 : (s.filter fun a => g a = b).card = (t.filter fun a => g a = b).card := by
      refine Finset.card_nbij' i j ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
        exact ⟨hi a ha.1, by rw [hg a ha.1]; exact ha.2⟩
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
        refine ⟨hj a ha.1, ?_⟩
        rw [← hg _ (hj a ha.1), rij a ha.1]; exact ha.2
      · intro a ha
        exact lij a (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
      · intro a ha
        exact rij a (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
    rw [c1, c2]

end RoundOptVSS.Dev.P53



namespace RoundOptVSS.Dev.P53

theorem comm3 {A D L γ : Type} (U : PMF A) (Pd : PMF D) (Pa : PMF L) (h : A → D → L → γ) :
    U.bind (fun p => Pd.bind fun d => Pa.map (h p d)) =
      Pd.bind fun d => Pa.bind fun a => U.map (fun p => h p d a) := by
  simp only [PMF.map]
  rw [PMF.bind_comm U Pd]
  congr 1; funext d
  rw [PMF.bind_comm U Pa]
  rfl

theorem bind_congr_support {A B : Type} (p : PMF A) (f g : A → PMF B)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [this]

end RoundOptVSS.Dev.P53
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

namespace RoundOptVSS.Dev.P53

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-- coefficient vector of a polynomial -/
noncomputable def coefs (k : ℕ) (Q : 𝔼[X]) : Fin k → 𝔼 := fun j => Q.coeff j

theorem coefs_polyOf {k : ℕ} (c : Fin k → 𝔼) : coefs k (polyOf c) = c := by
  funext j; simp [coefs, polyOf_coeff, j.2]

theorem polyOf_coefs {k : ℕ} (Q : 𝔼[X]) (h : Q.natDegree < k) : polyOf (coefs k Q) = Q :=
  polyOf_coef Q k h

theorem deg_polyOf (I : ICParams 𝔽) (c : Fin (I.δ + 1) → 𝔼) : (polyOf c).natDegree ≤ I.δ := by
  have := natDegree_polyOf_le c; omega

/-- shift of a pair of coefficient vectors by two polynomials -/
noncomputable def shift (I : ICParams 𝔽) (A B : 𝔼[X])
    (p : (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼)) :
    (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼) :=
  (coefs _ (polyOf p.1 + A), coefs _ (polyOf p.2 + B))

theorem shift_shift (I : ICParams 𝔽) (A B A' B' : 𝔼[X]) (hA : A'.natDegree ≤ I.δ)
    (hB : B'.natDegree ≤ I.δ) (hAA : A' + A = 0) (hBB : B' + B = 0)
    (p : (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼)) :
    shift I A B (shift I A' B' p) = p := by
  unfold shift
  simp only
  have h1 : polyOf (coefs (I.δ + 1) (polyOf p.1 + A')) = polyOf p.1 + A' :=
    polyOf_coefs _ (Nat.lt_succ_of_le
      ((natDegree_add_le (polyOf p.1) A').trans (max_le (deg_polyOf I p.1) hA)))
  have h2 : polyOf (coefs (I.δ + 1) (polyOf p.2 + B')) = polyOf p.2 + B' :=
    polyOf_coefs _ (Nat.lt_succ_of_le
      ((natDegree_add_le (polyOf p.2) B').trans (max_le (deg_polyOf I p.2) hB)))
  rw [h1, h2]
  have e1 : polyOf p.1 + A' + A = polyOf p.1 := by rw [add_assoc, hAA, add_zero]
  have e2 : polyOf p.2 + B' + B = polyOf p.2 := by rw [add_assoc, hBB, add_zero]
  rw [e1, e2, coefs_polyOf, coefs_polyOf]

theorem icLaw_map [Fintype 𝔼] (I : ICParams 𝔽) (n : ℕ) (x : Fin I.h → 𝔼) {γ : Type}
    (f : ((𝔽 × 𝔼[X]) × Finish 𝔼 I.h × (Fin n → ICKey 𝔼)) → γ) :
    (icLaw I n x).map f =
      (PMF.uniformOfFintype 𝔽ˣ).bind fun d =>
        (uniformOn (Fintype.piFinset fun _ : Fin n => I.A)).bind fun α =>
          (uniformOn (validPairs I x)).map fun p =>
            f (holderCheckpoint (d : 𝔽) (polyOf p.1) (polyOf p.2),
              senderFinish I x (polyOf p.1) (polyOf p.2)
                (holderCheckpoint (d : 𝔽) (polyOf p.1) (polyOf p.2)),
              fun w => senderKey (α w) (polyOf p.1) (polyOf p.2)) := by
  unfold icLaw
  simp only [PMF.map_bind, PMF.map_comp]
  exact comm3 _ _ _ (fun (p : (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼)) (d : 𝔽ˣ)
    (α : Fin n → 𝔽) => f (holderCheckpoint (d : 𝔽) (polyOf p.1) (polyOf p.2),
              senderFinish I x (polyOf p.1) (polyOf p.2)
                (holderCheckpoint (d : 𝔽) (polyOf p.1) (polyOf p.2)),
              fun w => senderKey (α w) (polyOf p.1) (polyOf p.2)))

theorem finish_ok (I : ICParams 𝔽) (x : Fin I.h → 𝔼) (d : 𝔽ˣ)
    (p : (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼)) :
    senderFinish I x (polyOf p.1) (polyOf p.2) (holderCheckpoint (d : 𝔽) (polyOf p.1) (polyOf p.2))
      = .ok := by
  unfold senderFinish
  rw [if_pos]
  refine ⟨⟨d.ne_zero, ?_⟩, rfl⟩
  refine (natDegree_add_le _ _).trans (max_le ?_ (deg_polyOf I _))
  exact (natDegree_C_mul_le _ _).trans (deg_polyOf I _)

theorem polyOf_shift1 (I : ICParams 𝔽) (A B : 𝔼[X]) (hA : A.natDegree ≤ I.δ)
    (p : (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼)) :
    polyOf (shift I A B p).1 = polyOf p.1 + A := by
  unfold shift
  apply polyOf_coefs
  exact Nat.lt_succ_of_le ((natDegree_add_le (polyOf p.1) A).trans (max_le (deg_polyOf I p.1) hA))

theorem polyOf_shift2 (I : ICParams 𝔽) (A B : 𝔼[X]) (hB : B.natDegree ≤ I.δ)
    (p : (Fin (I.δ + 1) → 𝔼) × (Fin (I.δ + 1) → 𝔼)) :
    polyOf (shift I A B p).2 = polyOf p.2 + B := by
  unfold shift
  apply polyOf_coefs
  exact Nat.lt_succ_of_le ((natDegree_add_le (polyOf p.2) B).trans (max_le (deg_polyOf I p.2) hB))

theorem val_add (I : ICParams 𝔽) (A B : 𝔼[X]) : val I (A + B) = val I A + val I B := by
  funext r; simp [val]

theorem p5 [Fintype 𝔼] (I : ICParams 𝔽) (hI : I.Standing) (n : ℕ) (x₀ x₁ : Fin I.h → 𝔼)
    (V : Finset (Fin n)) (hV : V.card ≤ I.t) :
    (icLaw I n x₀).map (fun o => (o.1, o.2.1, fun w : V => o.2.2 w)) =
      (icLaw I n x₁).map (fun o => (o.1, o.2.1, fun w : V => o.2.2 w)) := by
  rw [icLaw_map, icLaw_map]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  apply bind_congr_support
  intro α hα
  have hαA : ∀ w, α w ∈ I.A := by
    have hne : (Fintype.piFinset fun _ : Fin n => I.A).Nonempty :=
      ⟨fun _ => I.α0, Fintype.mem_piFinset.2 fun _ => hI.α0_mem⟩
    unfold uniformOn at hα
    rw [dif_pos hne, PMF.mem_support_uniformOfFinset_iff] at hα
    exact Fintype.mem_piFinset.1 hα
  obtain ⟨E, hEdeg, hEval, hEV⟩ := exists_E I hI V hV α hαA (fun r => x₁ r - x₀ r)
  simp only [finish_ok]
  have hdB : (-(C (algebraMap 𝔽 𝔼 (d : 𝔽)) * E)).natDegree ≤ I.δ := by
    rw [natDegree_neg]; exact (natDegree_C_mul_le _ _).trans hEdeg
  have hdB' : (C (algebraMap 𝔽 𝔼 (d : 𝔽)) * E).natDegree ≤ I.δ :=
    (natDegree_C_mul_le _ _).trans hEdeg
  have hnE : (-E).natDegree ≤ I.δ := by rw [natDegree_neg]; exact hEdeg
  have hvE : val I (-E) = fun r => x₀ r - x₁ r := by
    funext r
    have h := congrFun hEval r
    unfold val at h
    simp [val, h]
  apply uniformOn_map_eq (validPairs I x₀) (validPairs I x₁) _
    (shift I E (-(C (algebraMap 𝔽 𝔼 (d : 𝔽)) * E)))
    (shift I (-E) (C (algebraMap 𝔽 𝔼 (d : 𝔽)) * E))
  · intro p hp
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [polyOf_shift1 I _ _ hEdeg, val_add, hp, hEval]; funext r; simp
  · intro p hp
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [polyOf_shift1 I _ _ hnE, val_add, hp, hvE]; funext r; simp
  · intro p _
    exact shift_shift I _ _ _ _ hEdeg hdB (by simp) (by simp) p
  · intro p _
    exact shift_shift I _ _ _ _ hnE hdB' (by simp) (by simp) p
  · intro p _
    rw [polyOf_shift1 I _ _ hEdeg, polyOf_shift2 I _ _ hdB]
    congr 1
    · unfold holderCheckpoint; ext
      · rfl
      · ring
    · congr 1; funext w
      unfold senderKey
      simp [hEV w w.2]

end RoundOptVSS.Dev.P53
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

namespace RoundOptVSS

theorem chk_lemma_5_3 {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
    (I : ICParams 𝔽) (hI : I.Standing) (n : ℕ) :
    (∀ F G : 𝔼[X], F.natDegree ≤ I.δ → G.natDegree ≤ I.δ → ∀ d : 𝔽ˣ, ∀ α ∈ I.A,
      senderFinish I (val I F) F G (holderCheckpoint (d : 𝔽) F G) = .ok ∧
        Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) (some (senderKey α F G))) ∧
    (∀ (x : Fin I.h → 𝔼) (F G : 𝔼[X]) (cp : 𝔽 × 𝔼[X]),
      senderFinish I x F G cp = .ok ∨ senderFinish I x F G cp = .fail x) ∧
    (∀ F G : 𝔼[X], F.natDegree ≤ I.δ → G.natDegree ≤ I.δ → ∀ k : Option (ICKey 𝔼),
      (PMF.uniformOfFintype 𝔽ˣ).toOuterMeasure
          {d | ¬ Accepts I (val I F) F (holderCheckpoint (d : 𝔽) F G) k} ≤
        ((Fintype.card 𝔽 : ℝ≥0∞) - 1)⁻¹) ∧
    (∀ F G : 𝔼[X], F.natDegree ≤ I.δ → G.natDegree ≤ I.δ →
      ∀ (cp : 𝔽 × 𝔼[X]) (x' : Fin I.h → 𝔼) (P : 𝔼[X]),
        (PMF.uniformOfFinset I.A ⟨I.α0, hI.α0_mem⟩).toOuterMeasure
            {α | senderFinish I (val I F) F G cp = .ok ∧ x' ≠ val I F ∧
              Accepts I x' P cp (some (senderKey α F G))} ≤ (I.δ : ℝ≥0∞) / I.A.card ∧
        (P ≠ F → (PMF.uniformOfFinset I.A ⟨I.α0, hI.α0_mem⟩).toOuterMeasure
            {α | senderFinish I (val I F) F G cp = .ok ∧
              Accepts I x' P cp (some (senderKey α F G))} ≤ (I.δ : ℝ≥0∞) / I.A.card)) ∧
    (∀ (x₀ x₁ : Fin I.h → 𝔼) (V : Finset (Fin n)), V.card ≤ I.t →
      (icLaw I n x₀).map (fun o => (o.1, o.2.1, fun w : V => o.2.2 w)) =
        (icLaw I n x₁).map (fun o => (o.1, o.2.1, fun w : V => o.2.2 w))) ∧
    (1 ≤ I.t → max ((Fintype.card 𝔽 : ℝ≥0∞) - 1)⁻¹ ((I.δ : ℝ≥0∞) / I.A.card) =
      (I.δ : ℝ≥0∞) / I.A.card) :=
  ⟨fun F G hF hG d α hα => Dev.P53.p1 I F G hF hG d α hα,
   fun x F G cp => Dev.P53.p2 I x F G cp,
   fun F G hF hG k => Dev.P53.p3 I F G hF hG k,
   fun F G hF hG cp x' P => Dev.P53.p4 I hI F G hF hG cp x' P,
   fun x₀ x₁ V hV => Dev.P53.p5 I hI n x₀ x₁ V hV,
   fun ht => Dev.P53.p6 I hI ht⟩

end RoundOptVSS
end

theorem solution : type_of% @RoundOptVSS.chk_lemma_5_3 := @RoundOptVSS.chk_lemma_5_3
