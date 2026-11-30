-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:40:27.726346+00:00
-- url     : https://prove2.me/submissions/7a96b5ed-9b6f-4344-a7a7-b5d9bf771332

import Mathlib
import Definitions.hex_fb.hex_9c.Def_BFL_Run
open scoped ENNReal
namespace BFLK
theorem sum_inv_rank_le {ι : Type*} [DecidableEq ι] {α : Type*} [LinearOrder α] (Q : ι → α)
    (T : Finset ι) :
    ∑ b ∈ T, (((T.filter (fun b' => Q b' ≤ Q b)).card : ℝ))⁻¹ ≤ ((harmonic T.card : ℚ) : ℝ) := by
  induction T using Finset.induction_on_max_value Q with
  | empty => simp
  | insert a s ha hmax ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, harmonic_succ]
    have h1 : (insert a s).filter (fun b' => Q b' ≤ Q a) = insert a s := by
      apply Finset.filter_true_of_mem
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact hmax x hx
    rw [h1, Finset.card_insert_of_notMem ha]
    have h2 : ∑ b ∈ s, (((insert a s).filter (fun b' => Q b' ≤ Q b)).card : ℝ)⁻¹ ≤
        ∑ b ∈ s, ((s.filter (fun b' => Q b' ≤ Q b)).card : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro b hb
      have hpos : (0 : ℝ) < ((s.filter (fun b' => Q b' ≤ Q b)).card : ℝ) := by
        have hmem : b ∈ s.filter (fun b' => Q b' ≤ Q b) := Finset.mem_filter.2 ⟨hb, le_rfl⟩
        exact_mod_cast Finset.card_pos.2 ⟨b, hmem⟩
      apply inv_anti₀ hpos
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert a s))
    push_cast
    linarith
def IsFirst {B : ℕ} (R : Finset (Fin B)) (b : Fin B) (σ : Equiv.Perm (Fin B)) : Prop :=
  ∀ x ∈ R, x ≠ b → σ b < σ x
theorem isFirst_swap {B : ℕ} (R : Finset (Fin B)) {b b'' : Fin B} (hb : b ∈ R) (hb'' : b'' ∈ R)
    (σ : Equiv.Perm (Fin B)) :
    IsFirst R b'' (σ * Equiv.swap b b'') ↔ IsFirst R b σ := by
  unfold IsFirst
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  constructor
  · intro h y hy hyb
    have hx : Equiv.swap b b'' y ∈ R := by
      rcases eq_or_ne y b'' with rfl | h1
      · rw [Equiv.swap_apply_right]; exact hb
      · rw [Equiv.swap_apply_of_ne_of_ne hyb h1]; exact hy
    have hxb : Equiv.swap b b'' y ≠ b'' := by
      intro he
      apply hyb
      have := congrArg (Equiv.swap b b'') he
      simpa using this
    have := h _ hx hxb
    simpa using this
  · intro h x hx hxb
    apply h _ ?_ ?_
    · rcases eq_or_ne x b with rfl | h1
      · rw [Equiv.swap_apply_left]; exact hb''
      · rw [Equiv.swap_apply_of_ne_of_ne h1 hxb]; exact hx
    · intro he
      apply hxb
      have := congrArg (Equiv.swap b b'') he
      simpa using this
open Classical in
theorem card_isFirst_mul {B : ℕ} (R : Finset (Fin B)) {b : Fin B} (hb : b ∈ R) :
    R.card * (Finset.univ.filter (fun σ : Equiv.Perm (Fin B) => IsFirst R b σ)).card =
      B.factorial := by
  have heq : ∀ b'' ∈ R, (Finset.univ.filter (fun σ : Equiv.Perm (Fin B) => IsFirst R b'' σ)).card
      = (Finset.univ.filter (fun σ : Equiv.Perm (Fin B) => IsFirst R b σ)).card := by
    intro b'' hb''
    rw [Finset.card_filter, Finset.card_filter]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap b b''))]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Equiv.coe_mulRight, isFirst_swap R hb hb'' σ]
  have hsum : ∑ b'' ∈ R,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin B) => IsFirst R b'' σ)).card = B.factorial := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ σ : Equiv.Perm (Fin B), (∑ b'' ∈ R, if IsFirst R b'' σ then 1 else 0) = 1 := by
      intro σ
      obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image R (fun x => σ x) ⟨b, hb⟩
      rw [Finset.sum_eq_single b0]
      · rw [if_pos]
        intro x hx hxb
        exact lt_of_le_of_ne (hmin x hx) (fun h => hxb (σ.injective h).symm)
      · intro b'' hb'' hne
        rw [if_neg]
        intro hf
        have := hf b0 hb0 (Ne.symm hne)
        exact absurd (hmin b'' hb'') (not_le.2 this)
      · intro h; exact absurd hb0 h
    simp_rw [this]
    simp [Fintype.card_perm]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum
open Classical in
theorem record_bound_real {B : ℕ} {α : Type*} [LinearOrder α] (Q : Fin B → α)
    (T : Finset (Fin B)) :
    ((B.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin B),
        ((T.filter (fun b => ∀ b' ∈ T, σ b' < σ b → Q b < Q b')).card : ℝ) ≤
      ((harmonic T.card : ℚ) : ℝ) := by
  have hB : (0 : ℝ) < B.factorial := by exact_mod_cast Nat.factorial_pos B
  have hswap : ∑ σ : Equiv.Perm (Fin B),
      ((T.filter (fun b => ∀ b' ∈ T, σ b' < σ b → Q b < Q b')).card : ℝ) =
      ∑ b ∈ T, ((Finset.univ.filter
        (fun σ : Equiv.Perm (Fin B) => ∀ b' ∈ T, σ b' < σ b → Q b < Q b')).card : ℝ) := by
    simp_rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  refine le_trans ?_ (sum_inv_rank_le Q T)
  apply Finset.sum_le_sum
  intro b hb
  set R := T.filter (fun b' => Q b' ≤ Q b)
  have hbR : b ∈ R := Finset.mem_filter.2 ⟨hb, le_rfl⟩
  have hcard := card_isFirst_mul R hbR
  have hle : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin B) => ∀ b' ∈ T, σ b' < σ b → Q b < Q b')).card ≤
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin B) => IsFirst R b σ)).card := by
    apply Finset.card_le_card
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro x hx hxb
    rcases lt_or_gt_of_ne (fun h => hxb (σ.injective h).symm) with h | h
    · exact h
    · exfalso
      have hxT := (Finset.mem_filter.1 hx).1
      have := hσ x hxT h
      exact absurd (Finset.mem_filter.1 hx).2 (not_le.2 this)
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.2 ⟨b, hbR⟩
  have hcardR : ((R.card : ℝ)) * ((Finset.univ.filter
      (fun σ : Equiv.Perm (Fin B) => IsFirst R b σ)).card : ℝ) = B.factorial := by
    exact_mod_cast hcard
  calc ((B.factorial : ℝ))⁻¹ * ((Finset.univ.filter
        (fun σ : Equiv.Perm (Fin B) => ∀ b' ∈ T, σ b' < σ b → Q b < Q b')).card : ℝ)
      ≤ ((B.factorial : ℝ))⁻¹ * ((Finset.univ.filter
        (fun σ : Equiv.Perm (Fin B) => IsFirst R b σ)).card : ℝ) := by
        gcongr
    _ = ((R.card : ℝ))⁻¹ := by
        have hcf : ((Finset.univ.filter
            (fun σ : Equiv.Perm (Fin B) => IsFirst R b σ)).card : ℝ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hcardR; linarith
        rw [← hcardR]
        field_simp
open Classical in
theorem record_bound {B : ℕ} {α : Type*} [LinearOrder α] (Q : Fin B → α)
    (T : Finset (Fin B)) :
    ((B.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin B),
        ((T.filter (fun b => ∀ b' ∈ T, σ b' < σ b → Q b < Q b')).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((harmonic T.card : ℚ) : ℝ) := by
  have h := ENNReal.ofReal_le_ofReal (record_bound_real Q T)
  refine le_trans (le_of_eq ?_) h
  have hB : (0 : ℝ) < B.factorial := by exact_mod_cast Nat.factorial_pos B
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hB,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp
theorem card_le_of_sep {ι : Type*} (P : Finset ι) (x : ι → ℝ) (a b ρ : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hρ : 1 < ρ) (hx : ∀ v ∈ P, a < x v ∧ x v ≤ b)
    (hsep : ∀ v ∈ P, ∀ w ∈ P, v ≠ w → ρ * x w ≤ x v ∨ ρ * x v ≤ x w) :
    (P.card : ℝ) ≤ 1 + Real.log (b / a) / Real.log ρ := by
  have hlρ : 0 < Real.log ρ := Real.log_pos hρ
  set L := Real.log (b / a) / Real.log ρ with hL
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg ((one_le_div ha).2 hab)) hlρ.le
  let y : ι → ℝ := fun v => Real.log (b / x v) / Real.log ρ
  have hy0 : ∀ v ∈ P, 0 ≤ y v := by
    intro v hv
    have hxv := hx v hv
    exact div_nonneg (Real.log_nonneg ((one_le_div (ha.trans hxv.1)).2 hxv.2)) hlρ.le
  have hyL : ∀ v ∈ P, y v < L := by
    intro v hv
    have hxv := hx v hv
    apply div_lt_div_of_pos_right _ hlρ
    apply Real.log_lt_log (div_pos (ha.trans_le hab) (ha.trans hxv.1))
    exact div_lt_div_of_pos_left (ha.trans_le hab) ha hxv.1
  have hsepy : ∀ v ∈ P, ∀ w ∈ P, ρ * x w ≤ x v → y v + 1 ≤ y w := by
    intro v hv w hw h
    have hxv := hx v hv
    have hxw := hx w hw
    have hxw0 : 0 < x w := ha.trans hxw.1
    have hxv0 : 0 < x v := ha.trans hxv.1
    have hb0 : 0 < b := ha.trans_le hab
    simp only [y]
    rw [div_add_one hlρ.ne', div_le_div_iff_of_pos_right hlρ, ← Real.log_mul
      (div_pos hb0 hxv0).ne' (by linarith)]
    apply Real.log_le_log (mul_pos (div_pos hb0 hxv0) (by linarith))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hxv0 hxw0]
    nlinarith
  have hinj : Set.InjOn (fun v => ⌊y v⌋₊) P := by
    intro v hv w hw hvw
    by_contra hne
    simp only at hvw
    rcases hsep v hv w hw hne with h | h
    · have h1 := hsepy v hv w hw h
      have : ⌊y v⌋₊ + 1 ≤ ⌊y w⌋₊ := by
        rw [← Nat.floor_add_one (hy0 v hv)]
        exact Nat.floor_le_floor h1
      omega
    · have h1 := hsepy w hw v hv h
      have : ⌊y w⌋₊ + 1 ≤ ⌊y v⌋₊ := by
        rw [← Nat.floor_add_one (hy0 w hw)]
        exact Nat.floor_le_floor h1
      omega
  have hmaps : ∀ v ∈ P, ⌊y v⌋₊ ∈ Finset.range ⌈L⌉₊ := by
    intro v hv
    rw [Finset.mem_range]
    have h1 : (⌊y v⌋₊ : ℝ) ≤ y v := Nat.floor_le (hy0 v hv)
    have h2 : L ≤ ⌈L⌉₊ := Nat.le_ceil L
    have : (⌊y v⌋₊ : ℝ) < ⌈L⌉₊ := by linarith [hyL v hv]
    exact_mod_cast this
  have hcard : P.card ≤ ⌈L⌉₊ := by
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa using this
  have : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
  have : (P.card : ℝ) ≤ ⌈L⌉₊ := by exact_mod_cast hcard
  linarith
end BFLK
namespace BFLK
open MeasureTheory BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
open Classical
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem sum_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*}
    (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, g i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, g i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    exact le_trans (add_le_add le_rfl ih) (le_lintegral_add _ _)
theorem Ex_le_of_avg {f : S → ℝ} {I : Instance S}
    (X : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞)
    (R : Equiv.Perm (Fin I.B) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞)
    (c : (Fin I.n → Lev f → ℝ) → ℝ≥0∞)
    (hX : ∀ σ τ, ∀ᵐ U ∂(lotteryLaw f (Fin I.n)), X σ τ U ≤ R σ U)
    (hR : ∀ U, ((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ, R σ U ≤ c U) :
    Ex f I X ≤ ∫⁻ U, c U ∂(lotteryLaw f (Fin I.n)) := by
  have hB0 : (I.B.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn0 : (I.n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hpt : ∀ U, ∑ σ, R σ U ≤ (I.B.factorial : ℝ≥0∞) * c U := by
    intro U
    calc ∑ σ, R σ U = ((I.B.factorial : ℝ≥0∞) * ((I.B.factorial : ℝ≥0∞))⁻¹) * ∑ σ, R σ U := by
          rw [ENNReal.mul_inv_cancel hB0 (ENNReal.natCast_ne_top _), one_mul]
      _ = (I.B.factorial : ℝ≥0∞) * (((I.B.factorial : ℝ≥0∞))⁻¹ * ∑ σ, R σ U) := by ring
      _ ≤ _ := by gcongr; exact hR U
  calc Ex f I X ≤ Ex f I (fun σ _ U => R σ U) := Ex_mono_ae hX
    _ = ((I.B.factorial : ℝ≥0∞) * (I.n.factorial : ℝ≥0∞))⁻¹ *
          ∑ τ : Equiv.Perm (Fin I.n), ∑ σ : Equiv.Perm (Fin I.B),
            ∫⁻ U, R σ U ∂(lotteryLaw f (Fin I.n)) := by
          unfold Ex; rw [Finset.sum_comm]
    _ ≤ ((I.B.factorial : ℝ≥0∞) * (I.n.factorial : ℝ≥0∞))⁻¹ *
          ∑ τ : Equiv.Perm (Fin I.n),
            ∫⁻ U, (I.B.factorial : ℝ≥0∞) * c U ∂(lotteryLaw f (Fin I.n)) := by
          gcongr with τ
          exact le_trans (sum_lintegral_le _ _ _) (lintegral_mono (fun U => hpt U))
    _ = ((I.B.factorial : ℝ≥0∞) * (I.n.factorial : ℝ≥0∞))⁻¹ *
          ((I.B.factorial : ℝ≥0∞) * (I.n.factorial : ℝ≥0∞)) *
            ∫⁻ U, c U ∂(lotteryLaw f (Fin I.n)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), Finset.sum_const,
            Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ = ∫⁻ U, c U ∂(lotteryLaw f (Fin I.n)) := by
          rw [ENNReal.inv_mul_cancel (mul_ne_zero hB0 hn0)
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)), one_mul]
noncomputable def sk (f : S → ℝ) (c : S) (I : Instance S) (t : Lev f) (U : Fin I.n → Lev f → ℝ)
    (v : Fin I.n) : ℝ≥0∞ :=
  if key f c (I.loc v) (U v) t < ⊤ then
    ENNReal.ofReal (xi f c (I.loc v) t + (t : ℝ) * U v t) else ⊤
noncomputable def Qb (f : S → ℝ) (c : S) (I : Instance S) (t : Lev f) (C : Finset (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (b : Fin I.B) : ℝ≥0∞ :=
  (C.filter (fun v => I.batch v = b)).inf (sk f c I t U)
theorem record_prop (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S)
    (c : S) (C : Finset (Fin I.n)) (t : Lev f) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) (U : Fin I.n → Lev f → ℝ) (hU : ∀ i s, 0 < U i s)
    (v : Fin I.n) (hv : v ∈ C) (hcert : certified tb f I c σ τ U v t) (b' : Fin I.B)
    (hb : σ b' < σ (I.batch v)) :
    Qb f c I t C U (I.batch v) < Qb f c I t C U b' := by
  have hcs : certStep f c (Fpre tb f I σ τ U v) (I.loc v) (U v) t := hcert
  have hkv : key f c (I.loc v) (U v) t < ⊤ := hcs.1
  have hskv : sk f c I t U v = ENNReal.ofReal (xi f c (I.loc v) t + (t : ℝ) * U v t) := by
    simp [sk, hkv]
  have h1 : Qb f c I t C U (I.batch v) ≤ sk f c I t U v :=
    Finset.inf_le (Finset.mem_filter.2 ⟨hv, rfl⟩)
  have h2 := ((certStep_iff f hf c (I.loc v) t _ (U v) (hU v t)).1 hcs).2
  by_cases hQ : Qb f c I t C U b' = ⊤
  · rw [hQ]; exact lt_of_le_of_lt h1 (by rw [hskv]; exact ENNReal.ofReal_lt_top)
  · have hne : (C.filter (fun w => I.batch w = b')).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply hQ; simp [Qb, hem]
    obtain ⟨w, hw, hweq⟩ := Finset.exists_mem_eq_inf _ hne (sk f c I t U)
    have hweq' : Qb f c I t C U b' = sk f c I t U w := hweq
    have hkw : key f c (I.loc w) (U w) t < ⊤ := by
      by_contra hk
      apply hQ; rw [hweq']; simp [sk, hk]
    have hskw : sk f c I t U w = ENNReal.ofReal (xi f c (I.loc w) t + (t : ℝ) * U w t) := by
      simp [sk, hkw]
    have h3 := qexc_Fplus_lt tb f hf c (I.loc w) t (Fpre tb f I σ τ U w) (U w) (hU w t) hkw
    have hbw : I.batch w = b' := (Finset.mem_filter.1 hw).2
    have hneb : I.batch w ≠ I.batch v := by
      rw [hbw]; intro h; rw [h] at hb; exact lt_irrefl _ hb
    have hkey : arrivalKey I σ τ w < arrivalKey I σ τ v := by
      rw [arrivalKey_lt_diff_batch I σ τ hneb, hbw]; exact hb
    have h5 := qexc_anti f c t (Fplus_subset_Fpre tb f I σ τ U hkey)
    calc Qb f c I t C U (I.batch v) ≤ sk f c I t U v := h1
      _ = _ := hskv
      _ ≤ _ := h2
      _ ≤ _ := h5
      _ < _ := h3
      _ = sk f c I t U w := hskw.symm
      _ = _ := hweq'.symm
end BFLK
namespace BFLK
open MeasureTheory BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
open Classical
theorem claim411 {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (c : S) (C : Finset (Fin I.n)) (t : Lev f) :
    Ex f I (KC tb f I c C t) ≤ ENNReal.ofReal ((harmonic I.B : ℚ) : ℝ) := by
  have h := Ex_le_of_avg (KC tb f I c C t)
    (fun σ U => ((Finset.univ.filter (fun b => ∀ b' ∈ Finset.univ, σ b' < σ b →
      Qb f c I t C U b < Qb f c I t C U b')).card : ℝ≥0∞))
    (fun _ => ENNReal.ofReal ((harmonic I.B : ℚ) : ℝ)) ?_ ?_
  · simpa [lintegral_const, measure_univ] using h
  · intro σ τ
    filter_upwards [lotteryLaw_pos_ae f (Fin I.n)] with U hU
    unfold KC
    apply Nat.cast_le.2
    apply Finset.card_le_card
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨i, hi, hbi, hcert⟩ := hb.2
    intro b' _ hb'
    subst hbi
    exact record_prop tb f hf I c C t σ τ U hU i hi hcert b' hb'
  · intro U
    have := record_bound (Qb f c I t C U) Finset.univ
    simpa [Finset.card_univ, Fintype.card_fin] using this
end BFLK
open BatchedFacilityLocation.Nonuniform in
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (_hI : I.Valid) (c : S) (C : Finset (Fin I.n))
    (t : Lev f) (_ht : (t : ℝ) ≤ fhat f c) :
    Ex f I (KC tb f I c C t) ≤ ENNReal.ofReal ((harmonic I.B : ℚ) : ℝ) :=
  BFLK.claim411 tb f hf I c C t
