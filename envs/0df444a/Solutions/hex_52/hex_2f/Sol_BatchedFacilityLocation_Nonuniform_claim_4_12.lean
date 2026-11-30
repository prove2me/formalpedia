-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:41:31.082323+00:00
-- url     : https://prove2.me/submissions/87518a8c-720f-4f80-8dc7-9cd2dce7f996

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
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem stepLaw_le (f : S → ℝ) (t : Lev f) (a : ℝ) :
    stepLaw f {u : Lev f → ℝ | u t ≤ a} ≤ ENNReal.ofReal a := by
  have hmp := measurePreserving_eval (μ := fun _ : Lev f => unif01) t
  have hset : {u : Lev f → ℝ | u t ≤ a} = Function.eval t ⁻¹' Set.Iic a := rfl
  rw [stepLaw, hset, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet]
  rw [unif01, Measure.restrict_apply measurableSet_Iic]
  calc volume (Set.Iic a ∩ Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc 0 a) :=
        measure_mono (fun x hx => ⟨hx.2.1, hx.1⟩)
    _ = ENNReal.ofReal a := by rw [Real.volume_Icc, sub_zero]
theorem lottery_le (f : S → ℝ) {ι : Type*} [Fintype ι] (v : ι) (t : Lev f) (a : ℝ) :
    lotteryLaw f ι {U : ι → Lev f → ℝ | U v t ≤ a} ≤ ENNReal.ofReal a := by
  have hmp := measurePreserving_eval (μ := fun _ : ι => stepLaw f) v
  have hset : {U : ι → Lev f → ℝ | U v t ≤ a} = Function.eval v ⁻¹' {u | u t ≤ a} := rfl
  rw [lotteryLaw, hset, hmp.measure_preimage
    (measurableSet_le (measurable_pi_apply t) measurable_const).nullMeasurableSet]
  exact stepLaw_le f t a
theorem measurableSet_lot_le {f : S → ℝ} {ι : Type*} (v : ι) (t : Lev f) (a : ℝ) :
    MeasurableSet {U : ι → Lev f → ℝ | U v t ≤ a} :=
  measurableSet_le ((measurable_pi_apply t).comp (measurable_pi_apply v)) measurable_const
noncomputable def thrE (f : S → ℝ) (c : S) (t : Lev f) (F : Finset S) : ℝ≥0∞ :=
  min (ENNReal.ofReal (t : ℝ)) (qexc f c t F)
noncomputable def thrR (f : S → ℝ) (c : S) (t : Lev f) (F : Finset S) : ℝ :=
  (thrE f c t F).toReal
theorem thrE_ne_top (f : S → ℝ) (c : S) (t : Lev f) (F : Finset S) : thrE f c t F ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
theorem thrE_eq (f : S → ℝ) (c : S) (t : Lev f) (F : Finset S) :
    thrE f c t F = ENNReal.ofReal (thrR f c t F) :=
  (ENNReal.ofReal_toReal (thrE_ne_top f c t F)).symm
theorem thrR_le (f : S → ℝ) (c : S) (t : Lev f) (F : Finset S) : thrR f c t F ≤ t :=
  ENNReal.toReal_le_of_le_ofReal (lev_pos f t).le (min_le_left _ _)
theorem reg_le_thr (f : S → ℝ) (hf : ∀ y, 0 < f y) (c x : S) (t : Lev f) (F : Finset S)
    (u : Lev f → ℝ) (hu : 0 < u t) (h : regCertStep f c F x u t) :
    key f c x u t < ⊤ ∧ xi f c x t + (t : ℝ) * u t ≤ thrR f c t F := by
  have h' := (regCertStep_iff f hf c x t F u hu).1 h
  refine ⟨h'.1, ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal (thrE_ne_top f c t F)).1 h'.2
noncomputable def Tset (f : S → ℝ) (c : S) (I : Instance S) (t : Lev f) (C : Finset (Fin I.n))
    (ρ : ℝ) (U : Fin I.n → Lev f → ℝ) : Finset (Fin I.B) :=
  Finset.univ.filter (fun b => ∃ v ∈ C, I.batch v = b ∧ key f c (I.loc v) (U v) t < ⊤ ∧
    (t : ℝ) * U v t < (ρ - 1) * xi f c (I.loc v) t)
theorem LC_le (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S) (c : S)
    (C : Finset (Fin I.n)) (t : Lev f) (ρ : ℝ) (hρ : 1 < ρ) (hn : 0 < I.n)
    (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) (U : Fin I.n → Lev f → ℝ)
    (hU : ∀ i s, 0 < U i s) :
    LC tb f I c C t σ τ U ≤ ENNReal.ofReal (1 + Real.log I.n / Real.log ρ) +
      ((∑ v ∈ C, if thrR f c t (Fpre tb f I σ τ U v) ≤ (t : ℝ) / I.n ∧
          regCertified tb f I c σ τ U v t then (1 : ℝ≥0∞) else 0) +
        (((Tset f c I t C ρ U).filter (fun b => ∀ b' ∈ Tset f c I t C ρ U, σ b' < σ b →
          Qb f c I t C U b < Qb f c I t C U b')).card : ℝ≥0∞)) := by
  have ht0 : (0 : ℝ) < t := lev_pos f t
  have hn' : (0 : ℝ) < I.n := by exact_mod_cast hn
  set k := arrivalKey I σ τ with hk
  set F := fun v => Fpre tb f I σ τ U v with hF
  set regc := fun v => regCertified tb f I c σ τ U v t with hregc
  set V := C.filter (fun v => regc v ∧ ∀ w ∈ C, I.batch w = I.batch v → regc w → k v ≤ k w)
    with hV
  set c1 := fun v => (t : ℝ) / I.n < thrR f c t (F v) ∧ ρ * xi f c (I.loc v) t ≤ thrR f c t (F v)
    with hc1
  set c2 := fun v => thrR f c t (F v) ≤ (t : ℝ) / I.n with hc2
  have hcert : ∀ v, regc v → certified tb f I c σ τ U v t := fun v h =>
    (show certStep f c (F v) (I.loc v) (U v) t ∧ _ from h).1
  have hGV : (Finset.univ.filter (fun b : Fin I.B => ∃ i ∈ C, I.batch i = b ∧ regc i)).card
      ≤ V.card := by
    refine le_trans (Finset.card_le_card (t := V.image I.batch) ?_) Finset.card_image_le
    intro b hb
    obtain ⟨i, hi, hbi, hri⟩ := (Finset.mem_filter.1 hb).2
    have hne : (C.filter (fun w => I.batch w = b ∧ regc w)).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨hi, hbi, hri⟩⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ k hne
    obtain ⟨hvC, hvb, hvr⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvC, hvr, ?_⟩, hvb⟩
    intro w hw hwb hwr
    exact hmin w (Finset.mem_filter.2 ⟨hw, hwb.trans hvb, hwr⟩)
  have hsplit : V.card ≤ (V.filter c1).card + (V.filter c2).card +
      (V.filter (fun v => ¬ c1 v ∧ ¬ c2 v)).card := by
    have e1 := Finset.card_filter_add_card_filter_not (s := V) c1
    have e2 := Finset.card_filter_add_card_filter_not (s := V.filter (fun v => ¬ c1 v)) c2
    have s1 : (V.filter (fun v => ¬ c1 v)).filter c2 ⊆ V.filter c2 := by
      intro v hv; simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1.1, hv.2⟩
    have s2 : (V.filter (fun v => ¬ c1 v)).filter (fun v => ¬ c2 v) =
        V.filter (fun v => ¬ c1 v ∧ ¬ c2 v) := by
      rw [Finset.filter_filter]
    have := Finset.card_le_card s1
    rw [s2] at e2
    omega
  have h1 : ((V.filter c1).card : ℝ) ≤ 1 + Real.log I.n / Real.log ρ := by
    have hsep := card_le_of_sep (V.filter c1) (fun v => thrR f c t (F v)) ((t : ℝ) / I.n) t ρ
      (div_pos ht0 hn') (div_le_self ht0.le (by exact_mod_cast hn)) hρ ?_ ?_
    · have : (t : ℝ) / ((t : ℝ) / I.n) = I.n := by field_simp
      rwa [this] at hsep
    · intro v hv
      exact ⟨(Finset.mem_filter.1 hv).2.1, thrR_le f c t _⟩
    · 
      have key_sep : ∀ v ∈ V.filter c1, ∀ w ∈ V.filter c1, k v < k w →
          ρ * thrR f c t (F w) ≤ thrR f c t (F v) := by
        intro v hv w hw hvw
        obtain ⟨hvV, hv1⟩ := Finset.mem_filter.1 hv
        have hvr := (Finset.mem_filter.1 hvV).2.1
        have h3 : thrE f c t (F w) ≤ ENNReal.ofReal (xi f c (I.loc v) t) := by
          calc thrE f c t (F w) ≤ qexc f c t (F w) := min_le_right _ _
            _ ≤ qexc f c t (Fplus tb f (F v) (I.loc v) (U v)) :=
                qexc_anti f c t (Fplus_subset_Fpre tb f I σ τ U hvw)
            _ ≤ _ := qexc_Fplus_le tb f c (I.loc v) t (F v) (U v) (hcert v hvr)
        have h4 : thrR f c t (F w) ≤ xi f c (I.loc v) t :=
          ENNReal.toReal_le_of_le_ofReal (xi_nonneg f c _ t) h3
        have := hv1.2
        nlinarith
      intro v hv w hw hne
      rcases lt_or_gt_of_ne (fun h => hne ((arrivalKey_injective I σ τ) h)) with h | h
      · exact Or.inl (key_sep v hv w hw h)
      · exact Or.inr (key_sep w hw v hv h)
  have h2 : (V.filter c2).card ≤ (C.filter (fun v => c2 v ∧ regc v)).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvV, hv2⟩ := Finset.mem_filter.1 hv
    obtain ⟨hvC, hvr, _⟩ := Finset.mem_filter.1 hvV
    exact Finset.mem_filter.2 ⟨hvC, hv2, hvr⟩
  have h3 : (V.filter (fun v => ¬ c1 v ∧ ¬ c2 v)).card ≤
      ((Tset f c I t C ρ U).filter (fun b => ∀ b' ∈ Tset f c I t C ρ U, σ b' < σ b →
          Qb f c I t C U b < Qb f c I t C U b')).card := by
    apply Finset.card_le_card_of_injOn (fun v => I.batch v)
    · intro v hv
      obtain ⟨hvV, hn1, hn2⟩ := Finset.mem_filter.1 hv
      obtain ⟨hvC, hvr, _⟩ := Finset.mem_filter.1 hvV
      have hrs : regCertStep f c (F v) (I.loc v) (U v) t := hvr
      obtain ⟨hkey, hle⟩ := reg_le_thr f hf c (I.loc v) t (F v) (U v) (hU v t) hrs
      have hlt2 : (t : ℝ) / I.n < thrR f c t (F v) := lt_of_not_ge hn2
      have hlt1 : thrR f c t (F v) < ρ * xi f c (I.loc v) t := by
        by_contra hh; exact hn1 ⟨hlt2, le_of_not_gt hh⟩
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hvC, rfl, hkey, ?_⟩
        linarith
      · intro b' _ hb'
        exact record_prop tb f hf I c C t σ τ U hU v hvC (hcert v hvr) b' hb'
    · intro v hv w hw hvw
      have hvV := (Finset.mem_filter.1 hv).1
      have hwV := (Finset.mem_filter.1 hw).1
      obtain ⟨hvC, hvr, hvmin⟩ := Finset.mem_filter.1 hvV
      obtain ⟨hwC, hwr, hwmin⟩ := Finset.mem_filter.1 hwV
      have hvw' : I.batch w = I.batch v := hvw.symm
      have a1 := hvmin w hwC hvw' hwr
      have a2 := hwmin v hvC hvw hvr
      exact arrivalKey_injective I σ τ (le_antisymm a1 a2)
  have hLC : LC tb f I c C t σ τ U =
      ((Finset.univ.filter (fun b : Fin I.B => ∃ i ∈ C, I.batch i = b ∧ regc i)).card : ℝ≥0∞) :=
    rfl
  have hc2sum : (((C.filter (fun v => c2 v ∧ regc v)).card : ℕ) : ℝ≥0∞) =
      ∑ v ∈ C, if thrR f c t (Fpre tb f I σ τ U v) ≤ (t : ℝ) / I.n ∧
          regCertified tb f I c σ τ U v t then (1 : ℝ≥0∞) else 0 := by
    rw [Finset.natCast_card_filter]
  have hc1' : (((V.filter c1).card : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + Real.log I.n / Real.log ρ) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h1
  rw [hLC, ← hc2sum]
  calc ((Finset.univ.filter (fun b : Fin I.B => ∃ i ∈ C, I.batch i = b ∧ regc i)).card : ℝ≥0∞)
      ≤ (((V.filter c1).card + (V.filter c2).card +
          (V.filter (fun v => ¬ c1 v ∧ ¬ c2 v)).card : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hGV.trans hsplit
    _ ≤ _ := by
        push_cast
        rw [add_assoc]
        gcongr
theorem ExA2_le (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S) (c : S)
    (C : Finset (Fin I.n)) (t : Lev f) (hn : 0 < I.n) :
    Ex f I (fun σ τ U => ∑ v ∈ C, if thrR f c t (Fpre tb f I σ τ U v) ≤ (t : ℝ) / I.n ∧
          regCertified tb f I c σ τ U v t then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  have ht0 : (0 : ℝ) < t := lev_pos f t
  have hn' : (0 : ℝ) < I.n := by exact_mod_cast hn
  have hms : ∀ (p : Prop) {α : Type _} [MeasurableSpace α] (s : Set α), MeasurableSet s →
      MeasurableSet {x | p ∧ x ∈ s} := by
    intro p α _ s hs; by_cases hp : p <;> simp [hp, hs]
  rw [Ex_sum C _ ?_]
  · calc ∑ v ∈ C, Ex f I (fun σ τ U => if thrR f c t (Fpre tb f I σ τ U v) ≤ (t : ℝ) / I.n ∧
          regCertified tb f I c σ τ U v t then (1 : ℝ≥0∞) else 0)
        ≤ ∑ v ∈ C, ENNReal.ofReal (1 / I.n) := by
          apply Finset.sum_le_sum
          intro v _
          have hfr := Ex_fresh (f := f) (I := I) tb v
            (fun _ _ F u => if thrR f c t F ≤ (t : ℝ) / I.n ∧ regCertStep f c F (I.loc v) u t
              then (1 : ℝ≥0∞) else 0)
            (fun _ _ F => Measurable.ite (hms _ _ (measurableSet_regCertStep f c F (I.loc v) t))
              measurable_const measurable_const)
          refine le_trans (le_of_eq hfr) ?_
          refine le_trans (Ex_mono (X' := fun _ _ _ => ENNReal.ofReal (1 / I.n)) ?_)
            (le_of_eq (Ex_const _))
          intro σ τ U
          set G := Fpre tb f I σ τ U v
          by_cases hG : thrR f c t G ≤ (t : ℝ) / I.n
          · calc ∫⁻ u, (if thrR f c t G ≤ (t : ℝ) / I.n ∧ regCertStep f c G (I.loc v) u t
                  then (1 : ℝ≥0∞) else 0) ∂(stepLaw f)
                ≤ ∫⁻ u, Set.indicator {u : Lev f → ℝ | u t ≤ 1 / I.n} 1 u ∂(stepLaw f) := by
                  apply lintegral_mono_ae
                  filter_upwards [stepLaw_pos_ae f] with u hu
                  by_cases hr : regCertStep f c G (I.loc v) u t
                  · rw [if_pos ⟨hG, hr⟩]
                    have hb := (reg_le_thr f hf c (I.loc v) t G u (hu t) hr).2
                    have hxi := xi_nonneg f c (I.loc v) t
                    have : (t : ℝ) * u t ≤ t * (1 / I.n) := by
                      rw [mul_one_div]; linarith
                    have hut : u t ≤ 1 / I.n := le_of_mul_le_mul_left this ht0
                    rw [Set.indicator_of_mem (show u ∈ {u : Lev f → ℝ | u t ≤ 1 / I.n} from hut)]
                    simp
                  · rw [if_neg (fun h => hr h.2)]; exact bot_le
              _ = stepLaw f {u : Lev f → ℝ | u t ≤ 1 / I.n} :=
                  lintegral_indicator_one (measurableSet_le (measurable_pi_apply t) measurable_const)
              _ ≤ _ := stepLaw_le f t _
          · simp [hG]
      _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (1 / I.n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.n : ℝ≥0∞) * ENNReal.ofReal (1 / I.n) := by
          gcongr
          have := Finset.card_le_univ C
          simpa using this
      _ = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le]
          field_simp
          simp
  · intro v σ τ
    exact measurable_Fpre_comp tb f I σ τ v
      (fun F U => if thrR f c t F ≤ (t : ℝ) / I.n ∧ regCertStep f c F (I.loc v) (U v) t
        then (1 : ℝ≥0∞) else 0)
      (fun F => Measurable.ite (hms _ _ ((measurableSet_regCertStep f c F (I.loc v) t).preimage
        (measurable_pi_apply v))) measurable_const measurable_const)
theorem log_tangent (N A : ℝ) (hN : 0 ≤ N) (hA : 0 ≤ A) :
    Real.log (1 + N) ≤ Real.log (1 + A) + (N - A) / (1 + A) := by
  have h1 : 0 < 1 + N := by linarith
  have h2 : 0 < 1 + A := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at this
  have e : (1 + N) / (1 + A) - 1 = (N - A) / (1 + A) := by field_simp; ring
  linarith
theorem harmonic_le_tangent (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ((harmonic N : ℚ) : ℝ) ≤ (1 + Real.log (1 + A) - A / (1 + A)) + N / (1 + A) := by
  have h0 := harmonic_le_one_add_log N
  have hlog : Real.log N ≤ Real.log (1 + N) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
  have ht := log_tangent N A (Nat.cast_nonneg N) hA
  have e : (N - A) / (1 + A) = N / (1 + A) - A / (1 + A) := by ring
  linarith
theorem ExA3_le (f : S → ℝ) (I : Instance S) (c : S) (C : Finset (Fin I.n)) (t : Lev f)
    (ρ : ℝ) (hρ : 1 < ρ) :
    Ex f I (fun σ _ U => (((Tset f c I t C ρ U).filter (fun b => ∀ b' ∈ Tset f c I t C ρ U,
        σ b' < σ b → Qb f c I t C U b < Qb f c I t C U b')).card : ℝ≥0∞)) ≤
      ENNReal.ofReal (1 + Real.log (1 + (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ))) := by
  have ht0 : (0 : ℝ) < t := lev_pos f t
  set A := (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ) with hA
  set bv : Fin I.n → ℝ := fun v => (ρ - 1) * xi f c (I.loc v) t / t with hbv
  have hbv0 : ∀ v, 0 ≤ bv v := fun v =>
    div_nonneg (mul_nonneg (by linarith) (xi_nonneg f c _ t)) ht0.le
  have hA0 : 0 ≤ A := by
    rw [hA]; exact div_nonneg (mul_nonneg (by linarith)
      (Finset.sum_nonneg (fun i _ => xi_nonneg f c _ t))) ht0.le
  have hAsum : ∑ v ∈ C, bv v = A := by
    rw [hA, hbv]; simp only; rw [← Finset.sum_div, ← Finset.mul_sum]
  set K := 1 + Real.log (1 + A) - A / (1 + A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + A by linarith)
    have e : 1 - (1 + A)⁻¹ = A / (1 + A) := by field_simp; ring
    rw [hK]; linarith
  set r := ENNReal.ofReal (1 / (1 + A)) with hr
  set Nf : (Fin I.n → Lev f → ℝ) → ℝ≥0∞ :=
    fun U => ∑ v ∈ C, Set.indicator {U : Fin I.n → Lev f → ℝ | U v t ≤ bv v} 1 U with hNf
  have hpt : ∀ U, ENNReal.ofReal ((harmonic (Tset f c I t C ρ U).card : ℚ) : ℝ) ≤
      ENNReal.ofReal K + Nf U * r := by
    intro U
    have hcard : (Tset f c I t C ρ U).card ≤ (C.filter (fun v => U v t ≤ bv v)).card := by
      refine le_trans (Finset.card_le_card
        (t := (C.filter (fun v => U v t ≤ bv v)).image I.batch) ?_) Finset.card_image_le
      intro b hb
      obtain ⟨v, hvC, hvb, _, hlt⟩ := (Finset.mem_filter.1 hb).2
      refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvC, ?_⟩, hvb⟩
      rw [hbv]; simp only
      rw [le_div_iff₀ ht0]; linarith
    have hNf : Nf U = (((C.filter (fun v => U v t ≤ bv v)).card : ℕ) : ℝ≥0∞) := by
      rw [Finset.natCast_card_filter, hNf]
      apply Finset.sum_congr rfl; intro v _
      simp [Set.indicator_apply]
    have hh := harmonic_le_tangent (Tset f c I t C ρ U).card A hA0
    have hh2 : ((harmonic (Tset f c I t C ρ U).card : ℚ) : ℝ) ≤
        K + ((C.filter (fun v => U v t ≤ bv v)).card : ℝ) * (1 / (1 + A)) := by
      have : ((Tset f c I t C ρ U).card : ℝ) ≤ ((C.filter (fun v => U v t ≤ bv v)).card : ℝ) := by
        exact_mod_cast hcard
      have hpos : 0 < 1 + A := by linarith
      rw [mul_one_div]
      have : ((Tset f c I t C ρ U).card : ℝ) / (1 + A) ≤
          ((C.filter (fun v => U v t ≤ bv v)).card : ℝ) / (1 + A) :=
        div_le_div_of_nonneg_right this hpos.le
      linarith
    refine le_trans (ENNReal.ofReal_le_ofReal hh2) ?_
    rw [ENNReal.ofReal_add hK0 (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, hNf]
  calc _ ≤ ∫⁻ U, ENNReal.ofReal ((harmonic (Tset f c I t C ρ U).card : ℚ) : ℝ)
          ∂(lotteryLaw f (Fin I.n)) :=
        Ex_le_of_avg (f := f) (I := I) _
          (fun σ U => (((Tset f c I t C ρ U).filter (fun b => ∀ b' ∈ Tset f c I t C ρ U,
            σ b' < σ b → Qb f c I t C U b < Qb f c I t C U b')).card : ℝ≥0∞))
          (fun U => ENNReal.ofReal ((harmonic (Tset f c I t C ρ U).card : ℚ) : ℝ))
          (fun _ _ => Filter.Eventually.of_forall (fun _ => le_rfl))
          (fun U => record_bound (Qb f c I t C U) (Tset f c I t C ρ U))
    _ ≤ ∫⁻ U, (ENNReal.ofReal K + Nf U * r) ∂(lotteryLaw f (Fin I.n)) := lintegral_mono hpt
    _ = ENNReal.ofReal K + (∑ v ∈ C, lotteryLaw f (Fin I.n)
          {U : Fin I.n → Lev f → ℝ | U v t ≤ bv v}) * r := by
        have hmN : Measurable Nf := Finset.measurable_sum _ (fun v _ => measurable_one.indicator
            (measurableSet_lot_le v t (bv v)))
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_mul_const _ hmN]
        congr 2
        rw [hNf]; simp only
        rw [lintegral_finset_sum _ (fun v _ => measurable_one.indicator
          (measurableSet_lot_le v t (bv v)))]
        apply Finset.sum_congr rfl; intro v _
        exact lintegral_indicator_one (measurableSet_lot_le v t (bv v))
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal A * r := by
        gcongr
        calc ∑ v ∈ C, lotteryLaw f (Fin I.n) {U : Fin I.n → Lev f → ℝ | U v t ≤ bv v}
            ≤ ∑ v ∈ C, ENNReal.ofReal (bv v) :=
              Finset.sum_le_sum (fun v _ => lottery_le f v t (bv v))
          _ = ENNReal.ofReal A := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hbv0 v), hAsum]
    _ = ENNReal.ofReal (1 + Real.log (1 + A)) := by
        rw [hr, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_add hK0 (by positivity)]
        congr 1
        rw [hK]; field_simp; ring
theorem claim412 (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (I : Instance S)
    (hI : I.Valid) (c : S) (C : Finset (Fin I.n)) (t : Lev f) (ρ : ℝ) (hρ : 1 < ρ) :
    Ex f I (LC tb f I c C t) ≤
      ENNReal.ofReal (3 + Real.log I.n / Real.log ρ +
        Real.log (1 + (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ))) := by
  have hn : 0 < I.n := by
    obtain ⟨i, _⟩ := hI.batch_surjective ⟨0, hI.one_le_B⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hL0 : 0 ≤ Real.log I.n / Real.log ρ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_pos hρ).le
  set A := (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ) with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; exact div_nonneg (mul_nonneg (by linarith)
      (Finset.sum_nonneg (fun i _ => xi_nonneg f c _ t))) (lev_pos f t).le
  have hlogA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  set A2 := fun (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) (U : Fin I.n → Lev f → ℝ) =>
    ∑ v ∈ C, if thrR f c t (Fpre tb f I σ τ U v) ≤ (t : ℝ) / I.n ∧
          regCertified tb f I c σ τ U v t then (1 : ℝ≥0∞) else 0 with hA2
  set A3 := fun (σ : Equiv.Perm (Fin I.B)) (_ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) => (((Tset f c I t C ρ U).filter
      (fun b => ∀ b' ∈ Tset f c I t C ρ U, σ b' < σ b →
        Qb f c I t C U b < Qb f c I t C U b')).card : ℝ≥0∞) with hA3
  have hmeas2 : ∀ σ τ, Measurable (A2 σ τ) := by
    have hms : ∀ (p : Prop) {α : Type _} [MeasurableSpace α] (s : Set α), MeasurableSet s →
        MeasurableSet {x | p ∧ x ∈ s} := by
      intro p α _ s hs; by_cases hp : p <;> simp [hp, hs]
    intro σ τ
    exact Finset.measurable_sum _ (fun v _ => measurable_Fpre_comp tb f I σ τ v
      (fun F U => if thrR f c t F ≤ (t : ℝ) / I.n ∧ regCertStep f c F (I.loc v) (U v) t
        then (1 : ℝ≥0∞) else 0)
      (fun F => Measurable.ite (hms _ _ ((measurableSet_regCertStep f c F (I.loc v) t).preimage
        (measurable_pi_apply v))) measurable_const measurable_const))
  calc Ex f I (LC tb f I c C t)
      ≤ Ex f I (fun σ τ U => ENNReal.ofReal (1 + Real.log I.n / Real.log ρ) +
          (A2 σ τ U + A3 σ τ U)) := by
        apply Ex_mono_ae
        intro σ τ
        filter_upwards [lotteryLaw_pos_ae f (Fin I.n)] with U hU
        exact LC_le tb f hf I c C t ρ hρ hn σ τ U hU
    _ = ENNReal.ofReal (1 + Real.log I.n / Real.log ρ) + (Ex f I A2 + Ex f I A3) := by
        rw [Ex_add (X := fun _ _ _ => ENNReal.ofReal (1 + Real.log I.n / Real.log ρ))
          (X' := fun σ τ U => A2 σ τ U + A3 σ τ U) (fun _ _ => measurable_const),
          Ex_const, Ex_add (X := A2) (X' := A3) hmeas2]
    _ ≤ ENNReal.ofReal (1 + Real.log I.n / Real.log ρ) +
          (1 + ENNReal.ofReal (1 + Real.log (1 + A))) := by
        gcongr
        · exact ExA2_le tb f hf I c C t hn
        · exact ExA3_le f I c C t ρ hρ
    _ = ENNReal.ofReal (3 + Real.log I.n / Real.log ρ + Real.log (1 + A)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
end BFLK
open BatchedFacilityLocation.Nonuniform in
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n))
    (t : Lev f) (_ht : (t : ℝ) ≤ fhat f c) (ρ : ℝ) (hρ : 1 < ρ) :
    Ex f I (LC tb f I c C t) ≤
      ENNReal.ofReal (3 + Real.log I.n / Real.log ρ +
        Real.log (1 + (ρ - 1) * (∑ i ∈ C, xi f c (I.loc i) t) / (t : ℝ))) :=
  BFLK.claim412 tb f hf I hI c C t ρ hρ
