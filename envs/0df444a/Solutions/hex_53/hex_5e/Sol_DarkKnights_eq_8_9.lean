-- Prove2me | solution 1 for DarkKnights.eq_8_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:33:25.056131+00:00
-- url     : https://prove2.me/submissions/c386d507-a160-4eef-a535-744ade9271d9

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_bb.hex_73.Def_DarkKnights_ActiveBuyerModel

open MeasureTheory DarkKnights

lemma dk89_eq7 (α Z τ k b : ℝ) (hZ : 0 < Z) (hk : 0 < k) :
    firmValue1 α Z τ k b 1 =
      -k + (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, z * k ^ α)
        - τ * ((1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, (z * k ^ α - b)) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set zR := b / k ^ α with hzR
  set S : Set ℝ := {z | zR ≤ z} with hS
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, b ≤ z * k ^ α ↔ zR ≤ z := fun z => (div_le_iff₀ hkα).symm
  have hact : ∀ z : ℝ, defaultAction (assetValue α z k) b (1 * b) =
      if zR ≤ z then Action.repay else Action.liquidate := by
    intro z
    unfold defaultAction assetValue
    have := hiff z
    by_cases h : zR ≤ z
    · rw [if_pos h, if_pos]; constructor <;> intros <;> linarith [this.2 h]
    · rw [if_neg h, if_neg, if_neg]
      · rintro ⟨h1, -⟩; exact h (this.1 (by linarith))
      · rintro ⟨h1, -⟩; exact h (this.1 (by linarith))
  have h1 : (fun z => debtPayoff (assetValue α z k) b (1 * b)
      + 1 * b * liqInd (assetValue α z k) b (1 * b)) = fun _ => b := by
    funext z; unfold debtPayoff liqInd; rw [hact z]
    by_cases h : zR ≤ z <;> simp [h]
  have h2 : (fun z => 1 * b * liqInd (assetValue α z k) b (1 * b))
      = fun z => b - S.indicator (fun _ => b) z := by
    funext z; unfold liqInd; rw [hact z]
    by_cases h : zR ≤ z
    · simp [h, S, Set.indicator_of_mem]
    · simp [h, S]
  have h3 : (fun z => equityPayoff (assetValue α z k) b (1 * b))
      = fun z => S.indicator (fun z => z * k ^ α) z - S.indicator (fun _ => b) z := by
    funext z; unfold equityPayoff assetValue
    have := hact z; unfold assetValue at this; rw [this]
    by_cases h : zR ≤ z
    · simp [h, S]
    · simp [h, S]
  have hI1 : IntegrableOn (S.indicator (fun z : ℝ => z * k ^ α)) (Set.Icc 0 Z) :=
    ((continuous_id.mul continuous_const).integrableOn_Icc).indicator hSm
  have hI2 : IntegrableOn (S.indicator (fun _ : ℝ => b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hvol : (volume.real (Set.Icc (0 : ℝ) Z)) = Z := by
    simp [Real.volume_real_Icc_of_le hZ.le]
  have h4 : S.indicator (fun z => z * k ^ α - b)
      = fun z => S.indicator (fun z => z * k ^ α) z - S.indicator (fun _ => b) z := by
    funext z; by_cases h : z ∈ S <;> simp [h]
  unfold firmValue1 debtValue1 lenderGross1 cdsPrice1 expect
  rw [h1, h2, h3, integral_sub hc hI2, integral_sub hI1 hI2,
    ← setIntegral_indicator hSm, ← setIntegral_indicator hSm, h4, integral_sub hI1 hI2]
  simp only [setIntegral_const, hvol, smul_eq_mul]
  generalize (∫ a in Set.Icc 0 Z, S.indicator (fun z => z * k ^ α) a) = A
  generalize (∫ a in Set.Icc 0 Z, S.indicator (fun _ => b) a) = B
  field_simp
  ring

lemma dk89_fn13_action (a b h : ℝ) (hb : 0 ≤ b) (hh1 : h ≤ 1) :
    (defaultAction a b (h * b) = Action.liquidate ↔ ¬ h * b ≤ a) ∧
      debtPayoff a b (h * b) = if h * b ≤ a then h * b else 0 := by
  have hhb : h * b ≤ b := by nlinarith
  unfold debtPayoff defaultAction
  by_cases hr : h * b ≤ a
  · by_cases hrep : 0 ≤ a - b ∧ (h * b ≤ a → a - h * b ≤ a - b)
    · have : b = h * b := le_antisymm (by linarith [hrep.2 hr]) hhb
      simp only [if_pos hrep, if_pos hr, reduceCtorEq, false_iff, not_not]
      exact ⟨hr, this⟩
    · rw [if_neg hrep, if_pos ⟨hr, by linarith⟩]
      simp [hr]
  · have h1 : ¬ (0 ≤ a - b ∧ (h * b ≤ a → a - h * b ≤ a - b)) := by
      rintro ⟨h1, -⟩; exact hr (by linarith)
    have h2 : ¬ (h * b ≤ a ∧ 0 ≤ a - h * b) := fun h2 => hr h2.1
    rw [if_neg h1, if_neg h2]
    simp [hr]

lemma dk89_fn13_value (α Z k b h : ℝ) (hZ : 0 < Z) (hk : 0 < k) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hh1 : h ≤ 1) (hbZ : b ≤ Z * k ^ α / 2) :
    debtValue1 α Z k b h = h * b - (h * b) ^ 2 / (Z * k ^ α) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set zR := h * b / k ^ α with hzR
  set S : Set ℝ := {z | zR ≤ z} with hS
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, h * b ≤ z * k ^ α ↔ zR ≤ z := fun z => (div_le_iff₀ hkα).symm
  have h1 : (fun z => debtPayoff (assetValue α z k) b (h * b)
      + h * b * liqInd (assetValue α z k) b (h * b)) = fun _ => h * b := by
    funext z
    obtain ⟨hl, hp⟩ := dk89_fn13_action (assetValue α z k) b h hb hh1
    unfold liqInd; rw [hp]
    by_cases hc : h * b ≤ assetValue α z k
    · rw [if_pos hc, if_neg (fun e => (hl.1 e) hc)]; ring
    · rw [if_neg hc, if_pos (hl.2 hc)]; ring
  have h2 : (fun z => h * b * liqInd (assetValue α z k) b (h * b))
      = fun z => h * b - S.indicator (fun _ => h * b) z := by
    funext z
    obtain ⟨hl, -⟩ := dk89_fn13_action (assetValue α z k) b h hb hh1
    have := hiff z
    unfold liqInd assetValue at *
    by_cases hc : zR ≤ z
    · rw [if_neg (fun e => (hl.1 e) (this.2 hc)), Set.indicator_of_mem (show z ∈ S from hc)]
      ring
    · rw [if_pos (hl.2 (fun e => hc (this.1 e))),
        Set.indicator_of_notMem (show z ∉ S from hc)]
      ring
  have hI2 : IntegrableOn (S.indicator (fun _ : ℝ => h * b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hc : IntegrableOn (fun _ : ℝ => h * b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hvol : (volume.real (Set.Icc (0 : ℝ) Z)) = Z := by
    simp [Real.volume_real_Icc_of_le hZ.le]
  have hzR0 : 0 ≤ zR := div_nonneg (mul_nonneg hh hb) hkα.le
  have hzRZ : zR ≤ Z := by
    rw [hzR, div_le_iff₀ hkα]; nlinarith
  have hset : Set.Icc (0 : ℝ) Z ∩ S = Set.Icc zR Z := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, hS, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
  unfold debtValue1 lenderGross1 cdsPrice1 expect
  rw [h1, h2, integral_sub hc hI2, setIntegral_indicator hSm, hset]
  simp only [setIntegral_const, hvol, smul_eq_mul, Real.volume_real_Icc_of_le hzRZ]
  rw [hzR]
  field_simp
  ring

/-- With protection `r = h b < b` the owner renegotiates exactly when `r ≤ a`; with face value
`r` and full protection the owner repays exactly then. -/
lemma dk89_act_lt (a b r : ℝ) (hr : r < b) :
    defaultAction a b r = (if r ≤ a then Action.renegotiate else Action.liquidate) ∧
      defaultAction a r (1 * r) = (if r ≤ a then Action.repay else Action.liquidate) := by
  unfold defaultAction
  constructor
  · rw [if_neg (by rintro ⟨h1, h2⟩; by_cases hra : r ≤ a <;> [linarith [h2 hra]; linarith])]
    by_cases hra : r ≤ a
    · rw [if_pos ⟨hra, by linarith⟩, if_pos hra]
    · rw [if_neg (fun h => hra h.1), if_neg hra]
  · by_cases hra : r ≤ a
    · rw [if_pos ⟨by linarith, fun _ => by linarith⟩, if_pos hra]
    · rw [if_neg (fun h => hra (by linarith [h.1])), if_neg (fun h => hra (by linarith [h.1])),
        if_neg hra]

lemma dk89_point (a b h : ℝ) (hb : 0 ≤ b) (hh1 : h ≤ 1) :
    debtPayoff a b (h * b) = debtPayoff a (h * b) (1 * (h * b)) ∧
      liqInd a b (h * b) = liqInd a (h * b) (1 * (h * b)) ∧
      equityPayoff a b (h * b) = equityPayoff a (h * b) (1 * (h * b)) := by
  rcases (show h * b ≤ b by nlinarith).lt_or_eq with hlt | heq
  · obtain ⟨e1, e2⟩ := dk89_act_lt a b (h * b) hlt
    unfold debtPayoff liqInd equityPayoff
    rw [e1, e2]
    by_cases hra : h * b ≤ a <;> simp [hra]
  · rw [heq, one_mul]; exact ⟨rfl, rfl, rfl⟩

lemma dk89_reduce (α Z τ k b h : ℝ) (hb : 0 ≤ b) (hh1 : h ≤ 1) :
    firmValue1 α Z τ k b h = firmValue1 α Z τ k (h * b) 1 := by
  have e1 := fun z => (dk89_point (assetValue α z k) b h hb hh1).1
  have e2 := fun z => (dk89_point (assetValue α z k) b h hb hh1).2.1
  have e3 := fun z => (dk89_point (assetValue α z k) b h hb hh1).2.2
  unfold firmValue1 debtValue1 lenderGross1 cdsPrice1
  simp only [e1, e2, e3, one_mul]

/-- Closed form of `V(k, r, 1)` for `k > 0` and `0 ≤ r ≤ Z k^α`, with `u = r / k^α`. -/
lemma dk89_closed (α Z τ k r : ℝ) (hZ : 0 < Z) (hk : 0 < k) (hr : 0 ≤ r)
    (hrZ : r ≤ Z * k ^ α) :
    firmValue1 α Z τ k r 1 = -k + (k ^ α / Z) *
      (τ * (r / k ^ α) * (Z - r / k ^ α) + (1 - τ) * (Z ^ 2 - (r / k ^ α) ^ 2) / 2) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set u := r / k ^ α with hu
  have hu0 : 0 ≤ u := div_nonneg hr hkα.le
  have huZ : u ≤ Z := by rw [hu, div_le_iff₀ hkα]; linarith
  have hset : Set.Icc (0 : ℝ) Z ∩ {z | u ≤ z} = Set.Icc u Z := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
  have hI : ∀ f : ℝ → ℝ, ∫ z in Set.Icc u Z, f z = ∫ z in u..Z, f z := fun f => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le huZ]
  have hru : r = u * k ^ α := by rw [hu]; field_simp
  have i1 : ∫ z in u..Z, z * k ^ α = (Z ^ 2 - u ^ 2) / 2 * k ^ α := by
    rw [intervalIntegral.integral_mul_const, integral_id]
  have i2 : ∫ z in u..Z, (z * k ^ α - r) = (Z ^ 2 - u ^ 2) / 2 * k ^ α - (Z - u) * r := by
    rw [intervalIntegral.integral_sub ((continuous_mul_const (k ^ α)).intervalIntegrable _ _)
      intervalIntegrable_const, i1, intervalIntegral.integral_const, smul_eq_mul]
  rw [dk89_eq7 α Z τ k r hZ hk, hset, hI, hI, i1, i2, hru]
  field_simp
  ring

lemma dk89_upper (α Z τ k r : ℝ) (hZ : 0 < Z) (hτ0 : 0 ≤ τ) (hk : 0 < k)
    (hr : 0 ≤ r) :
    firmValue1 α Z τ k r 1 ≤ -k + Z * k ^ α / (2 * (1 + τ)) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hpos : 0 ≤ Z * k ^ α / (2 * (1 + τ)) := by positivity
  rcases le_or_gt r (Z * k ^ α) with hrZ | hrZ
  · rw [dk89_closed α Z τ k r hZ hk hr hrZ]
    set u := r / k ^ α
    -- the bracket equals Z²/(2(1+τ)) − (1+τ)/2 · (u − τZ/(1+τ))²
    have key : τ * u * (Z - u) + (1 - τ) * (Z ^ 2 - u ^ 2) / 2
        = Z ^ 2 / (2 * (1 + τ)) - (1 + τ) / 2 * (u - τ * Z / (1 + τ)) ^ 2 := by
      field_simp; ring
    rw [key]
    have : (k ^ α / Z) * (Z ^ 2 / (2 * (1 + τ))) = Z * k ^ α / (2 * (1 + τ)) := by
      field_simp
    have : 0 ≤ (k ^ α / Z) * ((1 + τ) / 2 * (u - τ * Z / (1 + τ)) ^ 2) := by positivity
    nlinarith
  · rw [dk89_eq7 α Z τ k r hZ hk]
    have hset : Set.Icc (0 : ℝ) Z ∩ {z | r / k ^ α ≤ z} = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h2⟩, h3⟩
      rw [div_le_iff₀ hkα] at h3
      nlinarith
    rw [hset]
    simp only [Measure.restrict_empty, integral_zero_measure, mul_zero, sub_zero]
    linarith

lemma dk89_at_star (α Z τ k : ℝ) (hZ : 0 < Z) (hτ0 : 0 ≤ τ) (hk : 0 < k) :
    firmValue1 α Z τ k (Z * k ^ α * τ / (1 + τ)) 1 = -k + Z * k ^ α / (2 * (1 + τ)) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  rw [dk89_closed α Z τ k _ hZ hk (by positivity)
    (by rw [div_le_iff₀ (by linarith)]; nlinarith [mul_pos hZ hkα])]
  field_simp
  ring

/-- At `k = 0` the asset value is `0` and every `V(0, r, 1)` with `r ≥ 0` is `0`. -/
lemma dk89_zero (α Z τ r : ℝ) (hα : 0 < α) (hr : 0 ≤ r) : firmValue1 α Z τ 0 r 1 = 0 := by
  have ha : ∀ z, assetValue α z 0 = 0 := fun z => by
    simp [assetValue, Real.zero_rpow hα.ne']
  unfold firmValue1 debtValue1 lenderGross1 cdsPrice1
  simp only [ha, one_mul]
  rcases hr.lt_or_eq with hr | hr
  · have hn : ¬ r ≤ 0 := not_le.mpr hr
    simp [debtPayoff, liqInd, equityPayoff, defaultAction, hn, expect]
  · subst hr
    simp [debtPayoff, liqInd, equityPayoff, defaultAction, expect]

/-- `V(k, b, hfun k b) ≤ −k + Z k^α/(2(1+τ))` for every `k, b ≥ 0`. -/
lemma dk89_bound (α Z τ : ℝ) (hα : 0 < α) (hZ : 0 < Z) (hτ0 : 0 ≤ τ)
    (k b h : ℝ) (hk : 0 ≤ k) (hb : 0 ≤ b) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    firmValue1 α Z τ k b h ≤ -k + Z * k ^ α / (2 * (1 + τ)) := by
  rw [dk89_reduce α Z τ k b h hb hh.2]
  rcases hk.lt_or_eq with hk | hk
  · exact dk89_upper α Z τ k _ hZ hτ0 hk (mul_nonneg hh.1 hb)
  · subst hk; rw [dk89_zero α Z τ _ hα (mul_nonneg hh.1 hb), Real.zero_rpow hα.ne']; simp

lemma dk89_value (α Z τ : ℝ) (hα : 0 < α) (hZ : 0 < Z) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (k h : ℝ) (hk : 0 ≤ k) (hbr : IsLenderBR1 α Z k (Z * k ^ α * τ / (1 + τ)) h) :
    firmValue1 α Z τ k (Z * k ^ α * τ / (1 + τ)) h = -k + Z * k ^ α / (2 * (1 + τ)) := by
  set bs := Z * k ^ α * τ / (1 + τ) with hbs
  have hbs0 : 0 ≤ bs := by positivity
  obtain ⟨hh, hopt⟩ := hbr
  rw [dk89_reduce α Z τ k bs h hbs0 hh.2]
  rcases hk.lt_or_eq with hk | hk
  · have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
    have hA : 0 < Z * k ^ α := mul_pos hZ hkα
    have hbsZ : bs ≤ Z * k ^ α / 2 := by
      rw [hbs, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    -- the lender's best response protects all of `b*`
    have hhb : h * bs = bs := by
      have e := hopt 1 ⟨zero_le_one, le_rfl⟩
      rw [dk89_fn13_value α Z k bs 1 hZ hk hbs0 zero_le_one le_rfl hbsZ,
        dk89_fn13_value α Z k bs h hZ hk hbs0 hh.1 hh.2 hbsZ] at e
      have hle : h * bs ≤ bs := by nlinarith [hh.2]
      by_contra hne
      have hlt : h * bs < bs := lt_of_le_of_ne hle hne
      have hsum : 0 < Z * k ^ α - (bs + h * bs) := by nlinarith [mul_nonneg hh.1 hbs0]
      have : 0 < (bs - h * bs) * (Z * k ^ α - (bs + h * bs)) / (Z * k ^ α) := by
        apply div_pos _ hA; exact mul_pos (by linarith) hsum
      have e2 : 1 * bs - (1 * bs) ^ 2 / (Z * k ^ α) - (h * bs - (h * bs) ^ 2 / (Z * k ^ α))
          = (bs - h * bs) * (Z * k ^ α - (bs + h * bs)) / (Z * k ^ α) := by
        field_simp; ring
      linarith
    rw [hhb]
    exact dk89_at_star α Z τ k hZ hτ0 hk
  · subst hk; rw [dk89_zero α Z τ _ hα (mul_nonneg hh.1 hbs0), Real.zero_rpow hα.ne']; simp

theorem solution (α Z τ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hfun : ℝ → ℝ → ℝ)
    (hbr : ∀ k b : ℝ, 0 ≤ k → 0 ≤ b → DarkKnights.IsLenderBR1 α Z k b (hfun k b)) :
    let bstar : ℝ → ℝ := fun k => Z * k ^ α * τ / (1 + τ)
    let kstar : ℝ := (α * Z / (2 * (1 + τ))) ^ (1 / (1 - α))
    (∀ k : ℝ, 0 ≤ k → ∀ b : ℝ, 0 ≤ b →
        DarkKnights.firmValue1 α Z τ k b (hfun k b)
          ≤ DarkKnights.firmValue1 α Z τ k (bstar k) (hfun k (bstar k))) ∧
      ∀ k : ℝ, 0 ≤ k →
        DarkKnights.firmValue1 α Z τ k (bstar k) (hfun k (bstar k))
          ≤ DarkKnights.firmValue1 α Z τ kstar (bstar kstar) (hfun kstar (bstar kstar)) := by
  intro bstar kstar
  have hbs0 : ∀ k, 0 ≤ k → 0 ≤ bstar k := fun k hk => by
    simp only [bstar]; positivity
  have hV : ∀ k, 0 ≤ k →
      firmValue1 α Z τ k (bstar k) (hfun k (bstar k)) = -k + Z * k ^ α / (2 * (1 + τ)) :=
    fun k hk => dk89_value α Z τ hα hZ hτ0 hτ1 k _ hk (hbr k _ hk (hbs0 k hk))
  refine ⟨fun k hk b hb => ?_, fun k hk => ?_⟩
  · rw [hV k hk]
    exact dk89_bound α Z τ hα hZ hτ0 k b _ hk hb (hbr k b hk hb).1
  · set c := Z / (2 * (1 + τ)) with hc
    have hc0 : 0 < c := by positivity
    have hks0 : 0 < kstar := by simp only [kstar]; positivity
    rw [hV k hk, hV kstar hks0.le]
    -- kstar^(1−α) = α c
    have hks : kstar ^ (1 - α) = α * c := by
      simp only [kstar]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
      rw [hc]; ring
    have hsplit : kstar = kstar ^ α * kstar ^ (1 - α) := by
      rw [← Real.rpow_add hks0]; simp
    have amgm := Real.geom_mean_le_arith_mean2_weighted hα.le (by linarith : 0 ≤ 1 - α) hk
      hks0.le (by ring)
    have e1 : Z * k ^ α / (2 * (1 + τ)) = c * k ^ α := by rw [hc]; ring
    have e2 : Z * kstar ^ α / (2 * (1 + τ)) = c * kstar ^ α := by rw [hc]; ring
    rw [e1, e2]
    -- α c k^α = k^α kstar^(1−α) ≤ α k + (1−α) kstar, and α c kstar^α = kstar
    rw [hks] at amgm hsplit
    have : α * (-k + c * k ^ α) ≤ α * (-kstar + c * kstar ^ α) := by nlinarith
    exact le_of_mul_le_mul_left this hα
