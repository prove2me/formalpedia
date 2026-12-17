-- Prove2me | solution 1 for FullNonlocality.bell_functional_eq8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:18:02.22242+00:00
-- url     : https://prove2.me/submissions/e02475af-a340-4ddc-b70c-1dc74403e951

import Mathlib
import Definitions.hex_4b.hex_86.Def_FullNonlocality_LocalContent
import Definitions.hex_c3.hex_d9.Def_FullNonlocality_BellFunctional

set_option autoImplicit false

open BellDetEff.TwoParty

open FullNonlocality
namespace BFAux

variable {n n' mA mB : ℕ}

lemma det_nonneg (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (a : Fin mA) (b : Fin mB)
    (x : Fin n) (y : Fin n') : 0 ≤ deterministic α β a b x y := by
  unfold deterministic; split_ifs <;> norm_num

lemma det_self (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (x : Fin n) (y : Fin n') :
    deterministic α β (α x) (β y) x y = 1 := by
  simp [deterministic]

lemma det_sum (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (x : Fin n) (y : Fin n') :
    ∑ a, ∑ b, deterministic α β a b x y = 1 := by
  rw [Finset.sum_eq_single (α x)]
  · rw [Finset.sum_eq_single (β y)]
    · exact det_self α β x y
    · intro b _ hb
      simp [deterministic, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [deterministic, Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The point-mass weights on the strategy `(α, β)`. -/
noncomputable def pointW (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ :=
  fun α' β' => if α' = α ∧ β' = β then 1 else 0

lemma pointW_weights (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    IsStrategyWeights (pointW α β) := by
  refine ⟨fun α' β' => by unfold pointW; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp [pointW]
    · intro b _ hb; simp [pointW, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [pointW, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma localMix_pointW (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    localMix (pointW α β) = deterministic α β := by
  funext a b x y
  unfold localMix
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp [pointW]
    · intro b' _ hb; simp [pointW, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha
    apply Finset.sum_eq_zero
    intro b' _
    simp [pointW, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isLocal_det (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    IsLocal (deterministic α β : Fin mA → Fin mB → Fin n → Fin n' → ℝ) :=
  ⟨pointW α β, pointW_weights α β, (localMix_pointW α β).symm⟩

lemma term_le_localMix (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
    (hw : IsStrategyWeights w) (α : Fin n → Fin mA) (β : Fin n' → Fin mB)
    (a : Fin mA) (b : Fin mB) (x : Fin n) (y : Fin n') :
    w α β * deterministic α β a b x y ≤ localMix w a b x y := by
  unfold localMix
  have hnn : ∀ α' β', 0 ≤ w α' β' * deterministic α' β' a b x y :=
    fun α' β' => mul_nonneg (hw.1 α' β') (det_nonneg α' β' a b x y)
  calc w α β * deterministic α β a b x y
      ≤ ∑ β', w α β' * deterministic α β' a b x y :=
        Finset.single_le_sum (f := fun β' => w α β' * deterministic α β' a b x y)
          (fun β' _ => hnn α β') (Finset.mem_univ β)
    _ ≤ ∑ α', ∑ β', w α' β' * deterministic α' β' a b x y :=
        Finset.single_le_sum (f := fun α' => ∑ β', w α' β' * deterministic α' β' a b x y)
          (fun α' _ => Finset.sum_nonneg (fun β' _ => hnn α' β')) (Finset.mem_univ α)

lemma localMix_nonneg (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
    (hw : IsStrategyWeights w) (a : Fin mA) (b : Fin mB) (x : Fin n) (y : Fin n') :
    0 ≤ localMix w a b x y := by
  unfold localMix
  exact Finset.sum_nonneg (fun α' _ => Finset.sum_nonneg (fun β' _ =>
    mul_nonneg (hw.1 α' β') (det_nonneg α' β' a b x y)))

/-- Part (i). -/
lemma part1 (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (q : ℝ)
    (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
    (pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : IsStrategyWeights w) (hNL : IsBehaviour pNL)
    (hdec : ∀ a b x y, p a b x y = q * localMix w a b x y + (1 - q) * pNL a b x y)
    (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (hpos : 0 < q * w α β)
    (a : Fin mA) (b : Fin mB) (x : Fin n) (y : Fin n') (hp : p a b x y = 0) :
    deterministic α β a b x y = 0 := by
  have hD := det_nonneg α β a b x y
  have ht := term_le_localMix w hw α β a b x y
  have hNLnn := hNL.1 a b x y
  have hdec' := hdec a b x y
  rw [hp] at hdec'
  have h1 : 0 ≤ (1 - q) * pNL a b x y := mul_nonneg (by linarith) hNLnn
  have h2 : q * localMix w a b x y ≤ 0 := by linarith
  have h3 : (q * w α β) * deterministic α β a b x y ≤ 0 := by
    have := mul_le_mul_of_nonneg_left ht hq0
    nlinarith
  have h4 : deterministic α β a b x y ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hpos hcon
    linarith
  linarith

/-- Part (iii). -/
lemma part3 (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (hp : IsBehaviour p)
    (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hle : ∀ x y, q ≤ p (α x) (β y) x y) : q ≤ localContent p := by
  have hbdd : BddAbove (LocalWeights p) := ⟨1, fun r hr => hr.2.1⟩
  apply le_csSup hbdd
  set r : Fin mA → Fin mB → Fin n → Fin n' → ℝ :=
    fun a b x y => p a b x y - q * deterministic α β a b x y with hr
  have hrnn : ∀ a b x y, 0 ≤ r a b x y := by
    intro a b x y
    simp only [hr]
    by_cases h : α x = a ∧ β y = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [det_self]; linarith [hle x y]
    · have : deterministic α β a b x y = 0 := by simp [deterministic, h]
      rw [this]; linarith [hp.1 a b x y]
  have hrsum : ∀ x y, ∑ a, ∑ b, r a b x y = 1 - q := by
    intro x y
    simp only [hr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp.2 x y, det_sum]
    ring
  by_cases hq : q < 1
  · refine ⟨hq0.le, hq1, deterministic α β, fun a b x y => r a b x y / (1 - q),
      isLocal_det α β, ⟨?_, ?_⟩, ?_⟩
    · intro a b x y; exact div_nonneg (hrnn a b x y) (by linarith)
    · intro x y
      have hsd : ∑ a, ∑ b, r a b x y / (1 - q) = (∑ a, ∑ b, r a b x y) / (1 - q) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_div]
      rw [hsd, hrsum x y, div_self (by linarith)]
    · intro a b x y
      have hne : (1 - q) ≠ 0 := by linarith
      simp only [hr]
      field_simp
      ring
  · have hq1' : q = 1 := le_antisymm hq1 (not_lt.mp hq)
    refine ⟨hq0.le, hq1, deterministic α β, p, isLocal_det α β, hp, ?_⟩
    intro a b x y
    have hzero : r a b x y = 0 := by
      have hs := hrsum x y
      rw [hq1', sub_self] at hs
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => Finset.sum_nonneg (fun b _ => hrnn a b x y))).mp hs a (Finset.mem_univ a)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hrnn a b x y)).mp h1 b
        (Finset.mem_univ b)
    simp only [hr] at hzero
    rw [hq1'] at hzero ⊢
    linarith


lemma bellValue_sum {ι : Type} (s : Finset ι) (I : Fin mA → Fin mB → Fin n → Fin n' → ℝ)
    (f : ι → Fin mA → Fin mB → Fin n → Fin n' → ℝ) :
    bellValue I (fun a b x y => ∑ i ∈ s, f i a b x y) = ∑ i ∈ s, bellValue I (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bellValue]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    simp only [bellValue, Finset.sum_insert hi, mul_add, Finset.sum_add_distrib]

lemma bellValue_smul (I p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (c : ℝ) :
    bellValue I (fun a b x y => c * p a b x y) = c * bellValue I p := by
  simp only [bellValue, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))))

lemma bellValue_det (I : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (α : Fin n → Fin mA)
    (β : Fin n' → Fin mB) :
    bellValue I (deterministic α β) = ∑ x, ∑ y, I (α x) (β y) x y := by
  unfold bellValue
  rw [Finset.sum_comm]
  have h1 : ∀ b : Fin mB, (∑ a, ∑ x, ∑ y, I a b x y * deterministic α β a b x y) =
      ∑ x, ∑ y, ∑ a, I a b x y * deterministic α β a b x y := by
    intro b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (β y)]
  · rw [Finset.sum_eq_single (α x)]
    · rw [det_self, mul_one]
    · intro a _ ha
      simp [deterministic, Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro a _
    simp [deterministic, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `(→)` direction of the zero-pattern criterion: a behaviour with `LC = 0` has a zero on
every deterministic strategy. -/
lemma lc_zero_hits (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (hp : IsBehaviour p)
    (hLC : localContent p = 0) (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    ∃ x y, p (α x) (β y) x y = 0 := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ x y, 0 < p (α x) (β y) x y :=
    fun x y => lt_of_le_of_ne (hp.1 _ _ _ _) (Ne.symm (hcon x y))
  obtain ⟨c, hc0, hc1, hcle⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x y, c ≤ p (α x) (β y) x y := by
    let S : Finset ℝ := insert 1
      (Finset.univ.image (fun xy : Fin n × Fin n' => p (α xy.1) (β xy.2) xy.1 xy.2))
    have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    refine ⟨S.min' hS, ?_, Finset.min'_le S 1 (Finset.mem_insert_self _ _), ?_⟩
    · have hmem := Finset.min'_mem S hS
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h]; norm_num
      · obtain ⟨xy, _, hxy⟩ := Finset.mem_image.mp h
        rw [← hxy]; exact hpos xy.1 xy.2
    · intro x y
      apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
  have := part3 p hp α β c hc0 hc1 hcle
  linarith

end BFAux

/-- The Bell functional (8) (arXiv:2604.26605v1, Sec. II B, p. 3). Let `pQ` be a behaviour and
`I_{abxy} = −1` where `pQ(a, b|x, y) = 0`, `0` elsewhere.
(i) `I(p) ≤ 0` for every behaviour `p` and `I(pQ) = 0` (so `w_Q = w_NS = 0`);
(ii) if `pQ` is fully nonlocal, `I(pL) ≤ −1` for every local distribution `pL` (`w_L ≤ −1`);
(iii) for every Bell functional `I` with `I(p) ≤ w_L` on local and `I(p) ≤ w_NS` on non-signaling
behaviours, a decomposition `pQ = q pL + (1 − q) pNL` (`pL` local, `pNL` non-signaling) gives
`I(pQ) ≤ q w_L + (1 − q) w_NS`, which is `< w_NS` when `q > 0` and `w_L < w_NS`. -/
theorem solution {n n' mA mB : ℕ} (pQ : Fin mA → Fin mB → Fin n → Fin n' → ℝ)
    (hpQ : IsBehaviour pQ) :
    ((∀ p : Fin mA → Fin mB → Fin n → Fin n' → ℝ, IsBehaviour p →
        bellValue (zeroPatternCoeffs pQ) p ≤ 0) ∧
      bellValue (zeroPatternCoeffs pQ) pQ = 0) ∧
    (IsFullyNonlocal pQ → ∀ pL : Fin mA → Fin mB → Fin n → Fin n' → ℝ, IsLocal pL →
        bellValue (zeroPatternCoeffs pQ) pL ≤ -1) ∧
    (∀ (I : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (wL wNS q : ℝ)
        (pL pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ),
        (∀ p, IsLocal p → bellValue I p ≤ wL) →
        (∀ p, IsBehaviour p → NoSignaling p → bellValue I p ≤ wNS) →
        0 ≤ q → q ≤ 1 → IsLocal pL → IsBehaviour pNL → NoSignaling pNL →
        (∀ a b x y, pQ a b x y = q * pL a b x y + (1 - q) * pNL a b x y) →
        bellValue I pQ ≤ q * wL + (1 - q) * wNS ∧
          (0 < q → wL < wNS → bellValue I pQ < wNS)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    unfold bellValue
    apply Finset.sum_nonpos; intro a _
    apply Finset.sum_nonpos; intro b _
    apply Finset.sum_nonpos; intro x _
    apply Finset.sum_nonpos; intro y _
    have h0 := hp.1 a b x y
    unfold zeroPatternCoeffs
    split_ifs <;> nlinarith
  · unfold bellValue
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro y _
    unfold zeroPatternCoeffs
    split_ifs with h
    · rw [h, mul_zero]
    · rw [zero_mul]
  · rintro ⟨hb, hLC⟩ pL ⟨w, hw, rfl⟩
    have hF : ∀ α β, bellValue (zeroPatternCoeffs pQ) (deterministic α β) ≤ -1 := by
      intro α β
      rw [BFAux.bellValue_det]
      obtain ⟨x0, y0, h0⟩ := BFAux.lc_zero_hits pQ hb hLC α β
      have hz : zeroPatternCoeffs pQ (α x0) (β y0) x0 y0 = -1 := by
        simp [zeroPatternCoeffs, h0]
      have hnp : ∀ x y, 0 ≤ -zeroPatternCoeffs pQ (α x) (β y) x y := by
        intro x y; unfold zeroPatternCoeffs; split_ifs <;> norm_num
      have h1 : -zeroPatternCoeffs pQ (α x0) (β y0) x0 y0 ≤
          ∑ y, -zeroPatternCoeffs pQ (α x0) (β y) x0 y :=
        Finset.single_le_sum (f := fun y => -zeroPatternCoeffs pQ (α x0) (β y) x0 y)
          (fun y _ => hnp x0 y) (Finset.mem_univ y0)
      have h2 : ∑ y, -zeroPatternCoeffs pQ (α x0) (β y) x0 y ≤
          ∑ x, ∑ y, -zeroPatternCoeffs pQ (α x) (β y) x y :=
        Finset.single_le_sum (f := fun x => ∑ y, -zeroPatternCoeffs pQ (α x) (β y) x y)
          (fun x _ => Finset.sum_nonneg (fun y _ => hnp x y)) (Finset.mem_univ x0)
      simp only [Finset.sum_neg_distrib] at h1 h2
      linarith
    have hsplit : bellValue (zeroPatternCoeffs pQ) (localMix w) =
        ∑ α, ∑ β, w α β * bellValue (zeroPatternCoeffs pQ) (deterministic α β) := by
      unfold localMix
      rw [BFAux.bellValue_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [BFAux.bellValue_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      exact BFAux.bellValue_smul _ _ _
    rw [hsplit]
    calc ∑ α, ∑ β, w α β * bellValue (zeroPatternCoeffs pQ) (deterministic α β)
        ≤ ∑ α, ∑ β, w α β * (-1) := by
          apply Finset.sum_le_sum; intro α _
          apply Finset.sum_le_sum; intro β _
          exact mul_le_mul_of_nonneg_left (hF α β) (hw.1 α β)
      _ = -1 := by
          simp only [mul_neg, mul_one, Finset.sum_neg_distrib, hw.2]
  · intro I wL wNS q pL pNL hL hNS hq0 hq1 hpL hNLb hNLs hdec
    have hlin : bellValue I pQ = q * bellValue I pL + (1 - q) * bellValue I pNL := by
      have hpt : ∀ a b x y, I a b x y * pQ a b x y =
          q * (I a b x y * pL a b x y) + (1 - q) * (I a b x y * pNL a b x y) := by
        intro a b x y; rw [hdec a b x y]; ring
      simp only [bellValue, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hL pL hpL
    have h2 := hNS pNL hNLb hNLs
    have h3 : q * bellValue I pL ≤ q * wL := mul_le_mul_of_nonneg_left h1 hq0
    have h4 : (1 - q) * bellValue I pNL ≤ (1 - q) * wNS :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    refine ⟨by rw [hlin]; linarith, ?_⟩
    intro hq hw
    have h5 : q * wL < q * wNS := mul_lt_mul_of_pos_left hw hq
    rw [hlin]; linarith
