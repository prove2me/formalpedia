-- Prove2me | solution 1 for LPCA.perVertexBarcodeStability
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-13T22:21:11.729584+00:00
-- url     : https://prove2.me/submissions/66f0afc8-9711-44f3-9d66-d9ceb49a0b14

import Definitions.hex_19.hex_b0.Def_LPCA_BottleneckDistance_Defs
import Definitions.hex_71.hex_71.Def_LPCA_Solutions_LPCA_InterleavedFiltrations_Defs
import Definitions.hex_d2.hex_24.Def_LPCA_Solutions_LPCA_IntervalRankInvariant_BarcodeUniqueness20261026_Defs
import Definitions.hex_de.hex_c0.Def_LPCA_Solutions_LPCA_GradedSupportRestriction_MinusOne20261025_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_7a.hex_d2.Def_LPCA_Solutions_LPCA_ComplexRestrictionInterleaving_Defs
import Definitions.hex_43.hex_91.Def_LPCA_Solutions_LPCA_IntervalBarcodeUniqueness_BarcodeUniqueness20261026_Defs
import Theorems.hex_59.hex_48.Thm_LPCA_supportPiecePersistence_interval_decomposition



set_option autoImplicit false

open CategoryTheory

namespace LPCA.Stab

/-- Every finite endpoint of `J` lies in `C`. -/
def EndpointsIn (C : Finset ℝ) (J : Set ℝ) : Prop :=
  (BddBelow J → sInf J ∈ C) ∧ (BddAbove J → sSup J ∈ C)

/-- Every finite endpoint of `J` lies within `δ` of `C`. -/
def EndpointsNear (C : Finset ℝ) (δ : ℝ) (J : Set ℝ) : Prop :=
  (BddBelow J → ∃ c ∈ C, |sInf J - c| ≤ δ) ∧ (BddAbove J → ∃ c ∈ C, |sSup J - c| ≤ δ)

/-- Distinct points of `C` are at distance at least `γ`. -/
def Separated (C : Finset ℝ) (γ : ℝ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → γ ≤ |c - c'|

/-- `x` is at distance more than `δ` from every point of `C`. -/
def FarFrom (C : Finset ℝ) (δ x : ℝ) : Prop :=
  ∀ c ∈ C, δ < |x - c|

end LPCA.Stab


set_option autoImplicit false

open CategoryTheory

namespace LPCA.Stab

/-- The diameter of `s` is at most the diameter of `t` plus twice their Hausdorff distance. -/
theorem mt_ediam_le_ediam_add {α : Type*} [PseudoEMetricSpace α] (s t : Set α) :
    Metric.ediam s ≤ Metric.ediam t + 2 * Metric.hausdorffEDist s t := by
  apply Metric.ediam_le
  intro x hx y hy
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hb
  have hH : Metric.hausdorffEDist s t ≠ ⊤ := by
    intro h
    rw [h] at hb
    simp at hb
  set r : ENNReal := Metric.hausdorffEDist s t + ((ε / 2 : NNReal) : ENNReal) with hr
  have hHr : Metric.hausdorffEDist s t < r := by
    apply ENNReal.lt_add_right hH
    have : (0 : NNReal) < ε / 2 := by positivity
    exact_mod_cast this.ne'
  obtain ⟨x', hx', hxx'⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx hHr
  obtain ⟨y', hy', hyy'⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hHr
  have hε2 : ((ε / 2 : NNReal) : ENNReal) + ((ε / 2 : NNReal) : ENNReal) = (ε : ENNReal) := by
    rw [← ENNReal.coe_add, add_halves]
  calc edist x y ≤ edist x x' + edist x' y' + edist y' y := edist_triangle4 x x' y' y
    _ ≤ r + Metric.ediam t + r := by
        refine add_le_add (add_le_add hxx'.le (Metric.edist_le_ediam_of_mem hx' hy')) ?_
        rw [edist_comm]; exact hyy'.le
    _ = Metric.ediam t + 2 * Metric.hausdorffEDist s t + ε := by
        rw [hr, ← hε2, two_mul]
        ring

theorem mt_arith {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (2 * a) + 2 * ENNReal.ofReal b = ENNReal.ofReal (2 * (a + b)) := by
  have h2 : (2 : ENNReal) * ENNReal.ofReal b = ENNReal.ofReal (2 * b) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

theorem matching_mono {js ks : List NonemptyRealInterval} {δ δ' : ℝ} (h : δ ≤ δ')
    (hm : IntervalListMatching js ks δ) : IntervalListMatching js ks δ' := by
  obtain ⟨m, hinj, hH, hjs, hks⟩ := hm
  refine ⟨m, hinj, ?_, ?_, ?_⟩
  · intro a c hac
    exact (hH a c hac).trans (ENNReal.ofReal_le_ofReal h)
  · intro a ha
    exact (hjs a ha).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro c hc
    exact (hks c hc).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem matching_symm {js ks : List NonemptyRealInterval} {δ : ℝ}
    (hm : IntervalListMatching js ks δ) : IntervalListMatching ks js δ := by
  classical
  obtain ⟨m, hinj, hH, hjs, hks⟩ := hm
  let m' : Fin ks.length → Option (Fin js.length) := fun c =>
    if h : ∃ a, m a = some c then some (Classical.choose h) else none
  have key : ∀ c a, m' c = some a ↔ m a = some c := by
    intro c a
    constructor
    · intro h
      simp only [m'] at h
      split_ifs at h with h0
      · cases h
        exact Classical.choose_spec h0
    · intro h
      have h0 : ∃ a, m a = some c := ⟨a, h⟩
      simp only [m', dif_pos h0]
      congr 1
      exact hinj _ _ c (Classical.choose_spec h0) h
  refine ⟨m', ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ a h1 h2
    rw [key] at h1 h2
    rw [h1] at h2
    exact Option.some.inj h2
  · intro c a h
    rw [key] at h
    rw [Metric.hausdorffEDist_comm]
    exact hH a c h
  · intro c h
    apply hks c
    intro a ha
    rw [← key] at ha
    rw [ha] at h
    cases h
  · intro a h
    apply hjs a
    cases hma : m a with
    | none => rfl
    | some c => exact absurd ((key c a).2 hma) (h c)

theorem matching_trans {js ls ks : List NonemptyRealInterval} {δ₁ δ₂ : ℝ}
    (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
    (m₁ : IntervalListMatching js ls δ₁) (m₂ : IntervalListMatching ls ks δ₂) :
    IntervalListMatching js ks (δ₁ + δ₂) := by
  obtain ⟨f, fi, fH, fJ, fK⟩ := m₁
  obtain ⟨g, gi, gH, gJ, gK⟩ := m₂
  refine ⟨fun a => (f a).bind g, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb
    obtain ⟨l, hl, hlc⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨l', hl', hlc'⟩ := Option.bind_eq_some_iff.1 hb
    have : l = l' := gi l l' c hlc hlc'
    subst this
    exact fi a b l hl hl'
  · intro a c h
    obtain ⟨l, hl, hlc⟩ := Option.bind_eq_some_iff.1 h
    calc Metric.hausdorffEDist (js.get a).1 (ks.get c).1
        ≤ Metric.hausdorffEDist (js.get a).1 (ls.get l).1
          + Metric.hausdorffEDist (ls.get l).1 (ks.get c).1 := Metric.hausdorffEDist_triangle
      _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ := add_le_add (fH a l hl) (gH l c hlc)
      _ = ENNReal.ofReal (δ₁ + δ₂) := (ENNReal.ofReal_add h₁ h₂).symm
  · intro a h
    cases hfa : f a with
    | none =>
      exact (fJ a hfa).trans (ENNReal.ofReal_le_ofReal (by linarith))
    | some l =>
      have hgl : g l = none := by simpa [hfa] using h
      calc Metric.ediam (js.get a).1
          ≤ Metric.ediam (ls.get l).1 + 2 * Metric.hausdorffEDist (js.get a).1 (ls.get l).1 :=
            mt_ediam_le_ediam_add _ _
        _ ≤ ENNReal.ofReal (2 * δ₂) + 2 * ENNReal.ofReal δ₁ := by
            gcongr
            · exact gJ l hgl
            · exact fH a l hfa
        _ = ENNReal.ofReal (2 * (δ₁ + δ₂)) := by rw [mt_arith h₂ h₁, add_comm δ₂]
  · intro c h
    by_cases hc : ∃ l, g l = some c
    · obtain ⟨l, hl⟩ := hc
      have hl' : ∀ a, f a ≠ some l := by
        intro a ha
        apply h a
        simp [ha, hl]
      calc Metric.ediam (ks.get c).1
          ≤ Metric.ediam (ls.get l).1 + 2 * Metric.hausdorffEDist (ks.get c).1 (ls.get l).1 :=
            mt_ediam_le_ediam_add _ _
        _ ≤ ENNReal.ofReal (2 * δ₁) + 2 * ENNReal.ofReal δ₂ := by
            gcongr
            · exact fK l hl'
            · rw [Metric.hausdorffEDist_comm]; exact gH l c hl
        _ = ENNReal.ofReal (2 * (δ₁ + δ₂)) := mt_arith h₁ h₂
    · push Not at hc
      exact (gK c hc).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem bottleneck_le_of_matching {js ks : List NonemptyRealInterval} {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : IntervalListMatching js ks δ) :
    intervalListBottleneckDistance js ks ≤ ENNReal.ofReal δ := by
  unfold intervalListBottleneckDistance
  exact iInf_le_of_le δ (iInf_le_of_le hδ (iInf_le _ hm))

theorem chain_matching (B : ℝ → Set (List NonemptyRealInterval))
    (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, (B t).Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hloc : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ r > 0, ∀ s' ∈ Set.Icc (0:ℝ) 1, |s' - s| < r →
      ∀ D ∈ B s, ∀ D' ∈ B s', IntervalListMatching D D' (ε * |s' - s|)) :
    ∀ D ∈ B 0, ∀ D' ∈ B 1, IntervalListMatching D D' ε := by
  let S : Set ℝ := {t | t ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ D ∈ B 0, ∀ D' ∈ B t, IntervalListMatching D D' (ε * t)}
  have h0mem : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h0S : (0:ℝ) ∈ S := by
    refine ⟨h0mem, ?_⟩
    obtain ⟨r, hr, h⟩ := hloc 0 h0mem
    intro D hD D' hD'
    have := h 0 h0mem (by simpa using hr) D hD D' hD'
    simpa using this
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hτ0 : 0 ≤ sSup S := le_csSup hbdd h0S
  have hτ1 : sSup S ≤ 1 := csSup_le ⟨0, h0S⟩ (fun t ht => ht.1.2)
  have hτmem : sSup S ∈ Set.Icc (0:ℝ) 1 := ⟨hτ0, hτ1⟩
  obtain ⟨r, hr, hloc'⟩ := hloc (sSup S) hτmem
  have hτS : sSup S ∈ S := by
    refine ⟨hτmem, ?_⟩
    obtain ⟨t, htS, ht⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (show sSup S - r < sSup S by linarith)
    have htτ : t ≤ sSup S := le_csSup hbdd htS
    intro D hD D' hD'
    obtain ⟨Dt, hDt⟩ := hB t htS.1
    have m1 := htS.2 D hD Dt hDt
    have m2 := hloc' t htS.1 (by rw [abs_lt]; constructor <;> linarith) D' hD' Dt hDt
    have m2' := matching_symm m2
    have := matching_trans (mul_nonneg hε htS.1.1) (mul_nonneg hε (abs_nonneg _)) m1 m2'
    have e : ε * t + ε * |t - sSup S| = ε * sSup S := by
      rw [abs_of_nonpos (by linarith)]; ring
    rwa [e] at this
  have hτ1' : sSup S = 1 := by
    by_contra hne
    have hlt : sSup S < 1 := lt_of_le_of_ne hτ1 hne
    have ht'mem : min 1 (sSup S + r / 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hτt' : sSup S < min 1 (sSup S + r / 2) := lt_min hlt (by linarith)
    have ht'le : min 1 (sSup S + r / 2) ≤ sSup S + r / 2 := min_le_right _ _
    have ht'S : min 1 (sSup S + r / 2) ∈ S := by
      refine ⟨ht'mem, ?_⟩
      intro D hD D' hD'
      obtain ⟨Dτ, hDτ⟩ := hB (sSup S) hτmem
      have m1 := hτS.2 D hD Dτ hDτ
      have m2 := hloc' _ ht'mem (by rw [abs_lt]; constructor <;> linarith) Dτ hDτ D' hD'
      have := matching_trans (mul_nonneg hε hτ0) (mul_nonneg hε (abs_nonneg _)) m1 m2
      have e : ε * sSup S + ε * |min 1 (sSup S + r / 2) - sSup S|
          = ε * min 1 (sSup S + r / 2) := by
        rw [abs_of_nonneg (by linarith)]; ring
      rwa [e] at this
    have := le_csSup hbdd ht'S
    linarith
  intro D hD D' hD'
  have h1S : (1:ℝ) ∈ S := hτ1' ▸ hτS
  have := h1S.2 D hD D' hD'
  simpa using this

end LPCA.Stab


set_option autoImplicit false

open CategoryTheory

namespace LPCA.Stab

/-! ### Indicator and counting helpers -/

noncomputable def pm_ind (P : Prop) : ℕ := by classical exact if P then 1 else 0

lemma pm_ind_pos {P : Prop} (h : P) : pm_ind P = 1 := by
  unfold pm_ind; exact if_pos h

lemma pm_ind_neg {P : Prop} (h : ¬P) : pm_ind P = 0 := by
  unfold pm_ind; exact if_neg h

noncomputable def pm_cnt (P : NonemptyRealInterval → Prop) : List NonemptyRealInterval → ℕ
  | [] => 0
  | J :: L => pm_cnt P L + pm_ind (P J)

lemma pm_cnt_nil (P : NonemptyRealInterval → Prop) : pm_cnt P [] = 0 := rfl

lemma pm_cnt_cons (P : NonemptyRealInterval → Prop) (J : NonemptyRealInterval)
    (L : List NonemptyRealInterval) : pm_cnt P (J :: L) = pm_cnt P L + pm_ind (P J) := rfl

lemma pm_cnt_congr (P Q : NonemptyRealInterval → Prop) (L : List NonemptyRealInterval)
    (h : ∀ J ∈ L, (P J ↔ Q J)) : pm_cnt P L = pm_cnt Q L := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    rw [pm_cnt_cons, pm_cnt_cons, ih (fun K hK => h K (List.mem_cons_of_mem _ hK)),
      propext (h J List.mem_cons_self)]

lemma pm_cnt_eq_zero (P : NonemptyRealInterval → Prop) (L : List NonemptyRealInterval)
    (h : ∀ J ∈ L, ¬ P J) : pm_cnt P L = 0 := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    rw [pm_cnt_cons, ih (fun K hK => h K (List.mem_cons_of_mem _ hK)),
      pm_ind_neg (h J List.mem_cons_self)]

lemma pm_cov_eq (a b : ℝ) (L : List NonemptyRealInterval) :
    realIntervalCoverage a b L = pm_cnt (fun J => a ∈ J.1 ∧ b ∈ J.1) L := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    rw [pm_cnt_cons, ← ih]
    unfold realIntervalCoverage
    rw [List.countP_cons]
    by_cases h : a ∈ J.1 ∧ b ∈ J.1
    · rw [pm_ind_pos h]; simp [h]
    · rw [pm_ind_neg h]; simp [h]

lemma pm_cnt_eq_sum (P : NonemptyRealInterval → Prop) (L : List NonemptyRealInterval) :
    pm_cnt P L = ∑ a : Fin L.length, pm_ind (P (L.get a)) := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    rw [pm_cnt_cons, ih]
    show _ = ∑ a : Fin (L.length + 1), pm_ind (P ((J :: L).get a))
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    ring

open Classical in
lemma pm_card_eq (P : NonemptyRealInterval → Prop) (L : List NonemptyRealInterval)
    [Fintype {a : Fin L.length // P (L.get a)}] :
    Fintype.card {a : Fin L.length // P (L.get a)} = pm_cnt P L := by
  rw [pm_cnt_eq_sum, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : P (L.get a)
  · rw [pm_ind_pos h, if_pos h]
  · rw [pm_ind_neg h, if_neg h]


/-! ### Convexity helpers -/

lemma pm_mem_of {J : Set ℝ} (hJ : IsTimeInterval J) {s u p : ℝ} (hs : s ∈ J) (hu : u ∈ J)
    (h1 : s ≤ p) (h2 : p ≤ u) : p ∈ J := hJ h1 h2 hs hu

lemma pm_endpointsNear_of_in {C : Finset ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {J : Set ℝ}
    (h : EndpointsIn C J) : EndpointsNear C δ J :=
  ⟨fun hb => ⟨sInf J, h.1 hb, by simpa using hδ⟩,
   fun hb => ⟨sSup J, h.2 hb, by simpa using hδ⟩⟩

lemma pm_sep_eq {C : Finset ℝ} {γ : ℝ} (hsep : Separated C γ) {c c' : ℝ} (hc : c ∈ C)
    (hc' : c' ∈ C) (h : |c - c'| < γ) : c = c' := by
  by_contra hne
  exact absurd (hsep c hc c' hc' hne) (not_le.mpr h)

/-! ### Keys -/

noncomputable def pm_lk (C : Finset ℝ) (δ : ℝ) (J : Set ℝ) : Option ℝ := by
  classical
  exact if h : BddBelow J ∧ ∃ c ∈ C, |sInf J - c| ≤ δ then some (Classical.choose h.2) else none

noncomputable def pm_uk (C : Finset ℝ) (δ : ℝ) (J : Set ℝ) : Option ℝ := by
  classical
  exact if h : BddAbove J ∧ ∃ c ∈ C, |sSup J - c| ≤ δ then some (Classical.choose h.2) else none

noncomputable def pm_key (C : Finset ℝ) (δ : ℝ) (J : Set ℝ) : Option ℝ × Option ℝ :=
  (pm_lk C δ J, pm_uk C δ J)

lemma pm_lk_some {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} {c : ℝ} (h : pm_lk C δ J = some c) :
    c ∈ C ∧ BddBelow J ∧ |sInf J - c| ≤ δ := by
  unfold pm_lk at h
  split_ifs at h with h'
  · cases h
    exact ⟨(Classical.choose_spec h'.2).1, h'.1, (Classical.choose_spec h'.2).2⟩

lemma pm_uk_some {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} {c : ℝ} (h : pm_uk C δ J = some c) :
    c ∈ C ∧ BddAbove J ∧ |sSup J - c| ≤ δ := by
  unfold pm_uk at h
  split_ifs at h with h'
  · cases h
    exact ⟨(Classical.choose_spec h'.2).1, h'.1, (Classical.choose_spec h'.2).2⟩

lemma pm_lk_none {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} (hN : EndpointsNear C δ J)
    (h : pm_lk C δ J = none) : ¬ BddBelow J := by
  intro hb
  unfold pm_lk at h
  rw [dif_pos ⟨hb, hN.1 hb⟩] at h
  cases h

lemma pm_uk_none {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} (hN : EndpointsNear C δ J)
    (h : pm_uk C δ J = none) : ¬ BddAbove J := by
  intro hb
  unfold pm_uk at h
  rw [dif_pos ⟨hb, hN.2 hb⟩] at h
  cases h

lemma pm_lk_none_of {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} (h : ¬ BddBelow J) :
    pm_lk C δ J = none := by
  unfold pm_lk
  rw [dif_neg (fun h' => h h'.1)]

lemma pm_uk_none_of {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} (h : ¬ BddAbove J) :
    pm_uk C δ J = none := by
  unfold pm_uk
  rw [dif_neg (fun h' => h h'.1)]

lemma pm_lk_eq_of {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    {J : Set ℝ} {c : ℝ} (hb : BddBelow J) (hc : c ∈ C) (hd : |sInf J - c| ≤ δ) :
    pm_lk C δ J = some c := by
  have hex : BddBelow J ∧ ∃ c ∈ C, |sInf J - c| ≤ δ := ⟨hb, c, hc, hd⟩
  obtain ⟨c'', hc''⟩ : ∃ c'', pm_lk C δ J = some c'' := by
    unfold pm_lk; rw [dif_pos hex]; exact ⟨_, rfl⟩
  obtain ⟨h1, -, h3⟩ := pm_lk_some hc''
  rw [hc'']
  congr 1
  refine pm_sep_eq hsep h1 hc ?_
  calc |c'' - c| = |(sInf J - c) - (sInf J - c'')| := by ring_nf
    _ ≤ |sInf J - c| + |sInf J - c''| := abs_sub _ _
    _ < γ := by linarith

lemma pm_uk_eq_of {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    {J : Set ℝ} {c : ℝ} (hb : BddAbove J) (hc : c ∈ C) (hd : |sSup J - c| ≤ δ) :
    pm_uk C δ J = some c := by
  have hex : BddAbove J ∧ ∃ c ∈ C, |sSup J - c| ≤ δ := ⟨hb, c, hc, hd⟩
  obtain ⟨c'', hc''⟩ : ∃ c'', pm_uk C δ J = some c'' := by
    unfold pm_uk; rw [dif_pos hex]; exact ⟨_, rfl⟩
  obtain ⟨h1, -, h3⟩ := pm_uk_some hc''
  rw [hc'']
  congr 1
  refine pm_sep_eq hsep h1 hc ?_
  calc |c'' - c| = |(sSup J - c) - (sSup J - c'')| := by ring_nf
    _ ≤ |sSup J - c| + |sSup J - c''| := abs_sub _ _
    _ < γ := by linarith

/-- For sets with exact endpoints in `C`, the lower key is the infimum. -/
lemma pm_lk_in {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (h1 : δ < γ)
    {J : Set ℝ} (hJ : EndpointsIn C J) {c : ℝ} (h : pm_lk C δ J = some c) : sInf J = c := by
  obtain ⟨hc, hb, hd⟩ := pm_lk_some h
  exact pm_sep_eq hsep (hJ.1 hb) hc (lt_of_le_of_lt hd h1)

lemma pm_uk_in {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (h1 : δ < γ)
    {J : Set ℝ} (hJ : EndpointsIn C J) {c : ℝ} (h : pm_uk C δ J = some c) : sSup J = c := by
  obtain ⟨hc, hb, hd⟩ := pm_uk_some h
  exact pm_sep_eq hsep (hJ.2 hb) hc (lt_of_le_of_lt hd h1)

/-- Keys of a nonempty set with both keys finite are ordered and separated. -/
lemma pm_key_order {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    {J : Set ℝ} (hne : J.Nonempty) {c c' : ℝ} (hl : pm_lk C δ J = some c)
    (hu : pm_uk C δ J = some c') (hcc : c ≠ c') : c + γ ≤ c' := by
  obtain ⟨hc, hb, hd⟩ := pm_lk_some hl
  obtain ⟨hc', hb', hd'⟩ := pm_uk_some hu
  have hle : sInf J ≤ sSup J := csInf_le_csSup hne hb hb'
  have hs := hsep c hc c' hc' hcc
  rw [abs_le] at hd hd'
  rcases le_or_gt c c' with h | h
  · rw [abs_of_nonpos (by linarith)] at hs; linarith
  · rw [abs_of_pos (by linarith)] at hs; linarith


/-! ### Reach facts from keys -/

lemma pm_lk_some_facts {C : Finset ℝ} {δ η : ℝ} (hη : δ < η) {J : Set ℝ} (hne : J.Nonempty)
    {c : ℝ} (h : pm_lk C δ J = some c) :
    (∀ x ∈ J, c - η < x) ∧ (∃ s ∈ J, s < c + η) := by
  obtain ⟨-, hb, hd⟩ := pm_lk_some h
  rw [abs_le] at hd
  refine ⟨fun x hx => ?_, exists_lt_of_csInf_lt hne (by linarith)⟩
  have := csInf_le hb hx
  linarith

lemma pm_uk_some_facts {C : Finset ℝ} {δ η : ℝ} (hη : δ < η) {J : Set ℝ} (hne : J.Nonempty)
    {c : ℝ} (h : pm_uk C δ J = some c) :
    (∀ x ∈ J, x < c + η) ∧ (∃ u ∈ J, c - η < u) := by
  obtain ⟨-, hb, hd⟩ := pm_uk_some h
  rw [abs_le] at hd
  refine ⟨fun x hx => ?_, exists_lt_of_lt_csSup hne (by linarith)⟩
  have := le_csSup hb hx
  linarith

lemma pm_lk_none_facts {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} (hN : EndpointsNear C δ J)
    (h : pm_lk C δ J = none) (p : ℝ) : ∃ s ∈ J, s ≤ p := by
  obtain ⟨s, hs, hlt⟩ := not_bddBelow_iff.mp (pm_lk_none hN h) p
  exact ⟨s, hs, hlt.le⟩

lemma pm_uk_none_facts {C : Finset ℝ} {δ : ℝ} {J : Set ℝ} (hN : EndpointsNear C δ J)
    (h : pm_uk C δ J = none) (p : ℝ) : ∃ u ∈ J, p ≤ u := by
  obtain ⟨u, hu, hlt⟩ := not_bddAbove_iff.mp (pm_uk_none hN h) p
  exact ⟨u, hu, hlt.le⟩

/-! ### Box conditions -/

def pm_lo (η X : ℝ) : Option ℝ → Set ℝ → Prop
  | some c, J => c + η ∈ J ∧ c - η ∉ J
  | none, J => X ∈ J

def pm_hi (η Y : ℝ) : Option ℝ → Set ℝ → Prop
  | some c, J => c - η ∈ J ∧ c + η ∉ J
  | none, J => Y ∈ J

def pm_cond (η X Y : ℝ) (κ : Option ℝ × Option ℝ) (J : Set ℝ) : Prop :=
  pm_lo η X κ.1 J ∧ pm_hi η Y κ.2 J

/-- A key is valid if its finite components lie in `C` and are ordered and separated. -/
def pm_valid (C : Finset ℝ) (γ : ℝ) (κ : Option ℝ × Option ℝ) : Prop :=
  (∀ c, κ.1 = some c → c ∈ C) ∧ (∀ c, κ.2 = some c → c ∈ C) ∧
    (∀ c c', κ.1 = some c → κ.2 = some c' → c ≠ c' → c + γ ≤ c')

def pm_diag (κ : Option ℝ × Option ℝ) : Prop := ∃ c, κ = (some c, some c)

lemma pm_key_valid {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    {J : Set ℝ} (hne : J.Nonempty) : pm_valid C γ (pm_key C δ J) :=
  ⟨fun _ h => (pm_lk_some h).1, fun _ h => (pm_uk_some h).1,
   fun _ _ hl hu hcc => pm_key_order hsep h2 hne hl hu hcc⟩

/-! ### Condition implies key -/

lemma pm_lo_imp {C : Finset ℝ} {γ δ η X : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    (hη0 : 0 ≤ η) (hηγ : η + δ < γ) (hX : ∀ c ∈ C, X + δ < c)
    {J : Set ℝ} (hJ : IsTimeInterval J) (hN : EndpointsNear C δ J)
    (lo : Option ℝ) (hlo : ∀ c, lo = some c → c ∈ C) (h : pm_lo η X lo J) :
    pm_lk C δ J = lo := by
  cases lo with
  | none =>
    simp only [pm_lo] at h
    cases hk : pm_lk C δ J with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨hc, hb, hd⟩ := pm_lk_some hk
      have := csInf_le hb h
      rw [abs_le] at hd
      linarith [hX c hc]
  | some c =>
    simp only [pm_lo] at h
    obtain ⟨h1, h0⟩ := h
    have hcC := hlo c rfl
    have hlb : ∀ x ∈ J, c - η ≤ x := by
      intro x hx
      by_contra hlt
      exact h0 (pm_mem_of hJ hx h1 (not_le.mp hlt).le (by linarith))
    have hb : BddBelow J := ⟨c - η, hlb⟩
    have hi1 : c - η ≤ sInf J := le_csInf ⟨_, h1⟩ hlb
    have hi2 : sInf J ≤ c + η := csInf_le hb h1
    obtain ⟨c'', hc'', hd''⟩ := hN.1 hb
    have heq : c = c'' := by
      refine pm_sep_eq hsep hcC hc'' ?_
      rw [abs_le] at hd''
      rw [abs_lt]
      constructor <;> linarith [hd''.1, hd''.2]
    subst heq
    exact pm_lk_eq_of hsep h2 hb hc'' hd''


lemma pm_hi_imp {C : Finset ℝ} {γ δ η Y : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    (hη0 : 0 ≤ η) (hηγ : η + δ < γ) (hY : ∀ c ∈ C, c + δ < Y)
    {J : Set ℝ} (hJ : IsTimeInterval J) (hN : EndpointsNear C δ J)
    (hi : Option ℝ) (hhi : ∀ c, hi = some c → c ∈ C) (h : pm_hi η Y hi J) :
    pm_uk C δ J = hi := by
  cases hi with
  | none =>
    simp only [pm_hi] at h
    cases hk : pm_uk C δ J with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨hc, hb, hd⟩ := pm_uk_some hk
      have := le_csSup hb h
      rw [abs_le] at hd
      linarith [hY c hc]
  | some c =>
    simp only [pm_hi] at h
    obtain ⟨h1, h0⟩ := h
    have hcC := hhi c rfl
    have hub : ∀ x ∈ J, x ≤ c + η := by
      intro x hx
      by_contra hlt
      exact h0 (pm_mem_of hJ h1 hx (by linarith) (not_le.mp hlt).le)
    have hb : BddAbove J := ⟨c + η, hub⟩
    have hi1 : sSup J ≤ c + η := csSup_le ⟨_, h1⟩ hub
    have hi2 : c - η ≤ sSup J := le_csSup hb h1
    obtain ⟨c'', hc'', hd''⟩ := hN.2 hb
    have heq : c = c'' := by
      refine pm_sep_eq hsep hcC hc'' ?_
      rw [abs_le] at hd''
      rw [abs_lt]
      constructor <;> linarith [hd''.1, hd''.2]
    subst heq
    exact pm_uk_eq_of hsep h2 hb hc'' hd''

lemma pm_key_of_cond {C : Finset ℝ} {γ δ η X Y : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    (hη0 : 0 ≤ η) (hηγ : η + δ < γ) (hX : ∀ c ∈ C, X + δ < c) (hY : ∀ c ∈ C, c + δ < Y)
    {J : Set ℝ} (hJ : IsTimeInterval J) (hN : EndpointsNear C δ J)
    (κ : Option ℝ × Option ℝ) (hv : pm_valid C γ κ) (h : pm_cond η X Y κ J) :
    pm_key C δ J = κ :=
  Prod.ext (pm_lo_imp hsep h2 hη0 hηγ hX hJ hN κ.1 hv.1 h.1)
    (pm_hi_imp hsep h2 hη0 hηγ hY hJ hN κ.2 hv.2.1 h.2)

/-! ### Key implies condition -/

lemma pm_lo_of_key {C : Finset ℝ} {δ η X : ℝ} (hη : δ < η) {J : Set ℝ} (hJ : IsTimeInterval J)
    (hne : J.Nonempty) (hN : EndpointsNear C δ J) (lo : Option ℝ) (hk : pm_lk C δ J = lo)
    (hreach : ∀ p, (∀ c, lo = some c → p ≤ c + η) → (lo = none → p ≤ X) → ∃ u ∈ J, p ≤ u) :
    pm_lo η X lo J := by
  cases lo with
  | none =>
    simp only [pm_lo]
    obtain ⟨s, hs, hsX⟩ := pm_lk_none_facts hN hk X
    obtain ⟨u, hu, hXu⟩ := hreach X (fun c h => by cases h) (fun _ => le_rfl)
    exact pm_mem_of hJ hs hu hsX hXu
  | some c =>
    simp only [pm_lo]
    obtain ⟨hlow, s, hs, hsc⟩ := pm_lk_some_facts hη hne hk
    obtain ⟨u, hu, hcu⟩ := hreach (c + η) (fun c' h => by cases h; exact le_rfl)
      (fun h => by cases h)
    exact ⟨pm_mem_of hJ hs hu hsc.le hcu, fun hm => lt_irrefl _ (hlow _ hm)⟩

lemma pm_hi_of_key {C : Finset ℝ} {δ η Y : ℝ} (hη : δ < η) {J : Set ℝ} (hJ : IsTimeInterval J)
    (hne : J.Nonempty) (hN : EndpointsNear C δ J) (hi : Option ℝ) (hk : pm_uk C δ J = hi)
    (hreach : ∀ p, (∀ c, hi = some c → c - η ≤ p) → (hi = none → Y ≤ p) → ∃ s ∈ J, s ≤ p) :
    pm_hi η Y hi J := by
  cases hi with
  | none =>
    simp only [pm_hi]
    obtain ⟨u, hu, hYu⟩ := pm_uk_none_facts hN hk Y
    obtain ⟨s, hs, hsY⟩ := hreach Y (fun c h => by cases h) (fun _ => le_rfl)
    exact pm_mem_of hJ hs hu hsY hYu
  | some c =>
    simp only [pm_hi]
    obtain ⟨hup, u, hu, hcu⟩ := pm_uk_some_facts hη hne hk
    obtain ⟨s, hs, hsc⟩ := hreach (c - η) (fun c' h => by cases h; exact le_rfl)
      (fun h => by cases h)
    exact ⟨pm_mem_of hJ hs hu hsc hcu.le, fun hm => lt_irrefl _ (hup _ hm)⟩


lemma pm_cond_of_key {C : Finset ℝ} {γ δ η X Y : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    (hη : δ < η) (h2η : 2 * η ≤ γ) (hXη : ∀ c ∈ C, X + η ≤ c) (hYη : ∀ c ∈ C, c + η ≤ Y)
    {J : Set ℝ} (hJ : IsTimeInterval J) (hne : J.Nonempty)
    (hN : EndpointsNear C δ J) (hnd : ¬ pm_diag (pm_key C δ J)) :
    pm_cond η X Y (pm_key C δ J) J := by
  refine ⟨pm_lo_of_key hη hJ hne hN _ rfl ?_, pm_hi_of_key hη hJ hne hN _ rfl ?_⟩
  · intro p hp1 hp2
    cases hu : pm_uk C δ J with
    | none => exact pm_uk_none_facts hN hu p
    | some c' =>
      obtain ⟨-, u, hu', hcu⟩ := pm_uk_some_facts hη hne hu
      refine ⟨u, hu', le_trans ?_ hcu.le⟩
      have hc'C := (pm_uk_some hu).1
      cases hl : pm_lk C δ J with
      | none => linarith [hp2 hl, hXη c' hc'C]
      | some c =>
        have hcc : c ≠ c' := by
          rintro rfl
          exact hnd ⟨c, by simp [pm_key, hl, hu]⟩
        have := pm_key_order hsep h2 hne hl hu hcc
        linarith [hp1 c hl]
  · intro p hp1 hp2
    cases hl : pm_lk C δ J with
    | none => exact pm_lk_none_facts hN hl p
    | some c =>
      obtain ⟨-, s, hs', hsc⟩ := pm_lk_some_facts hη hne hl
      refine ⟨s, hs', le_trans hsc.le ?_⟩
      have hcC := (pm_lk_some hl).1
      cases hu : pm_uk C δ J with
      | none => linarith [hp2 hu, hYη c hcC]
      | some c' =>
        have hcc : c ≠ c' := by
          rintro rfl
          exact hnd ⟨c, by simp [pm_key, hl, hu]⟩
        have := pm_key_order hsep h2 hne hl hu hcc
        linarith [hp1 c' hu]

/-- Claim 1: for a valid non-diagonal key, the box condition characterises the key. -/
lemma pm_cond_iff {C : Finset ℝ} {γ δ η X Y : ℝ} (hsep : Separated C γ) (h2 : 2 * δ < γ)
    (hδ : 0 ≤ δ) (hη : δ < η) (h2η : 2 * η ≤ γ) (hηγ : η + δ < γ)
    (hXη : ∀ c ∈ C, X + η ≤ c) (hYη : ∀ c ∈ C, c + η ≤ Y) {J : Set ℝ} (hJ : IsTimeInterval J)
    (hne : J.Nonempty) (hN : EndpointsNear C δ J) (κ : Option ℝ × Option ℝ)
    (hv : pm_valid C γ κ) (hnd : ¬ pm_diag κ) :
    pm_cond η X Y κ J ↔ pm_key C δ J = κ := by
  have hη0 : 0 ≤ η := by linarith
  constructor
  · intro h
    exact pm_key_of_cond hsep h2 hη0 hηγ (fun c hc => by linarith [hXη c hc])
      (fun c hc => by linarith [hYη c hc]) hJ hN κ hv h
  · intro h
    have hnd' : ¬ pm_diag (pm_key C δ J) := by rw [h]; exact hnd
    have := pm_cond_of_key hsep h2 hη h2η hXη hYη hJ hne hN hnd'
    rwa [h] at this


/-! ### Inclusion–exclusion identities -/

lemma pm_ie4 (a b c d : Prop) (h1 : a → c → b) (h2 : b → d → c) (h3 : a → d → b ∧ c) :
    pm_ind (b ∧ c) + pm_ind (a ∧ d) =
      pm_ind ((b ∧ ¬a) ∧ (c ∧ ¬d)) + pm_ind (a ∧ c) + pm_ind (b ∧ d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [pm_ind]

lemma pm_ie3a (a b e : Prop) (h1 : a → e → b) :
    pm_ind (b ∧ e) = pm_ind ((b ∧ ¬a) ∧ e) + pm_ind (a ∧ e) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases he : e <;> simp_all [pm_ind]

lemma pm_ie3b (e c d : Prop) (h1 : e → d → c) :
    pm_ind (e ∧ c) = pm_ind (e ∧ (c ∧ ¬d)) + pm_ind (e ∧ d) := by
  by_cases he : e <;> by_cases hc : c <;> by_cases hd : d <;> simp_all [pm_ind]

lemma pm_list4 (L : List NonemptyRealInterval) {x0 x1 y1 y2 : ℝ} (h01 : x0 ≤ x1)
    (h11 : x1 ≤ y1) (h12 : y1 ≤ y2) :
    pm_cnt (fun J => x1 ∈ J.1 ∧ y1 ∈ J.1) L + pm_cnt (fun J => x0 ∈ J.1 ∧ y2 ∈ J.1) L =
      pm_cnt (fun J => (x1 ∈ J.1 ∧ x0 ∉ J.1) ∧ (y1 ∈ J.1 ∧ y2 ∉ J.1)) L +
        pm_cnt (fun J => x0 ∈ J.1 ∧ y1 ∈ J.1) L + pm_cnt (fun J => x1 ∈ J.1 ∧ y2 ∈ J.1) L := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    simp only [pm_cnt_cons]
    have hJ := J.2.1
    have := pm_ie4 (x0 ∈ J.1) (x1 ∈ J.1) (y1 ∈ J.1) (y2 ∈ J.1)
      (fun ha hc => pm_mem_of hJ ha hc h01 h11)
      (fun hb hd => pm_mem_of hJ hb hd h11 h12)
      (fun ha hd => ⟨pm_mem_of hJ ha hd h01 (h11.trans h12),
        pm_mem_of hJ ha hd (h01.trans h11) h12⟩)
    omega

lemma pm_list3a (L : List NonemptyRealInterval) {x0 x1 Y : ℝ} (h01 : x0 ≤ x1)
    (h1Y : x1 ≤ Y) :
    pm_cnt (fun J => x1 ∈ J.1 ∧ Y ∈ J.1) L =
      pm_cnt (fun J => (x1 ∈ J.1 ∧ x0 ∉ J.1) ∧ Y ∈ J.1) L +
        pm_cnt (fun J => x0 ∈ J.1 ∧ Y ∈ J.1) L := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    simp only [pm_cnt_cons]
    have hJ := J.2.1
    have := pm_ie3a (x0 ∈ J.1) (x1 ∈ J.1) (Y ∈ J.1)
      (fun ha he => pm_mem_of hJ ha he h01 h1Y)
    omega

lemma pm_list3b (L : List NonemptyRealInterval) {X y1 y2 : ℝ} (hX1 : X ≤ y1)
    (h12 : y1 ≤ y2) :
    pm_cnt (fun J => X ∈ J.1 ∧ y1 ∈ J.1) L =
      pm_cnt (fun J => X ∈ J.1 ∧ (y1 ∈ J.1 ∧ y2 ∉ J.1)) L +
        pm_cnt (fun J => X ∈ J.1 ∧ y2 ∈ J.1) L := by
  induction L with
  | nil => rfl
  | cons J L ih =>
    simp only [pm_cnt_cons]
    have hJ := J.2.1
    have := pm_ie3b (X ∈ J.1) (y1 ∈ J.1) (y2 ∈ J.1)
      (fun he hd => pm_mem_of hJ he hd hX1 h12)
    omega

/-! ### Far points -/

lemma pm_far_near {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) {c x : ℝ} (hc : c ∈ C)
    (h1 : δ < |x - c|) (h2 : |x - c| + δ < γ) : FarFrom C δ x := by
  intro c'' hc''
  by_cases heq : c'' = c
  · subst heq; exact h1
  · have hs := hsep c hc c'' hc'' (Ne.symm heq)
    have : |c - c''| ≤ |x - c| + |x - c''| := by
      calc |c - c''| = |(x - c'') - (x - c)| := by ring_nf
        _ ≤ |x - c''| + |x - c| := abs_sub _ _
        _ = |x - c| + |x - c''| := add_comm _ _
    linarith

lemma pm_far_low {C : Finset ℝ} {δ X : ℝ} (hδ : 0 ≤ δ) (hX : ∀ c ∈ C, X + δ < c) :
    FarFrom C δ X := by
  intro c hc
  rw [abs_sub_comm, abs_of_pos (by linarith [hX c hc])]
  linarith [hX c hc]

lemma pm_far_high {C : Finset ℝ} {δ Y : ℝ} (hδ : 0 ≤ δ) (hY : ∀ c ∈ C, c + δ < Y) :
    FarFrom C δ Y := by
  intro c hc
  rw [abs_of_pos (by linarith [hY c hc])]
  linarith [hY c hc]

lemma pm_far_add {C : Finset ℝ} {γ δ η : ℝ} (hsep : Separated C γ) (hδ : 0 ≤ δ) (hη : δ < η)
    (hηγ : η + δ < γ) {c : ℝ} (hc : c ∈ C) : FarFrom C δ (c + η) := by
  have h : |c + η - c| = η := by rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  exact pm_far_near hsep hc (by rw [h]; exact hη) (by rw [h]; exact hηγ)

lemma pm_far_sub {C : Finset ℝ} {γ δ η : ℝ} (hsep : Separated C γ) (hδ : 0 ≤ δ) (hη : δ < η)
    (hηγ : η + δ < γ) {c : ℝ} (hc : c ∈ C) : FarFrom C δ (c - η) := by
  have h : |c - η - c| = η := by
    rw [show c - η - c = -η by ring, abs_neg, abs_of_pos (by linarith)]
  exact pm_far_near hsep hc (by rw [h]; exact hη) (by rw [h]; exact hηγ)


/-! ### Claim 3: equal counts of box conditions -/

lemma pm_cnt_cond_eq {C : Finset ℝ} {γ δ η X Y : ℝ} (hsep : Separated C γ) (hδ : 0 ≤ δ)
    (hη : δ < η) (hγη : 2 * η + 2 * δ = γ) (hX2 : ∀ c ∈ C, X + 2 * δ + η ≤ c)
    (hY2 : ∀ c ∈ C, c + η + 2 * δ ≤ Y) (hXY : X + 2 * δ ≤ Y) (D D' : List NonemptyRealInterval)
    (hcov' : ∀ x y : ℝ, x + 2 * δ ≤ y → FarFrom C δ x → FarFrom C δ y →
      pm_cnt (fun J => x ∈ J.1 ∧ y ∈ J.1) D' = pm_cnt (fun J => x ∈ J.1 ∧ y ∈ J.1) D)
    (κ : Option ℝ × Option ℝ) (hv : pm_valid C γ κ) (hnd : ¬ pm_diag κ) :
    pm_cnt (fun J => pm_cond η X Y κ J.1) D = pm_cnt (fun J => pm_cond η X Y κ J.1) D' := by
  have hηγ : η + δ < γ := by linarith
  have hfX : FarFrom C δ X := pm_far_low hδ (fun c hc => by linarith [hX2 c hc])
  have hfY : FarFrom C δ Y := pm_far_high hδ (fun c hc => by linarith [hY2 c hc])
  obtain ⟨lo, hi⟩ := κ
  obtain ⟨hv1, hv2, hv3⟩ := hv
  cases lo with
  | none =>
    cases hi with
    | none =>
      exact (hcov' X Y hXY hfX hfY).symm
    | some c' =>
      have hc' : c' ∈ C := hv2 c' rfl
      have e1 := pm_list3b D (X := X) (y1 := c' - η) (y2 := c' + η)
        (by linarith [hX2 c' hc']) (by linarith)
      have e2 := pm_list3b D' (X := X) (y1 := c' - η) (y2 := c' + η)
        (by linarith [hX2 c' hc']) (by linarith)
      have k1 := hcov' X (c' - η) (by linarith [hX2 c' hc']) hfX
        (pm_far_sub hsep hδ hη hηγ hc')
      have k2 := hcov' X (c' + η) (by linarith [hX2 c' hc']) hfX
        (pm_far_add hsep hδ hη hηγ hc')
      change pm_cnt (fun J => X ∈ J.1 ∧ (c' - η ∈ J.1 ∧ c' + η ∉ J.1)) D =
        pm_cnt (fun J => X ∈ J.1 ∧ (c' - η ∈ J.1 ∧ c' + η ∉ J.1)) D'
      omega
  | some c =>
    have hc : c ∈ C := hv1 c rfl
    cases hi with
    | none =>
      have e1 := pm_list3a D (x0 := c - η) (x1 := c + η) (Y := Y) (by linarith)
        (by linarith [hY2 c hc])
      have e2 := pm_list3a D' (x0 := c - η) (x1 := c + η) (Y := Y) (by linarith)
        (by linarith [hY2 c hc])
      have k1 := hcov' (c + η) Y (by linarith [hY2 c hc]) (pm_far_add hsep hδ hη hηγ hc) hfY
      have k2 := hcov' (c - η) Y (by linarith [hY2 c hc]) (pm_far_sub hsep hδ hη hηγ hc) hfY
      change pm_cnt (fun J => (c + η ∈ J.1 ∧ c - η ∉ J.1) ∧ Y ∈ J.1) D =
        pm_cnt (fun J => (c + η ∈ J.1 ∧ c - η ∉ J.1) ∧ Y ∈ J.1) D'
      omega
    | some c' =>
      have hc' : c' ∈ C := hv2 c' rfl
      have hcc : c ≠ c' := by
        rintro rfl; exact hnd ⟨c, rfl⟩
      have hord := hv3 c c' rfl rfl hcc
      have e1 := pm_list4 D (x0 := c - η) (x1 := c + η) (y1 := c' - η) (y2 := c' + η)
        (by linarith) (by linarith) (by linarith)
      have e2 := pm_list4 D' (x0 := c - η) (x1 := c + η) (y1 := c' - η) (y2 := c' + η)
        (by linarith) (by linarith) (by linarith)
      have fa := pm_far_add hsep hδ hη hηγ hc
      have fs := pm_far_sub hsep hδ hη hηγ hc
      have fa' := pm_far_add hsep hδ hη hηγ hc'
      have fs' := pm_far_sub hsep hδ hη hηγ hc'
      have k1 := hcov' (c + η) (c' - η) (by linarith) fa fs'
      have k2 := hcov' (c - η) (c' + η) (by linarith) fs fa'
      have k3 := hcov' (c - η) (c' - η) (by linarith) fs fs'
      have k4 := hcov' (c + η) (c' + η) (by linarith) fa fa'
      change pm_cnt (fun J => (c + η ∈ J.1 ∧ c - η ∉ J.1) ∧ (c' - η ∈ J.1 ∧ c' + η ∉ J.1)) D =
        pm_cnt (fun J => (c + η ∈ J.1 ∧ c - η ∉ J.1) ∧ (c' - η ∈ J.1 ∧ c' + η ∉ J.1)) D'
      omega


/-! ### Hausdorff distance and diameter -/

lemma pm_infEDist_le_of_dist {J' : Set ℝ} {x y δ : ℝ} (hy : y ∈ closure J') (h : |x - y| ≤ δ) :
    Metric.infEDist x J' ≤ ENNReal.ofReal δ := by
  rw [← Metric.infEDist_closure]
  refine le_trans (Metric.infEDist_le_edist_of_mem hy) ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal h

lemma pm_infEDist_le {J J' : Set ℝ} {δ : ℝ} (hJ' : IsTimeInterval J') (hne' : J'.Nonempty)
    (hlo : BddBelow J' → BddBelow J ∧ |sInf J - sInf J'| ≤ δ)
    (hhi : BddAbove J' → BddAbove J ∧ |sSup J - sSup J'| ≤ δ) :
    ∀ x ∈ J, Metric.infEDist x J' ≤ ENNReal.ofReal δ := by
  intro x hx
  by_cases hxJ : x ∈ J'
  · rw [Metric.infEDist_zero_of_mem hxJ]; exact zero_le
  by_cases hex : ∃ y ∈ J', y ≤ x
  · obtain ⟨y, hy, hyx⟩ := hex
    have hlt : ∀ u ∈ J', u ≤ x := by
      intro u hu
      by_contra hux
      exact hxJ (pm_mem_of hJ' hy hu hyx (not_le.mp hux).le)
    have hb' : BddAbove J' := ⟨x, hlt⟩
    obtain ⟨hb, hd⟩ := hhi hb'
    have h1 : sSup J' ≤ x := csSup_le hne' hlt
    have h2 : x ≤ sSup J := le_csSup hb hx
    refine pm_infEDist_le_of_dist (csSup_mem_closure hne' hb') ?_
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  · push Not at hex
    have hlb : ∀ u ∈ J', x ≤ u := fun u hu => (hex u hu).le
    have hb' : BddBelow J' := ⟨x, hlb⟩
    obtain ⟨hb, hd⟩ := hlo hb'
    have h1 : x ≤ sInf J' := le_csInf hne' hlb
    have h2 : sInf J ≤ x := csInf_le hb hx
    refine pm_infEDist_le_of_dist (csInf_mem_closure hne' hb') ?_
    rw [abs_le] at hd ⊢
    constructor <;> linarith

lemma pm_hausdorff_le {J J' : Set ℝ} {δ : ℝ} (hJ : IsTimeInterval J) (hne : J.Nonempty)
    (hJ' : IsTimeInterval J') (hne' : J'.Nonempty)
    (hlo : BddBelow J ↔ BddBelow J') (hlod : BddBelow J → |sInf J - sInf J'| ≤ δ)
    (hhi : BddAbove J ↔ BddAbove J') (hhid : BddAbove J → |sSup J - sSup J'| ≤ δ) :
    Metric.hausdorffEDist J J' ≤ ENNReal.ofReal δ := by
  apply Metric.hausdorffEDist_le_of_infEDist
  · exact pm_infEDist_le hJ' hne' (fun h => ⟨hlo.mpr h, hlod (hlo.mpr h)⟩)
      (fun h => ⟨hhi.mpr h, hhid (hhi.mpr h)⟩)
  · exact pm_infEDist_le hJ hne (fun h => ⟨hlo.mp h, by rw [abs_sub_comm]; exact hlod h⟩)
      (fun h => ⟨hhi.mp h, by rw [abs_sub_comm]; exact hhid h⟩)

/-- Matched pairs: same key gives Hausdorff distance at most `δ`. -/
lemma pm_hausdorff_of_key {C : Finset ℝ} {γ δ : ℝ} (hsep : Separated C γ) (hδ : 0 ≤ δ)
    (h1 : δ < γ) {J J' : Set ℝ} (hJ : IsTimeInterval J) (hne : J.Nonempty)
    (hJ' : IsTimeInterval J') (hne' : J'.Nonempty) (hD : EndpointsIn C J)
    (hD' : EndpointsNear C δ J') (hk : pm_key C δ J' = pm_key C δ J) :
    Metric.hausdorffEDist J J' ≤ ENNReal.ofReal δ := by
  have hN : EndpointsNear C δ J := pm_endpointsNear_of_in hδ hD
  have hkl : pm_lk C δ J' = pm_lk C δ J := congrArg Prod.fst hk
  have hku : pm_uk C δ J' = pm_uk C δ J := congrArg Prod.snd hk
  apply pm_hausdorff_le hJ hne hJ' hne'
  · constructor
    · intro hb
      cases h : pm_lk C δ J with
      | none => exact absurd hb (pm_lk_none hN h)
      | some c => rw [h] at hkl; exact (pm_lk_some hkl).2.1
    · intro hb
      cases h : pm_lk C δ J' with
      | none => exact absurd hb (pm_lk_none hD' h)
      | some c => rw [h] at hkl; exact (pm_lk_some hkl.symm).2.1
  · intro hb
    cases h : pm_lk C δ J with
    | none => exact absurd hb (pm_lk_none hN h)
    | some c =>
      rw [h] at hkl
      rw [pm_lk_in hsep h1 hD h, abs_sub_comm]
      exact (pm_lk_some hkl).2.2
  · constructor
    · intro hb
      cases h : pm_uk C δ J with
      | none => exact absurd hb (pm_uk_none hN h)
      | some c => rw [h] at hku; exact (pm_uk_some hku).2.1
    · intro hb
      cases h : pm_uk C δ J' with
      | none => exact absurd hb (pm_uk_none hD' h)
      | some c => rw [h] at hku; exact (pm_uk_some hku.symm).2.1
  · intro hb
    cases h : pm_uk C δ J with
    | none => exact absurd hb (pm_uk_none hN h)
    | some c =>
      rw [h] at hku
      rw [pm_uk_in hsep h1 hD h, abs_sub_comm]
      exact (pm_uk_some hku).2.2

lemma pm_ediam_diag {C : Finset ℝ} {δ : ℝ} {J : Set ℝ}
    (hk : pm_diag (pm_key C δ J)) : Metric.ediam J ≤ ENNReal.ofReal (2 * δ) := by
  obtain ⟨c, hc⟩ := hk
  have hl : pm_lk C δ J = some c := congrArg Prod.fst hc
  have hu : pm_uk C δ J = some c := congrArg Prod.snd hc
  obtain ⟨-, hb, hd⟩ := pm_lk_some hl
  obtain ⟨-, hb', hd'⟩ := pm_uk_some hu
  rw [Real.ediam_eq (BddAbove.isBounded hb' hb)]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_le] at hd hd'
  linarith


/-! ### Fibre cardinalities -/

open Classical in
lemma pm_ncard_fiber (P Q : NonemptyRealInterval → Prop) (L : List NonemptyRealInterval) :
    Nat.card {s : {a : Fin L.length // P (L.get a)} // Q (L.get s.1)} =
      pm_cnt (fun J => P J ∧ Q J) L := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => P (L.get a))
    (fun a => Q (L.get a))), Nat.card_eq_fintype_card]
  exact pm_card_eq (fun J => P J ∧ Q J) L

lemma pm_key_cnt_eq {C : Finset ℝ} {γ δ η X Y : ℝ} (hsep : Separated C γ) (hδ : 0 ≤ δ)
    (hη : δ < η) (hγη : 2 * η + 2 * δ = γ) (hX2 : ∀ c ∈ C, X + 2 * δ + η ≤ c)
    (hY2 : ∀ c ∈ C, c + η + 2 * δ ≤ Y) (hXY : X + 2 * δ ≤ Y) (D D' : List NonemptyRealInterval)
    (hD : ∀ J ∈ D, EndpointsIn C J.1) (hD' : ∀ J ∈ D', EndpointsNear C δ J.1)
    (hcov' : ∀ x y : ℝ, x + 2 * δ ≤ y → FarFrom C δ x → FarFrom C δ y →
      pm_cnt (fun J => x ∈ J.1 ∧ y ∈ J.1) D' = pm_cnt (fun J => x ∈ J.1 ∧ y ∈ J.1) D)
    (κ : Option ℝ × Option ℝ) :
    pm_cnt (fun J => ¬ pm_diag (pm_key C δ J.1) ∧ pm_key C δ J.1 = κ) D =
      pm_cnt (fun J => ¬ pm_diag (pm_key C δ J.1) ∧ pm_key C δ J.1 = κ) D' := by
  have h2 : 2 * δ < γ := by linarith
  have h2η : 2 * η ≤ γ := by linarith
  have hηγ : η + δ < γ := by linarith
  have hXη : ∀ c ∈ C, X + η ≤ c := fun c hc => by linarith [hX2 c hc]
  have hYη : ∀ c ∈ C, c + η ≤ Y := fun c hc => by linarith [hY2 c hc]
  by_cases hd : pm_diag κ
  · rw [pm_cnt_eq_zero _ D
        (fun J _ (h : ¬ pm_diag (pm_key C δ J.1) ∧ pm_key C δ J.1 = κ) => h.1 (h.2 ▸ hd)),
      pm_cnt_eq_zero _ D'
        (fun J _ (h : ¬ pm_diag (pm_key C δ J.1) ∧ pm_key C δ J.1 = κ) => h.1 (h.2 ▸ hd))]
  have e : ∀ L : List NonemptyRealInterval,
      pm_cnt (fun J => ¬ pm_diag (pm_key C δ J.1) ∧ pm_key C δ J.1 = κ) L =
        pm_cnt (fun J => pm_key C δ J.1 = κ) L :=
    fun L => pm_cnt_congr _ _ L (fun J _ => ⟨fun h => h.2, fun h => ⟨h ▸ hd, h⟩⟩)
  rw [e D, e D']
  by_cases hv : pm_valid C γ κ
  · rw [← pm_cnt_congr _ _ D (fun J hJ => pm_cond_iff hsep h2 hδ hη h2η hηγ hXη hYη J.2.1 J.2.2
        (pm_endpointsNear_of_in hδ (hD J hJ)) κ hv hd),
      ← pm_cnt_congr _ _ D' (fun J hJ => pm_cond_iff hsep h2 hδ hη h2η hηγ hXη hYη J.2.1 J.2.2
        (hD' J hJ) κ hv hd)]
    exact pm_cnt_cond_eq hsep hδ hη hγη hX2 hY2 hXY D D' hcov' κ hv hd
  · rw [pm_cnt_eq_zero _ D (fun J _ (h : pm_key C δ J.1 = κ) =>
        hv (h ▸ pm_key_valid hsep h2 J.2.2)),
      pm_cnt_eq_zero _ D' (fun J _ (h : pm_key C δ J.1 = κ) =>
        hv (h ▸ pm_key_valid hsep h2 J.2.2))]


/-! ### Separation constant -/

lemma pm_exists_pos_le (S : Finset ℝ) (hS : ∀ s ∈ S, 0 < s) : ∃ γ > 0, ∀ s ∈ S, γ ≤ s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S ha ih =>
    obtain ⟨γ, hγ, hγS⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    refine ⟨min a γ, lt_min (hS a (Finset.mem_insert_self a S)) hγ, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hγS s hs)

theorem exists_separated (C : Finset ℝ) : ∃ γ > 0, Separated C γ := by
  classical
  obtain ⟨γ, hγ, hγS⟩ := pm_exists_pos_le (C.offDiag.image (fun p => |p.1 - p.2|)) (by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.mp hp
    exact abs_pos.mpr (sub_ne_zero.mpr hne))
  refine ⟨γ, hγ, fun c hc c' hc' hne => hγS _ ?_⟩
  exact Finset.mem_image.mpr ⟨(c, c'), Finset.mem_offDiag.mpr ⟨hc, hc', hne⟩, rfl⟩

/-! ### The matching -/

theorem perturbation_matching (C : Finset ℝ) (γ δ : ℝ) (hδ : 0 ≤ δ) (hγ : 4 * δ < γ)
    (hsep : Separated C γ) (D D' : List NonemptyRealInterval)
    (hD : ∀ J ∈ D, EndpointsIn C J.1) (hD' : ∀ J ∈ D', EndpointsNear C δ J.1)
    (hcov : ∀ x y : ℝ, x + 2 * δ ≤ y → FarFrom C δ x → FarFrom C δ y →
      realIntervalCoverage x y D' = realIntervalCoverage x y D) :
    IntervalListMatching D D' δ := by
  classical
  have hη : δ < γ / 2 - δ := by linarith
  have hγη : 2 * (γ / 2 - δ) + 2 * δ = γ := by ring
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ c ∈ C, |c| ≤ M :=
    ⟨∑ c ∈ C, |c|, Finset.sum_nonneg (fun c _ => abs_nonneg c),
      fun c hc => Finset.single_le_sum (f := fun c => |c|) (fun c _ => abs_nonneg c) hc⟩
  have hX2 : ∀ c ∈ C, (-M - γ - 1) + 2 * δ + (γ / 2 - δ) ≤ c := by
    intro c hc
    have := hM c hc
    rw [abs_le] at this
    linarith
  have hY2 : ∀ c ∈ C, c + (γ / 2 - δ) + 2 * δ ≤ M + γ + 1 := by
    intro c hc
    have := hM c hc
    rw [abs_le] at this
    linarith
  have hXY : (-M - γ - 1) + 2 * δ ≤ M + γ + 1 := by linarith
  have hcov' : ∀ x y : ℝ, x + 2 * δ ≤ y → FarFrom C δ x → FarFrom C δ y →
      pm_cnt (fun J => x ∈ J.1 ∧ y ∈ J.1) D' = pm_cnt (fun J => x ∈ J.1 ∧ y ∈ J.1) D := by
    intro x y h1 h2 h3
    rw [← pm_cov_eq, ← pm_cov_eq]
    exact hcov x y h1 h2 h3
  have hcnt := pm_key_cnt_eq hsep hδ hη hγη hX2 hY2 hXY D D' hD hD' hcov'
  have hfib : ∀ κ : Option ℝ × Option ℝ,
      Nat.card {s : {a : Fin D.length // ¬ pm_diag (pm_key C δ (D.get a).1)} //
        pm_key C δ (D.get s.1).1 = κ} =
      Nat.card {s : {a : Fin D'.length // ¬ pm_diag (pm_key C δ (D'.get a).1)} //
        pm_key C δ (D'.get s.1).1 = κ} := by
    intro κ
    rw [pm_ncard_fiber (fun J => ¬ pm_diag (pm_key C δ J.1)) (fun J => pm_key C δ J.1 = κ) D,
      pm_ncard_fiber (fun J => ¬ pm_diag (pm_key C δ J.1)) (fun J => pm_key C δ J.1 = κ) D']
    exact hcnt κ
  let E : {a : Fin D.length // ¬ pm_diag (pm_key C δ (D.get a).1)} ≃
      {a : Fin D'.length // ¬ pm_diag (pm_key C δ (D'.get a).1)} :=
    Equiv.ofFiberEquiv
      (f := fun s : {a : Fin D.length // ¬ pm_diag (pm_key C δ (D.get a).1)} =>
        pm_key C δ (D.get s.1).1)
      (g := fun s : {a : Fin D'.length // ¬ pm_diag (pm_key C δ (D'.get a).1)} =>
        pm_key C δ (D'.get s.1).1) (fun κ => (Finite.card_eq.mp (hfib κ)).some)
  have hE : ∀ s, pm_key C δ (D'.get (E s).1).1 = pm_key C δ (D.get s.1).1 :=
    fun s => Equiv.ofFiberEquiv_map
      (f := fun s : {a : Fin D.length // ¬ pm_diag (pm_key C δ (D.get a).1)} =>
        pm_key C δ (D.get s.1).1)
      (g := fun s : {a : Fin D'.length // ¬ pm_diag (pm_key C δ (D'.get a).1)} =>
        pm_key C δ (D'.get s.1).1) _ s
  refine ⟨fun a => if h : pm_diag (pm_key C δ (D.get a).1) then none else some (E ⟨a, h⟩).1,
    ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb
    simp only at ha hb
    split_ifs at ha with h1
    split_ifs at hb with h2
    have := congrArg Subtype.val (E.injective (Subtype.ext ((Option.some.inj ha).trans
      (Option.some.inj hb).symm)))
    exact this
  · intro a c ha
    simp only at ha
    split_ifs at ha with h1
    have hc := Option.some.inj ha
    have hk := hE ⟨a, h1⟩
    rw [hc] at hk
    exact pm_hausdorff_of_key hsep hδ (by linarith) (D.get a).2.1 (D.get a).2.2
      (D'.get c).2.1 (D'.get c).2.2 (hD _ (List.get_mem D a)) (hD' _ (List.get_mem D' c)) hk
  · intro a ha
    simp only at ha
    split_ifs at ha with h1
    exact pm_ediam_diag h1
  · intro c hc
    by_contra hnd
    have hnd' : pm_diag (pm_key C δ (D'.get c).1) := by
      by_contra h
      have hm : ∀ s : {a : Fin D.length // ¬ pm_diag (pm_key C δ (D.get a).1)},
          (if h : pm_diag (pm_key C δ (D.get s.1).1) then none else some (E ⟨s.1, h⟩).1) =
            some (E s).1 := by
        intro s
        rw [dif_neg s.2]
      apply hc (E.symm ⟨c, h⟩).1
      refine (hm _).trans ?_
      rw [Equiv.apply_symm_apply]
    exact hnd (pm_ediam_diag hnd')

end LPCA.Stab


set_option autoImplicit false

open CategoryTheory

namespace LPCA.Stab

universe u v w

/-- Swapping the two sides of a reversed interleaving. -/
def interleavingSymm {C : Type v} [Category.{w} C] {F G : OrderDual ℝ ⥤ C} {ε : ℝ}
    (α : ReversedInterleaving F G ε) : ReversedInterleaving G F ε where
  nonneg := α.nonneg
  forward := α.backward
  backward := α.forward
  forward_naturality := α.backward_naturality
  backward_naturality := α.forward_naturality
  left_triangle := α.right_triangle
  right_triangle := α.left_triangle

variable {k : Type u} [Field k]

/-! ### Helpers for `coverage_shift_le` -/

theorem rk_rT_comp {C : Type v} [Category.{w} C] (F : OrderDual ℝ ⥤ C) {a b c : ℝ}
    (h1 : a ≤ b) (h2 : b ≤ c) :
    reversedTransition F h2 ≫ reversedTransition F h1 = reversedTransition F (h1.trans h2) := by
  unfold reversedTransition
  rw [← F.map_comp]
  rfl

theorem rk_factor {C : Type v} [Category.{w} C] {F G : OrderDual ℝ ⥤ C} {δ : ℝ}
    (α : ReversedInterleaving F G δ) (u v : ℝ) (huv : u ≤ v) (h : u ≤ v + δ + δ) :
    reversedTransition F h =
      α.forward (v + δ) ≫ (reversedTransition G (s := u + δ) (t := v + δ)
        (add_le_add huv (le_refl δ)) ≫ α.backward u) := by
  rw [α.backward_naturality u v huv, ← Category.assoc, α.left_triangle v, rk_rT_comp]

theorem rk_rank_eq (F : OrderDual ℝ ⥤ ModuleCat.{u} k) (js : List NonemptyRealInterval)
    (e : F ≅ nonemptyRealIntervalSum k js) (a b : ℝ) (h : a ≤ b) :
    Module.finrank k (LinearMap.range (reversedTransition F h).hom) =
      realIntervalCoverage a b js :=
  (natIso_map_finrank_eq e _).trans (nonemptyRealIntervalSum_map_rank js a b h)

theorem rk_finiteDimensional (F : OrderDual ℝ ⥤ ModuleCat.{u} k) (js : List NonemptyRealInterval)
    (e : F ≅ nonemptyRealIntervalSum k js) (t : OrderDual ℝ) :
    FiniteDimensional k (F.obj t) := by
  have := finiteDimensional_nonemptyRealIntervalSum (k := k) js t
  exact (e.app t).toLinearEquiv.symm.finiteDimensional

theorem rk_finrank_range_comp_le {X Y Z W : ModuleCat.{u} k} [FiniteDimensional k W]
    [FiniteDimensional k Z] (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    Module.finrank k (LinearMap.range (f ≫ g ≫ h).hom) ≤
      Module.finrank k (LinearMap.range g.hom) := by
  have h1 : LinearMap.range (f ≫ g ≫ h).hom ≤ (LinearMap.range g.hom).map h.hom := by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ← LinearMap.range_comp]
    exact LinearMap.range_comp_le_range _ _
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)

theorem coverage_shift_le {M M' : OrderDual ℝ ⥤ ModuleCat.{u} k}
    {D D' : List NonemptyRealInterval}
    (e : M ≅ nonemptyRealIntervalSum k D) (e' : M' ≅ nonemptyRealIntervalSum k D') {δ : ℝ}
    (α : ReversedInterleaving M M' δ) (u v : ℝ) (huv : u ≤ v) :
    realIntervalCoverage u (v + δ + δ) D ≤ realIntervalCoverage (u + δ) (v + δ) D' := by
  have hδ := α.nonneg
  have h : u ≤ v + δ + δ := huv.trans (twiceShift_le v δ hδ)
  have := rk_finiteDimensional M D e (OrderDual.toDual u)
  have := rk_finiteDimensional M' D' e' (OrderDual.toDual (u + δ))
  rw [← rk_rank_eq M D e u (v + δ + δ) h,
    ← rk_rank_eq M' D' e' (u + δ) (v + δ) (add_le_add huv (le_refl δ)),
    rk_factor α u v huv h]
  exact rk_finrank_range_comp_le _ _ _

/-! ### Helpers for `coverage_eq_of_sandwich` -/

theorem rk_mem_iff_of_noEndpoint {J : Set ℝ} (hJ : IsTimeInterval J) {u v : ℝ} (huv : u ≤ v)
    (hlo : BddBelow J → sInf J ∉ Set.Icc u v) (hhi : BddAbove J → sSup J ∉ Set.Icc u v) :
    u ∈ J ↔ v ∈ J := by
  constructor
  · intro hu
    by_contra hv
    have hb : ∀ w ∈ J, w ≤ v := by
      intro w hw
      by_contra hwv
      exact hv (hJ huv (le_of_lt (not_le.mp hwv)) hu hw)
    have hB : BddAbove J := ⟨v, hb⟩
    exact hhi hB ⟨le_csSup hB hu, csSup_le ⟨u, hu⟩ hb⟩
  · intro hv
    by_contra hu
    have hb : ∀ w ∈ J, u ≤ w := by
      intro w hw
      by_contra hwu
      exact hu (hJ (le_of_lt (not_le.mp hwu)) huv hw hv)
    have hB : BddBelow J := ⟨u, hb⟩
    exact hlo hB ⟨le_csInf ⟨v, hv⟩ hb, csInf_le hB hv⟩

theorem rk_not_mem_Icc_of_far {C : Finset ℝ} {δ x c : ℝ} (hx : FarFrom C δ x) (hc : c ∈ C) :
    c ∉ Set.Icc (x - δ) (x + δ) := by
  intro hI
  have h1 := hx c hc
  have h2 : |x - c| ≤ δ := abs_le.mpr ⟨by linarith [hI.2], by linarith [hI.1]⟩
  linarith

theorem rk_cov_congr {a b a' b' : ℝ} {D : List NonemptyRealInterval}
    (h : ∀ J ∈ D, (a ∈ J.1 ↔ a' ∈ J.1) ∧ (b ∈ J.1 ↔ b' ∈ J.1)) :
    realIntervalCoverage a b D = realIntervalCoverage a' b' D := by
  unfold realIntervalCoverage
  apply List.countP_congr
  intro J hJ
  simp only [decide_eq_true_eq]
  rw [(h J hJ).1, (h J hJ).2]

theorem rk_far_iff {C : Finset ℝ} {δ x : ℝ} (hx : FarFrom C δ x) (J : NonemptyRealInterval)
    (hJ : EndpointsIn C J.1) {u v : ℝ} (huv : u ≤ v) (hu : x - δ ≤ u) (hv : v ≤ x + δ) :
    u ∈ J.1 ↔ v ∈ J.1 := by
  apply rk_mem_iff_of_noEndpoint J.2.1 huv
  · intro hB hI
    exact rk_not_mem_Icc_of_far hx (hJ.1 hB) ⟨hu.trans hI.1, hI.2.trans hv⟩
  · intro hB hI
    exact rk_not_mem_Icc_of_far hx (hJ.2 hB) ⟨hu.trans hI.1, hI.2.trans hv⟩

theorem coverage_eq_of_sandwich (C : Finset ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (D D' : List NonemptyRealInterval)
    (hD : ∀ J ∈ D, EndpointsIn C J.1)
    (hlow : ∀ x y : ℝ, x ≤ y →
      realIntervalCoverage (x - δ) (y + δ) D ≤ realIntervalCoverage x y D')
    (hup : ∀ x y : ℝ, x + 2 * δ ≤ y →
      realIntervalCoverage x y D' ≤ realIntervalCoverage (x + δ) (y - δ) D) :
    ∀ x y : ℝ, x + 2 * δ ≤ y → FarFrom C δ x → FarFrom C δ y →
      realIntervalCoverage x y D' = realIntervalCoverage x y D := by
  intro x y hxy hx hy
  have hxy' : x ≤ y := by linarith
  have e1 : realIntervalCoverage (x - δ) (y + δ) D = realIntervalCoverage x y D :=
    rk_cov_congr (fun J hJ =>
      ⟨rk_far_iff hx J (hD J hJ) (u := x - δ) (v := x) (by linarith) le_rfl (by linarith),
        (rk_far_iff hy J (hD J hJ) (u := y) (v := y + δ) (by linarith) (by linarith)
          le_rfl).symm⟩)
  have e2 : realIntervalCoverage (x + δ) (y - δ) D = realIntervalCoverage x y D :=
    rk_cov_congr (fun J hJ =>
      ⟨(rk_far_iff hx J (hD J hJ) (u := x) (v := x + δ) (by linarith) (by linarith)
          le_rfl).symm,
        rk_far_iff hy J (hD J hJ) (u := y - δ) (v := y) (by linarith) le_rfl (by linarith)⟩)
  have h1 := hlow x y hxy'
  have h2 := hup x y hxy
  omega

/-! ### Helpers for `endpointsIn_of_coverage` -/

theorem rk_countP_imp {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → l.countP p = l.countP q →
      ∀ x ∈ l, q x = true → p x = true := by
  intro l
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons a l ih =>
    intro himp heq x hx hq
    have himp' : ∀ y ∈ l, p y = true → q y = true :=
      fun y hy => himp y (List.mem_cons_of_mem a hy)
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left himp'
    rw [List.countP_cons, List.countP_cons] at heq
    have hpa : p a = true → q a = true := himp a List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_contra hpx
      have hpx' : p x = false := by simpa using hpx
      have hqx : q x = true := hq
      rw [hpx', hqx] at heq
      simp at heq
      omega
    · have heq' : l.countP p = l.countP q := by
        by_cases hqa : q a = true
        · by_cases hpa' : p a = true
          · rw [hpa', hqa] at heq
            simpa using heq
          · have hpa'' : p a = false := by simpa using hpa'
            rw [hpa'', hqa] at heq
            simp at heq
            omega
        · have hqa' : q a = false := by simpa using hqa
          have hpa'' : p a = false := by
            cases h : p a
            · rfl
            · exact absurd (hpa h) hqa
          rw [hpa'', hqa'] at heq
          simpa using heq
      exact ih himp' heq' x hx' hq

theorem rk_step1 (C : Finset ℝ) (D : List NonemptyRealInterval)
    (hconst : ∀ s t : ℝ, s ≤ t → (∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) →
      realIntervalCoverage s t D = realIntervalCoverage t t D ∧
      realIntervalCoverage s t D = realIntervalCoverage s s D)
    {s t : ℝ} (hst : s ≤ t) (hC : ∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) :
    ∀ J ∈ D, (s ∈ J.1 ↔ t ∈ J.1) := by
  obtain ⟨h1, h2⟩ := hconst s t hst hC
  unfold realIntervalCoverage at h1 h2
  intro J hJ
  have k1 := rk_countP_imp _ _ D (fun J _ h => by
    simp only [decide_eq_true_eq] at h ⊢; exact ⟨h.2, h.2⟩) h1 J hJ
  have k2 := rk_countP_imp _ _ D (fun J _ h => by
    simp only [decide_eq_true_eq] at h ⊢; exact ⟨h.1, h.1⟩) h2 J hJ
  simp only [decide_eq_true_eq] at k1 k2
  exact ⟨fun hs => (k2 ⟨hs, hs⟩).2, fun ht => (k1 ⟨ht, ht⟩).1⟩

theorem rk_exists_gap (C : Finset ℝ) {b : ℝ} (hb : b ∉ C) :
    ∃ ρ > 0, ∀ c ∈ C, ρ ≤ |c - b| := by
  have hopen : IsOpen ((C : Set ℝ)ᶜ) := C.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen b (by simpa using hb)
  refine ⟨ρ, hρ, fun c hc => ?_⟩
  by_contra hlt
  have hmem : c ∈ Metric.ball b ρ := by
    rw [Metric.mem_ball, Real.dist_eq]; exact not_le.mp hlt
  exact hball hmem (by simpa using hc)

theorem rk_inf_mem (C : Finset ℝ) (D : List NonemptyRealInterval)
    (hconst : ∀ s t : ℝ, s ≤ t → (∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) →
      realIntervalCoverage s t D = realIntervalCoverage t t D ∧
      realIntervalCoverage s t D = realIntervalCoverage s s D)
    (J : NonemptyRealInterval) (hJ : J ∈ D) (hB : BddBelow J.1) : sInf J.1 ∈ C := by
  by_contra hb
  obtain ⟨ρ, hρ, hgap⟩ := rk_exists_gap C hb
  have hne : J.1.Nonempty := J.2.2
  by_cases hbJ : sInf J.1 ∈ J.1
  · have hiff := rk_step1 C D hconst (s := sInf J.1 - ρ / 2) (t := sInf J.1) (by linarith)
      (by
        rintro c hc ⟨h1, h2⟩
        have h3 := hgap c hc
        have h4 : |c - sInf J.1| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith) J hJ
    have hmem : sInf J.1 - ρ / 2 ∈ J.1 := hiff.mpr hbJ
    have := csInf_le hB hmem
    linarith
  · obtain ⟨t, htJ, htlt⟩ := exists_lt_of_csInf_lt hne (show sInf J.1 < sInf J.1 + ρ by linarith)
    have hbt : sInf J.1 ≤ t := csInf_le hB htJ
    have hiff := rk_step1 C D hconst hbt
      (by
        rintro c hc ⟨h1, h2⟩
        have h3 := hgap c hc
        have h4 : |c - sInf J.1| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith) J hJ
    exact hbJ (hiff.mpr htJ)

theorem rk_sup_mem (C : Finset ℝ) (D : List NonemptyRealInterval)
    (hconst : ∀ s t : ℝ, s ≤ t → (∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) →
      realIntervalCoverage s t D = realIntervalCoverage t t D ∧
      realIntervalCoverage s t D = realIntervalCoverage s s D)
    (J : NonemptyRealInterval) (hJ : J ∈ D) (hB : BddAbove J.1) : sSup J.1 ∈ C := by
  by_contra hb
  obtain ⟨ρ, hρ, hgap⟩ := rk_exists_gap C hb
  have hne : J.1.Nonempty := J.2.2
  by_cases hbJ : sSup J.1 ∈ J.1
  · have hiff := rk_step1 C D hconst (s := sSup J.1) (t := sSup J.1 + ρ / 2) (by linarith)
      (by
        rintro c hc ⟨h1, h2⟩
        have h3 := hgap c hc
        have h4 : |c - sSup J.1| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith) J hJ
    have hmem : sSup J.1 + ρ / 2 ∈ J.1 := hiff.mp hbJ
    have := le_csSup hB hmem
    linarith
  · obtain ⟨s, hsJ, hslt⟩ := exists_lt_of_lt_csSup hne (show sSup J.1 - ρ < sSup J.1 by linarith)
    have hsb : s ≤ sSup J.1 := le_csSup hB hsJ
    have hiff := rk_step1 C D hconst hsb
      (by
        rintro c hc ⟨h1, h2⟩
        have h3 := hgap c hc
        have h4 : |c - sSup J.1| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith) J hJ
    exact hbJ (hiff.mp hsJ)

theorem endpointsIn_of_coverage (C : Finset ℝ) (D : List NonemptyRealInterval)
    (hconst : ∀ s t : ℝ, s ≤ t → (∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) →
      realIntervalCoverage s t D = realIntervalCoverage t t D ∧
      realIntervalCoverage s t D = realIntervalCoverage s s D) :
    ∀ J ∈ D, EndpointsIn C J.1 := by
  intro J hJ
  exact ⟨rk_inf_mem C D hconst J hJ, rk_sup_mem C D hconst J hJ⟩

end LPCA.Stab


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace LPCA.Stab


universe u

section Glue

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- Face values of a filtration, together with `0`. -/
noncomputable def crit (K : Complex V) (h : Finset V → ℝ) : Finset ℝ :=
  insert 0 (K.faces.image h)

/-- The piece persistence modules of two close filtrations are interleaved. -/
noncomputable def pieceInterleaving (rank : V ↪ ℕ) (K : Complex V) (h h' : Finset V → ℝ)
    (hh : FiltrationMonotone K h) (hh' : FiltrationMonotone K h')
    (T : Finset V) (a : V → ℤ) (q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ F ∈ K.faces, |h F - h' F| ≤ δ) :
    ReversedInterleaving (supportCohomologyPiecePersistence k rank K h hh T a q)
      (supportCohomologyPiecePersistence k rank K h' hh' T a q) δ :=
  complexRestrictionInterleaving
    (fun L => ModuleCat.of k (supportCohomologyPiece k rank L T a q))
    (fun hKL => supportCohomologyPieceRestriction k rank hKL T a q)
    (fun L => supportCohomologyPieceRestriction_refl k rank L T a q)
    (fun hKL hLN => supportCohomologyPieceRestriction_comp k rank hKL hLN T a q)
    (fun t => level K h hh t) (fun t => level K h' hh' t)
    (fun hst => level_faces_mono K h hh hst) (fun hst => level_faces_mono K h' hh' hst)
    δ hδ (level_shift_subset_of_abs_le K h h' hh hh' δ hb)
    (level_shift_subset_of_abs_le K h' h hh' hh δ
      (fun F hF => by rw [abs_sub_comm]; exact hb F hF))

theorem complex_eq_of_faces_eq {L L' : Complex V} (h : L.faces = L'.faces) : L = L' := by
  cases L
  cases L'
  cases h
  rfl

theorem restriction_isIso_of_faces_eq (rank : V ↪ ℕ) {L L' : Complex V}
    (hsub : L.faces ⊆ L'.faces) (heq : L.faces = L'.faces)
    (T : Finset V) (a : V → ℤ) (q : ℕ) :
    IsIso (supportCohomologyPieceRestriction k rank hsub T a q) := by
  obtain rfl := complex_eq_of_faces_eq heq
  rw [show supportCohomologyPieceRestriction k rank hsub T a q = 𝟙 _ from
    supportCohomologyPieceRestriction_refl k rank L T a q]
  infer_instance

theorem finrank_range_of_isIso {X Y : ModuleCat.{u} k} (φ : X ⟶ Y) [IsIso φ] :
    Module.finrank k (LinearMap.range φ.hom) = Module.finrank k X ∧
      Module.finrank k (LinearMap.range φ.hom) = Module.finrank k Y := by
  let e : X ≃ₗ[k] Y := (asIso φ).toLinearEquiv
  have he : (e : X →ₗ[k] Y) = φ.hom := rfl
  have hr : LinearMap.range φ.hom = ⊤ := by
    rw [← he]
    exact LinearEquiv.range e
  rw [hr, finrank_top]
  exact ⟨e.finrank_eq.symm, rfl⟩

theorem finrank_range_map_refl {F : OrderDual ℝ ⥤ ModuleCat.{u} k} (t : ℝ) :
    Module.finrank k (LinearMap.range (F.map (homOfLE
      (show OrderDual.toDual t ≤ OrderDual.toDual t from le_rfl))).hom) =
      Module.finrank k (F.obj (OrderDual.toDual t)) := by
  rw [show (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual t from le_rfl)) =
    𝟙 (OrderDual.toDual t) from Subsingleton.elim _ _, F.map_id, ModuleCat.hom_id,
    LinearMap.range_id, finrank_top]

theorem coverage_eq_finrank {F : OrderDual ℝ ⥤ ModuleCat.{u} k} {D : List NonemptyRealInterval}
    (e : F ≅ nonemptyRealIntervalSum k D) (s t : ℝ) (hst : s ≤ t) :
    realIntervalCoverage s t D = Module.finrank k (LinearMap.range (F.map (homOfLE
      (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) := by
  rw [natIso_map_finrank_eq e, nonemptyRealIntervalSum_map_rank D s t hst]

theorem level_faces_eq_of_no_crit (K : Complex V) (h : Finset V → ℝ)
    (hh : FiltrationMonotone K h) (s t : ℝ) (hst : s ≤ t)
    (hno : ∀ c ∈ crit K h, ¬ (s < c ∧ c ≤ t)) :
    (level K h hh s).faces = (level K h hh t).faces := by
  ext F
  simp only [level, Finset.mem_filter]
  constructor
  · rintro ⟨hF, hs⟩
    exact ⟨hF, hs.trans hst⟩
  · rintro ⟨hF, ht⟩
    refine ⟨hF, ?_⟩
    by_contra hlt
    exact hno (h F) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hF))
      ⟨lt_of_not_ge hlt, ht⟩

theorem piece_coverage_const (rank : V ↪ ℕ) (K : Complex V) (h : Finset V → ℝ)
    (hh : FiltrationMonotone K h) (T : Finset V) (a : V → ℤ) (q : ℕ)
    {D : List NonemptyRealInterval}
    (e : supportCohomologyPiecePersistence k rank K h hh T a q ≅ nonemptyRealIntervalSum k D) :
    ∀ s t : ℝ, s ≤ t → (∀ c ∈ crit K h, ¬ (s < c ∧ c ≤ t)) →
      realIntervalCoverage s t D = realIntervalCoverage t t D ∧
      realIntervalCoverage s t D = realIntervalCoverage s s D := by
  intro s t hst hno
  have hfaces := level_faces_eq_of_no_crit K h hh s t hst hno
  have hiso : IsIso ((supportCohomologyPiecePersistence k rank K h hh T a q).map
      (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))) :=
    restriction_isIso_of_faces_eq k rank _ hfaces T a q
  obtain ⟨h1, h2⟩ := finrank_range_of_isIso k
    ((supportCohomologyPiecePersistence k rank K h hh T a q).map
      (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst)))
  rw [coverage_eq_finrank k e s t hst, coverage_eq_finrank k e t t le_rfl,
    coverage_eq_finrank k e s s le_rfl, finrank_range_map_refl, finrank_range_map_refl]
  exact ⟨h1, h2⟩

theorem piece_endpointsIn (rank : V ↪ ℕ) (K : Complex V) (h : Finset V → ℝ)
    (hh : FiltrationMonotone K h) (T : Finset V) (a : V → ℤ) (q : ℕ)
    {D : List NonemptyRealInterval}
    (e : supportCohomologyPiecePersistence k rank K h hh T a q ≅ nonemptyRealIntervalSum k D) :
    ∀ J ∈ D, EndpointsIn (crit K h) J.1 :=
  endpointsIn_of_coverage (crit K h) D (piece_coverage_const k rank K h hh T a q e)

omit [Fintype V] in
theorem crit_near (K : Complex V) (h h' : Finset V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ F ∈ K.faces, |h F - h' F| ≤ δ) :
    ∀ c' ∈ crit K h', ∃ c ∈ crit K h, |c' - c| ≤ δ := by
  intro c' hc'
  rcases Finset.mem_insert.mp hc' with rfl | hc'
  · exact ⟨0, Finset.mem_insert_self _ _, by simpa using hδ⟩
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hc'
    refine ⟨h F, Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hF), ?_⟩
    rw [abs_sub_comm]
    exact hb F hF

omit [Fintype V] in
theorem endpointsNear_of_close (K : Complex V) (h h' : Finset V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ F ∈ K.faces, |h F - h' F| ≤ δ) (J : Set ℝ) (hJ : EndpointsIn (crit K h') J) :
    EndpointsNear (crit K h) δ J := by
  refine ⟨fun hJb => crit_near K h h' δ hδ hb _ (hJ.1 hJb),
    fun hJb => crit_near K h h' δ hδ hb _ (hJ.2 hJb)⟩

theorem piece_barcode_exists (rank : V ↪ ℕ) (K : Complex V) (h : Finset V → ℝ)
    (hh : FiltrationMonotone K h) (T : Finset V) (a : V → ℤ) (q : ℕ) :
    ∃ D : List NonemptyRealInterval,
      Nonempty (supportCohomologyPiecePersistence k rank K h hh T a q ≅
        nonemptyRealIntervalSum k D) := by
  obtain ⟨ps, hps, ⟨e⟩⟩ := supportPiecePersistence_interval_decomposition k rank K h hh T a q
  exact ⟨criticalNonemptySupportList K h ps hps, ⟨e ≪≫ criticalNonemptySupportSumIso k K h ps hps⟩⟩

theorem piece_local_matching (rank : V ↪ ℕ) (K : Complex V) (h h' : Finset V → ℝ)
    (hh : FiltrationMonotone K h) (hh' : FiltrationMonotone K h')
    (T : Finset V) (a : V → ℤ) (q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ F ∈ K.faces, |h F - h' F| ≤ δ) (γ : ℝ) (hsep : Separated (crit K h) γ)
    (hγ : 4 * δ < γ) {D D' : List NonemptyRealInterval}
    (e : supportCohomologyPiecePersistence k rank K h hh T a q ≅ nonemptyRealIntervalSum k D)
    (e' : supportCohomologyPiecePersistence k rank K h' hh' T a q ≅
      nonemptyRealIntervalSum k D') :
    IntervalListMatching D D' δ := by
  have α := pieceInterleaving k rank K h h' hh hh' T a q δ hδ hb
  have hD := piece_endpointsIn k rank K h hh T a q e
  have hD' : ∀ J ∈ D', EndpointsNear (crit K h) δ J.1 := fun J hJ =>
    endpointsNear_of_close K h h' δ hδ hb J.1 (piece_endpointsIn k rank K h' hh' T a q e' J hJ)
  have hlow : ∀ x y : ℝ, x ≤ y →
      realIntervalCoverage (x - δ) (y + δ) D ≤ realIntervalCoverage x y D' := by
    intro x y hxy
    have H := coverage_shift_le e e' α (x - δ) (y - δ) (by linarith)
    rwa [show y - δ + δ + δ = y + δ by ring, show x - δ + δ = x by ring,
      show y - δ + δ = y by ring] at H
  have hup : ∀ x y : ℝ, x + 2 * δ ≤ y →
      realIntervalCoverage x y D' ≤ realIntervalCoverage (x + δ) (y - δ) D := by
    intro x y hxy
    have H := coverage_shift_le e' e (interleavingSymm α) x (y - 2 * δ) (by linarith)
    rwa [show y - 2 * δ + δ + δ = y by ring, show y - 2 * δ + δ = y - δ by ring] at H
  exact perturbation_matching (crit K h) γ δ hδ hγ hsep D D' hD hD'
    (coverage_eq_of_sandwich (crit K h) δ hδ D D' hD hlow hup)

/-- Clamped straight-line interpolation between two filtrations. -/
noncomputable def interp (f g : Finset V → ℝ) (t : ℝ) : Finset V → ℝ :=
  fun F => f F + max 0 (min 1 t) * (g F - f F)

omit [Fintype V] in
theorem interp_mono (K : Complex V) (f g : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (hg : FiltrationMonotone K g) (t : ℝ) : FiltrationMonotone K (interp f g t) := by
  intro s u hu hsu
  have h1 := hf hu hsu
  have h2 := hg hu hsu
  have hl0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
  have hl1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  simp only [interp]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl1),
    mul_le_mul_of_nonneg_left h2 hl0]

theorem clamp_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : max 0 (min 1 t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

omit [Fintype V] in
theorem interp_close (K : Complex V) (f g : Finset V → ℝ) {s s' : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hs' : s' ∈ Set.Icc (0:ℝ) 1) :
    ∀ F ∈ K.faces, |interp f g s F - interp f g s' F| ≤
      filtrationDiscrepancy K f g * |s' - s| := by
  intro F hF
  have hd := abs_face_difference_le_discrepancy K f g F hF
  simp only [interp, clamp_eq hs, clamp_eq hs']
  rw [show f F + s * (g F - f F) - (f F + s' * (g F - f F)) = (s' - s) * (f F - g F) by ring,
    abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem piece_congr (rank : V ↪ ℕ) (K : Complex V) (h₁ h₂ : Finset V → ℝ) (he : h₁ = h₂)
    (hh₁ : FiltrationMonotone K h₁) (hh₂ : FiltrationMonotone K h₂)
    (T : Finset V) (a : V → ℤ) (q : ℕ) :
    Nonempty (supportCohomologyPiecePersistence k rank K h₁ hh₁ T a q ≅
      supportCohomologyPiecePersistence k rank K h₂ hh₂ T a q) := by
  subst he
  exact ⟨Iso.refl _⟩

theorem stability_general (rank : V ↪ ℕ) (K : Complex V) (f g : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g)
    (T : Finset V) (a : V → ℤ) (q : ℕ) (js ks : List NonemptyRealInterval)
    (hjs : Nonempty (supportCohomologyPiecePersistence k rank K f hf T a q ≅
      nonemptyRealIntervalSum k js))
    (hks : Nonempty (supportCohomologyPiecePersistence k rank K g hg T a q ≅
      nonemptyRealIntervalSum k ks)) :
    intervalListBottleneckDistance js ks ≤ ENNReal.ofReal (filtrationDiscrepancy K f g) := by
  set ε := filtrationDiscrepancy K f g with hεdef
  have hε : 0 ≤ ε := filtrationDiscrepancy_nonneg K f g
  let B : ℝ → Set (List NonemptyRealInterval) := fun t =>
    {D | Nonempty (supportCohomologyPiecePersistence k rank K (interp f g t)
      (interp_mono K f g hf hg t) T a q ≅ nonemptyRealIntervalSum k D)}
  have hB : ∀ t ∈ Set.Icc (0:ℝ) 1, (B t).Nonempty := fun t _ =>
    piece_barcode_exists k rank K (interp f g t) (interp_mono K f g hf hg t) T a q
  have hloc : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ r > 0, ∀ s' ∈ Set.Icc (0:ℝ) 1, |s' - s| < r →
      ∀ D ∈ B s, ∀ D' ∈ B s', IntervalListMatching D D' (ε * |s' - s|) := by
    intro s hs
    obtain ⟨γ, hγ0, hsep⟩ := exists_separated (crit K (interp f g s))
    refine ⟨γ / (4 * ε + 1), by positivity, ?_⟩
    intro s' hs' hss' D hD D' hD'
    obtain ⟨e⟩ := hD
    obtain ⟨e'⟩ := hD'
    have hpos : 0 < 4 * ε + 1 := by linarith
    have hlt : |s' - s| * (4 * ε + 1) < γ := (lt_div_iff₀ hpos).mp hss'
    have habs := abs_nonneg (s' - s)
    exact piece_local_matching k rank K _ _ _ _ T a q (ε * |s' - s|) (by positivity)
      (interp_close K f g hs hs') γ hsep (by nlinarith) e e'
  have h0 : js ∈ B 0 := by
    obtain ⟨e⟩ := hjs
    obtain ⟨c⟩ := piece_congr k rank K (interp f g 0) f
      (by funext F; simp [interp]) (interp_mono K f g hf hg 0) hf T a q
    exact ⟨c ≪≫ e⟩
  have h1 : ks ∈ B 1 := by
    obtain ⟨e⟩ := hks
    obtain ⟨c⟩ := piece_congr k rank K (interp f g 1) g
      (by funext F; simp [interp]) (interp_mono K f g hf hg 1) hg T a q
    exact ⟨c ≪≫ e⟩
  exact bottleneck_le_of_matching hε (chain_matching B hB ε hε hloc js h0 ks h1)

end Glue

end LPCA.Stab

open LPCA

universe u'

variable {V : Type u'} [DecidableEq V] [Fintype V]
variable (k : Type u') [Field k]

theorem solution (rank : V ↪ ℕ)
    (K : Complex V) (f g : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g)
    (i : V) (q : ℕ) (a : V → ℤ) (js ks : List NonemptyRealInterval)
    (hjs : Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      nonemptyRealIntervalSum k js))
    (hks : Nonempty (supportCohomologyPiecePersistence k rank K g hg (vertexSupport i) a q ≅
      nonemptyRealIntervalSum k ks)) :
    intervalListBottleneckDistance js ks ≤ ENNReal.ofReal (filtrationDiscrepancy K f g) :=
  LPCA.Stab.stability_general k rank K f g hf hg (vertexSupport i) a q js ks hjs hks

