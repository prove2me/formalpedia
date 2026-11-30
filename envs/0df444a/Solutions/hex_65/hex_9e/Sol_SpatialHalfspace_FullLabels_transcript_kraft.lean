-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.transcript_kraft
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:36:31.240641+00:00
-- url     : https://prove2.me/submissions/fdb9da3a-16f3-4118-95c5-125958f63f97

import Definitions.hex_7e.hex_8e.Def_SpatialHalfspace_FullLabels_Protocol

open MeasureTheory
open scoped ENNReal

namespace TKAux
open SpatialHalfspace.FullLabels

variable {p : ℕ} {U : Type} {S : Substrate p U} {Inp Out : Type} (Pr : Protocol S Inp Out)

lemma run_latch (x : U → Inp) (R : Pr.Tape) (k : ℕ) (v : Fin S.N)
    (h : (Pr.run x R k v).1 = true) : (Pr.run x R (k + 1) v).1 = true := by
  rw [Protocol.run]
  simp [h]

lemma run_mono (x : U → Inp) (R : Pr.Tape) (v : Fin S.N) {k k' : ℕ} (hk : k ≤ k')
    (h : (Pr.run x R k v).1 = true) : (Pr.run x R k' v).1 = true := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact run_latch Pr x R n v ih

lemma sym_none (x : U → Inp) (R : Pr.Tape) (w v : Fin S.N) (k : ℕ)
    (h : (Pr.run x R k w).1 = true) : Pr.sym x R w v k = none := by
  unfold Protocol.sym
  simp [h]

lemma bitsUpTo_succ (x : U → Inp) (R : Pr.Tape) (e : S.Edge) (k : ℕ) :
    Pr.bitsUpTo x R e (k + 1) = Pr.bitsUpTo x R e k ++
      [Pr.sym x R e.1.1 e.1.2 k, Pr.sym x R e.1.2 e.1.1 k].reduceOption := by
  unfold Protocol.bitsUpTo
  rw [List.range_succ, List.flatMap_append, List.reduceOption_append]
  simp

lemma exists_all_halted (x : U → Inp) (R : Pr.Tape) (h : Pr.Terminates x R) :
    ∃ K, ∀ k, K ≤ k → ∀ v, (Pr.run x R k v).1 = true := by
  choose f hf using h
  refine ⟨Finset.univ.sup f, fun k hk v => run_mono Pr x R v ?_ (hf v)⟩
  exact le_trans (Finset.le_sup (Finset.mem_univ v)) hk

lemma bits_stable (x : U → Inp) (R : Pr.Tape) (h : Pr.Terminates x R) (e : S.Edge) :
    ∃ K, ∀ k, K ≤ k → Pr.bitsUpTo x R e k = Pr.bitsUpTo x R e K := by
  obtain ⟨K, hK⟩ := exists_all_halted Pr x R h
  refine ⟨K, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [bitsUpTo_succ, ih, sym_none Pr x R _ _ n (hK n hn _), sym_none Pr x R _ _ n (hK n hn _)]
    simp

lemma transcript_eq_fin (x : U → Inp) (R : Pr.Tape) (h : Pr.Terminates x R) (e : S.Edge) :
    ∃ s, Pr.transcript x R e = Transcript.fin s := by
  classical
  have hK := bits_stable Pr x R h e
  unfold Protocol.transcript
  rw [dif_pos hK]
  exact ⟨_, rfl⟩

/-- the list underlying a transcript -/
def lst (T : Transcript) : List Bool :=
  match (T : Option (List Bool)) with
  | some s => s
  | none => []

lemma lst_fin (s : List Bool) : lst (Transcript.fin s) = s := rfl

lemma len_fin (s : List Bool) : (Transcript.fin s).len = (s.length : ℕ∞) := rfl

/-- fair coin -/
noncomputable def bern : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure bern := by
  constructor
  simp [bern, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

lemma bern_eq (c : Bool) : bern {b | b = c} = 2⁻¹ := by
  cases c <;> simp [bern]

lemma prefix_of_agree (a b : List Bool) (hab : a.length ≤ b.length)
    (h : ∀ i, i < a.length → i < b.length → a.getD i false = b.getD i false) : a <+: b := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [hab]
  · intro i h1 h2
    have := h i h1 (by omega)
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega)] at this
    simp [this]

end TKAux

open SpatialHalfspace.FullLabels TKAux in
open Classical in
theorem solution {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type}
    [MeasurableSpace Inp] (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)) (hlegal : Pr.Legal ν)
    (R : Pr.Tape) (E : Set S.Edge) :
    (∀ x, Pr.Terminates x R → ∀ e, (Pr.transcript x R e).len ≠ ⊤) ∧
    ∑' c : {τ : E → Transcript | ∀ e, ∃ x, Pr.Terminates x R ∧ τ e = Pr.transcript x R e},
        (2⁻¹ : ℝ≥0∞) ^ (∑ e, (c.1 e).len).toNat ≤ 1 := by
  refine ⟨fun x hx e => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := transcript_eq_fin Pr x R hx e
    rw [hs, len_fin]; exact ENat.natCast_ne_top _
  set C := {τ : E → Transcript | ∀ e, ∃ x, Pr.Terminates x R ∧ τ e = Pr.transcript x R e} with hC
  let μ : Measure (E × ℕ → Bool) := Measure.infinitePi (fun _ => bern)
  let Sf : (E → Transcript) → Finset (E × ℕ) := fun τ =>
    Finset.univ.biUnion (fun e => (Finset.range (lst (τ e)).length).image (fun i => (e, i)))
  let cyl : (E → Transcript) → Set (E × ℕ → Bool) := fun τ =>
    (↑(Sf τ) : Set (E × ℕ)).pi (fun q => {b | b = (lst (τ q.1)).getD q.2 false})
  have hmem : ∀ τ q, q ∈ Sf τ ↔ q.2 < (lst (τ q.1)).length := by
    intro τ q
    simp only [Sf, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨e, i, hi, rfl⟩; exact hi
    · intro h; exact ⟨q.1, q.2, h, rfl⟩
  have hcard : ∀ τ, (Sf τ).card = ∑ e, (lst (τ e)).length := by
    intro τ
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h), Finset.card_range]
    · intro e _ e' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨i, _, rfl⟩ := h1
      obtain ⟨j, _, hj⟩ := h2
      exact hne (congrArg Prod.fst hj).symm
  have hmeas_cyl : ∀ τ, MeasurableSet (cyl τ) := fun τ =>
    MeasurableSet.pi (Finset.countable_toSet _) (fun q _ => (Set.to_countable _).measurableSet)
  have hμcyl : ∀ τ, μ (cyl τ) = 2⁻¹ ^ (∑ e, (lst (τ e)).length) := by
    intro τ
    show Measure.infinitePi (fun _ => bern) ((↑(Sf τ) : Set (E × ℕ)).pi
      (fun q => {b | b = (lst (τ q.1)).getD q.2 false})) = _
    rw [Measure.infinitePi_pi _ (fun q _ => (Set.to_countable _).measurableSet)]
    simp_rw [bern_eq]
    rw [Finset.prod_const, hcard]
  have hlen : ∀ c ∈ C, (∑ e, (c e).len).toNat = ∑ e, (lst (c e)).length := by
    intro c hc
    have : ∀ e, (c e).len = ((lst (c e)).length : ℕ∞) := by
      intro e
      obtain ⟨x, hx, hxe⟩ := hc e
      obtain ⟨s, hs⟩ := transcript_eq_fin Pr x R hx e
      rw [hxe, hs]; rfl
    simp_rw [this]
    rw [← Nat.cast_sum, ENat.toNat_natCast]
  have hdisj : Pairwise (Function.onFun Disjoint fun c : C => cyl c.1) := by
    intro c c' hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    apply Subtype.ext
    funext e
    obtain ⟨x, hx, hxe⟩ := c.2 e
    obtain ⟨x', hx', hxe'⟩ := c'.2 e
    obtain ⟨a, ha⟩ := transcript_eq_fin Pr x R hx e
    obtain ⟨b, hb⟩ := transcript_eq_fin Pr x' R hx' e
    have hca : c.1 e = Transcript.fin a := hxe.trans ha
    have hcb : c'.1 e = Transcript.fin b := hxe'.trans hb
    have hag : ∀ i, i < a.length → ω (e, i) = a.getD i false := by
      intro i hi
      have := h1 (e, i) ((hmem _ _).2 (by simpa [hca, lst_fin] using hi))
      simpa [hca, lst_fin] using this
    have hbg : ∀ i, i < b.length → ω (e, i) = b.getD i false := by
      intro i hi
      have := h2 (e, i) ((hmem _ _).2 (by simpa [hcb, lst_fin] using hi))
      simpa [hcb, lst_fin] using this
    have hagree : ∀ i, i < a.length → i < b.length → a.getD i false = b.getD i false :=
      fun i hi hi' => (hag i hi).symm.trans (hbg i hi')
    rcases le_total a.length b.length with hle | hle
    · have := hlegal.prefixFree R e x x' a b hx hx' ha hb (prefix_of_agree a b hle hagree)
      rw [hca, hcb, this]
    · have := hlegal.prefixFree R e x' x b a hx' hx hb ha
        (prefix_of_agree b a hle (fun i h1 h2 => (hagree i h2 h1).symm))
      rw [hca, hcb, this]
  calc ∑' c : C, (2⁻¹ : ℝ≥0∞) ^ (∑ e, (c.1 e).len).toNat = ∑' c : C, μ (cyl c.1) := by
        refine tsum_congr fun c => ?_
        rw [hμcyl, hlen c.1 c.2]
    _ ≤ μ (⋃ c : C, cyl c.1) :=
        tsum_meas_le_meas_iUnion_of_disjoint μ (fun c => hmeas_cyl c.1) hdisj
    _ ≤ 1 := prob_le_one
