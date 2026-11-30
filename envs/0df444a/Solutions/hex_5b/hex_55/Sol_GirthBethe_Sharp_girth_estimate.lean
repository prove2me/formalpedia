-- Prove2me | solution 1 for GirthBethe.Sharp.girth_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:42:29.064258+00:00
-- url     : https://prove2.me/submissions/eacc8a8c-8cc6-4696-b210-8ca0316331e9

import Theorems.hex_d2.hex_2d.Thm_GirthBethe_Sharp_girth_flow_inequality
import Theorems.hex_17.hex_0a.Thm_GirthBethe_Sharp_edge_information_inequalities
import Theorems.hex_f8.hex_f6.Thm_GirthBethe_Sharp_j_vertex_identities
import Theorems.hex_4a.hex_a5.Thm_GirthBethe_Sharp_localFun_embedding_invariant
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset GirthBethe.Sharp

namespace GBx_INF2

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

lemma localBethe_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    localBethe q = ∑ i, (Real.negMulLog (q i) + (1 - q i) * Real.log (1 - q i)) := by
  unfold localBethe shannon compEntropy FuchsThesis.Types.entropy
  rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring

lemma sum_vertex_edge (E : Finset (L × R)) (f : Edge E → ℝ) :
    ∑ v : L ⊕ R, ∑ e : IncEdge E v, f e.1 = 2 * ∑ e : Edge E, f e := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ u : L, ∑ e : IncEdge E (Sum.inl u), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.1) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.1 = u)
      (by intro x; simp [Inc]) f).symm
  have h2 : ∑ w : R, ∑ e : IncEdge E (Sum.inr w), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.2) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.2 = u)
      (by intro x; simp [Inc]) f).symm
  rw [h1, h2]; ring

lemma betheEntropy_eq (E : Finset (L × R)) (p : Edge E → ℝ) :
    betheEntropy E p = (1 / 2) * ∑ v, localBethe (localVec p v) := by
  simp only [localBethe_eq, localVec]
  rw [sum_vertex_edge E (fun e => Real.negMulLog (p e) + (1 - p e) * Real.log (1 - p e))]
  unfold betheEntropy
  rw [← mul_assoc]; norm_num
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Real.negMulLog]

lemma phi_eq (g : ℕ) (hg : (g : ℝ) ≠ 0) (E : Finset (L × R)) (p : Edge E → ℝ) :
    phi g E p = phi0 g E p + (1 / (g : ℝ)) * ∑ v, gammaFun (localVec p v) := by
  unfold phi phi0
  rw [betheEntropy_eq]
  simp only [localBethe, gammaFun, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  field_simp
  ring


lemma law_apply {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : Ω → ℝ) (U : Ω → α) (a : α) :
    law P U a = ∑ ω, if U ω = a then P ω else 0 := by
  unfold law
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by congr 1

lemma edgeMarg_nonneg (E : Finset (L × R)) (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (e : Edge E) : 0 ≤ edgeMarg μ e := by
  unfold edgeMarg law
  exact Finset.sum_nonneg fun σ _ => hμ.1 σ

lemma edgeMarg_le_one (E : Finset (L × R)) (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (e : Edge E) : edgeMarg μ e ≤ 1 := by
  unfold edgeMarg law
  rw [← hμ.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun σ _ _ => hμ.1 σ

lemma klDiv_toReal_nonneg {α : Type*} [Fintype α] (a b : α → ℝ) : 0 ≤ (klDiv a b).toReal := by
  unfold klDiv
  rw [EReal.toReal_coe_ennreal]
  exact ENNReal.toReal_nonneg

lemma jPlus_nonneg (E : Finset (L × R)) (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (star : L) (e : Edge E) : 0 ≤ jPlus μ star e := by
  unfold jPlus
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (edgeMarg_nonneg E μ hμ e) (klDiv_toReal_nonneg _ _)

lemma jMinus_nonneg (E : Finset (L × R)) (μ : PerfMatching E → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (star : L) (e : Edge E) : 0 ≤ jMinus μ star e := by
  unfold jMinus
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by linarith [edgeMarg_le_one E μ hμ e]) (klDiv_toReal_nonneg _ _)

/-- the embedding of the edges at `u` into `R` -/
def partnerEmb (E : Finset (L × R)) (u : L) : IncEdge E (Sum.inl u) ↪ R where
  toFun e := e.1.1.2
  inj' := by
    intro a b h
    have ha : a.1.1.1 = u := a.2
    have hb : b.1.1.1 = u := b.2
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (ha.trans hb.symm) h

lemma localVec_left_eq (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (u : L) :
    localVec (edgeMarg μ) (Sum.inl u) = law μ (matchX u) ∘ partnerEmb E u := by
  funext e
  have he : e.1.1.1 = u := e.2
  simp only [localVec, Function.comp, edgeMarg]
  rw [law_apply, law_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [edgeInd, matchX, he, decide_eq_true_eq]
  exact if_congr Iff.rfl rfl rfl

lemma law_matchX_off (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (u : L) (w : R)
    (hw : w ∉ Set.range (partnerEmb E u)) : law μ (matchX u) w = 0 := by
  rw [law_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [if_neg]
  intro hσ
  simp only [matchX] at hσ
  apply hw
  refine ⟨⟨⟨(u, w), hσ ▸ σ.2 u⟩, rfl⟩, rfl⟩

lemma condMarg_left_point (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (u : L) (w : R)
    (hw : law μ (matchX u) w ≠ 0) (e : IncEdge E (Sum.inl u)) :
    localVec (condMarg μ u w) (Sum.inl u) e = 0 ∨ localVec (condMarg μ u w) (Sum.inl u) e = 1 := by
  have he : e.1.1.1 = u := e.2
  simp only [localVec, condMarg, condLaw, if_neg hw]
  rw [Finset.sum_filter]
  by_cases hew : e.1.1.2 = w
  · right
    rw [div_eq_one_iff_eq hw, law_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [edgeInd, matchX, he, hew, decide_eq_true_eq]
    exact if_congr and_self_iff rfl rfl
  · left
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    simp only [edgeInd, matchX, he, decide_eq_true_eq]
    rintro ⟨h1, h2⟩
    exact hew (h1.symm.trans h2)

lemma shannon_comp_zero_of_01 {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : ∀ i, q i = 0 ∨ q i = 1) :
    shannon q = 0 ∧ compEntropy q = 0 := by
  constructor
  · unfold shannon FuchsThesis.Types.entropy
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hq i with h | h <;> simp [h]
  · unfold compEntropy
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hq i with h | h <;> simp [h]

lemma sum_affine (P A B : R → ℝ) (a c : ℝ) :
    ∑ w, P w * (a * A w + c * (B w - A w)) =
      a * ∑ w, P w * A w + c * (∑ w, P w * B w - ∑ w, P w * A w) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end GBx_INF2

open GBx_INF2 in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R))
    (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g) (hgirth : (g : ℕ∞) ≤ (toGraph E).egirth)
    (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (u : L) :
    -(2 / (g : ℝ)) * localBethe (localVec (edgeMarg μ) (Sum.inl u)) ≤
      phi0 g E (edgeMarg μ) - ∑ w, law μ (matchX u) w * phi0 g E (condMarg μ u w) -
        shannon (law μ (matchX u)) := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  set p := edgeMarg μ with hp
  set P := law μ (matchX u) with hP
  -- flow inequality
  have hflow := girth_flow_inequality E g hg hg4 hgirth (jPlus μ u) (jMinus μ u)
    (jPlus_nonneg E μ hμ u) (jMinus_nonneg E μ hμ u)
    (fun v => (edge_information_inequalities E μ hμ u v).1)
    (fun v e he => by convert (edge_information_inequalities E μ hμ u v).2 e he) u
  change (g : ℝ) * jPlusV μ u (Sum.inl u) ≤ (∑ v, jMinusV μ u v) +
      (((g : ℝ) - 2) / 2) * (∑ v, (jPlusV μ u v - jMinusV μ u v)) +
      2 * (jPlusV μ u (Sum.inl u) - jMinusV μ u (Sum.inl u)) at hflow
  have hJ := fun v => j_vertex_identities E μ hμ u v
  -- values at the distinguished vertex
  have hpt : ∀ w, P w * shannon (localVec (condMarg μ u w) (Sum.inl u)) = 0 ∧
      P w * compEntropy (localVec (condMarg μ u w) (Sum.inl u)) = 0 := by
    intro w
    by_cases hw : P w = 0
    · simp [hw]
    · have := shannon_comp_zero_of_01 _ (condMarg_left_point E μ u w hw)
      simp [this.1, this.2]
  have hJp : jPlusV μ u (Sum.inl u) = shannon (localVec p (Sum.inl u)) := by
    rw [(hJ _).1, Finset.sum_congr rfl fun w _ => (hpt w).1, Finset.sum_const_zero, sub_zero]
  have hJm : jMinusV μ u (Sum.inl u) = compEntropy (localVec p (Sum.inl u)) := by
    rw [(hJ _).2, Finset.sum_congr rfl fun w _ => (hpt w).2, Finset.sum_const_zero, sub_zero]
  have hHu : shannon (localVec p (Sum.inl u)) = shannon P := by
    rw [hp, localVec_left_eq E μ u]
    exact (localFun_embedding_invariant (partnerEmb E u) P (law_matchX_off E μ u)).1
  -- the Φ0 identity
  have hsumP : ∑ v, jPlusV μ u v = ∑ v, shannon (localVec p v) -
      ∑ w, P w * ∑ v, shannon (localVec (condMarg μ u w) v) := by
    rw [Finset.sum_congr rfl fun v _ => (hJ v).1, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (L ⊕ R)))]
  have hsumM : ∑ v, jMinusV μ u v = ∑ v, compEntropy (localVec p v) -
      ∑ w, P w * ∑ v, compEntropy (localVec (condMarg μ u w) v) := by
    rw [Finset.sum_congr rfl fun v _ => (hJ v).2, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (L ⊕ R)))]
  have hphi0 : ∀ q : Edge E → ℝ, phi0 g E q = (1 / (g : ℝ)) * ∑ v, compEntropy (localVec q v) +
      (((g : ℝ) - 2) / (2 * (g : ℝ))) * (∑ v, shannon (localVec q v) - ∑ v, compEntropy (localVec q v)) := by
    intro q; unfold phi0 localBethe; rw [Finset.sum_sub_distrib]
  have hD : (g : ℝ) * (phi0 g E p - ∑ w, P w * phi0 g E (condMarg μ u w)) =
      (∑ v, jMinusV μ u v) + (((g : ℝ) - 2) / 2) * (∑ v, (jPlusV μ u v - jMinusV μ u v)) := by
    rw [Finset.sum_sub_distrib, hsumP, hsumM]
    simp only [hphi0]
    rw [sum_affine]
    generalize ∑ v, compEntropy (localVec p v) = a1
    generalize ∑ v, shannon (localVec p v) = b1
    generalize ∑ w, P w * ∑ v, compEntropy (localVec (condMarg μ u w) v) = a2
    generalize ∑ w, P w * ∑ v, shannon (localVec (condMarg μ u w) v) = b2
    field_simp
    ring
  rw [hJp, hJm, hHu] at hflow
  have hS : localBethe (localVec p (Sum.inl u)) = shannon P - compEntropy (localVec p (Sum.inl u)) := by
    unfold localBethe; rw [hHu]
  rw [hS]
  rw [← sub_nonneg]
  have key : phi0 g E p - ∑ w, P w * phi0 g E (condMarg μ u w) - shannon P -
      -(2 / (g : ℝ)) * (shannon P - compEntropy (localVec p (Sum.inl u))) =
      (1 / (g : ℝ)) * ((g : ℝ) * (phi0 g E p - ∑ w, P w * phi0 g E (condMarg μ u w)) +
        2 * (shannon P - compEntropy (localVec p (Sum.inl u))) - (g : ℝ) * shannon P) := by
    field_simp; ring
  rw [key]
  apply mul_nonneg (by positivity)
  rw [hD]; linarith
