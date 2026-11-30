-- Prove2me | solution 1 for SecondBestMatch.theorem_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:16.870048+00:00
-- url     : https://prove2.me/submissions/1b9f1a8e-c6ad-4915-9d00-1ca69bb03e2a

import Mathlib
import Definitions.hex_64.hex_1e.Def_SecondBestMatch_LibFB
import Definitions.hex_e0.hex_75.Def_SecondBestMatch_IsCardTieOrder
import Definitions.hex_7c.hex_ed.Def_SecondBestMatch_secondBest
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Theorems.hex_92.hex_06.Thm_SecondBestMatch_lemma_4_8
import Theorems.hex_0c.hex_d8.Thm_SecondBestMatch_lemma_4_9
import Theorems.hex_b3.hex_89.Thm_SecondBestMatch_lemma_3_2
import Theorems.hex_c7.hex_43.Thm_SecondBestMatch_lemma_2_3
import Theorems.hex_cf.hex_a9.Thm_SecondBestMatch_sb_wellposed
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable

open Set

namespace SecondBestMatch.T410Aux

theorem sep2 (C : Set (ℝ × ℝ)) (hC : Convex ℝ C) (T : ℝ)
    (hpos : ∃ p ∈ C, 0 < p.2)
    (hα : ∀ α : ℝ, 0 ≤ α → ∃ p ∈ C, T < p.1 + α * p.2) :
    ∃ p ∈ C, T < p.1 ∧ 0 < p.2 := by
  by_contra hcon
  push Not at hcon
  have hdisj : Disjoint (Ioi T ×ˢ Ioi (0:ℝ)) C := by
    rw [Set.disjoint_left]
    rintro p ⟨h1, h2⟩ hp
    exact absurd (hcon p hp h1) (not_le.2 h2)
  have hopen : IsOpen (Ioi T ×ˢ Ioi (0:ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hconv : Convex ℝ (Ioi T ×ˢ Ioi (0:ℝ)) := (convex_Ioi T).prod (convex_Ioi 0)
  obtain ⟨f, u, hs, ht⟩ := geometric_hahn_banach_open hconv hopen hC hdisj
  set a1 := f (1, 0)
  set a2 := f (0, 1)
  have hf : ∀ p : ℝ × ℝ, f p = a1 * p.1 + a2 * p.2 := by
    intro p
    have : p = p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    simp [a1, a2, smul_eq_mul]; ring
  have hQ : ∀ x y : ℝ, T < x → 0 < y → a1 * x + a2 * y < u := by
    intro x y hx hy
    have := hs (x, y) ⟨hx, hy⟩
    rwa [hf] at this
  have ha2 : a2 ≤ 0 := by
    by_contra h
    push Not at h
    have := hQ (T + 1) ((|u| + |a1 * (T + 1)| + 1) / a2) (by linarith) (by positivity)
    rw [mul_div_cancel₀ _ h.ne'] at this
    have h1 := le_abs_self u
    have h2 := neg_abs_le (a1 * (T + 1))
    linarith
  have ha1 : a1 ≤ 0 := by
    by_contra h
    push Not at h
    have := hQ (T + 1 + (|u| + |a2| + |a1 * (T + 1)| + 1) / a1) 1
      (by have : 0 < (|u| + |a2| + |a1 * (T + 1)| + 1) / a1 := by positivity
          linarith) one_pos
    rw [mul_add, mul_div_cancel₀ _ h.ne'] at this
    have h1 := le_abs_self u
    have h2 := neg_abs_le (a1 * (T + 1))
    have h3 := neg_abs_le a2
    linarith
  have haT : a1 * T ≤ u := by
    by_contra h
    push Not at h
    set δ := (a1 * T - u) / (2 * (1 + |a1| + |a2|)) with hδ
    have hden : 0 < 2 * (1 + |a1| + |a2|) := by positivity
    have hδpos : 0 < δ := div_pos (by linarith) hden
    have key := hQ (T + δ) δ (by linarith) hδpos
    have hδ2 : δ * (2 * (1 + |a1| + |a2|)) = a1 * T - u := div_mul_cancel₀ _ hden.ne'
    have e1 : a1 * δ ≥ -(|a1| * δ) := by
      have := neg_abs_le a1; nlinarith
    have e2 : a2 * δ ≥ -(|a2| * δ) := by
      have := neg_abs_le a2; nlinarith
    nlinarith [abs_nonneg a1, abs_nonneg a2]
  have hCb : ∀ p ∈ C, (-a1) * p.1 + (-a2) * p.2 ≤ (-a1) * T := by
    intro p hp
    have := ht p hp
    rw [hf] at this
    linarith
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · -- a1 = 0
    rcases eq_or_lt_of_le ha2 with h2 | h2
    · obtain ⟨p, hp, -⟩ := hpos
      have hu1 := ht p hp
      rw [hf, h1, h2] at hu1
      have hu2 := hQ (T + 1) 1 (by linarith) one_pos
      rw [h1, h2] at hu2
      linarith
    · obtain ⟨p, hp, hp2⟩ := hpos
      have := hCb p hp
      rw [h1] at this
      nlinarith
  · obtain ⟨p, hp, hpT⟩ := hα (a2 / a1) (div_nonneg_of_nonpos ha2 h1.le)
    have := hCb p hp
    have e : a1 * (p.1 + a2 / a1 * p.2) = a1 * p.1 + a2 * p.2 := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1.ne]
    nlinarith

end SecondBestMatch.T410Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.T410Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

/-! ### Convex combinations -/

def comb (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ) :
    Profile B S → Finset (B × S) → ℝ :=
  fun t M => a * q1 t M + b * q2 t M

theorem edgeProb_comb (m : Market B S) (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ)
    (t : Profile B S) (e : B × S) :
    edgeProb m (comb a b q1 q2) t e = a * edgeProb m q1 t e + b * edgeProb m q2 t e := by
  unfold edgeProb comb
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem buyerService_comb (m : Market B S) (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ)
    (t : Profile B S) (i : B) :
    buyerService m (comb a b q1 q2) t i = a * buyerService m q1 t i + b * buyerService m q2 t i := by
  unfold buyerService
  simp_rw [edgeProb_comb]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem sellerService_comb (m : Market B S) (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ)
    (t : Profile B S) (j : S) :
    sellerService m (comb a b q1 q2) t j = a * sellerService m q1 t j + b * sellerService m q2 t j := by
  unfold sellerService
  simp_rw [edgeProb_comb]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

section
variable (m : Market B S) (hI : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
include hI

theorem ordGFT_comb (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ) :
    ordGFT m (comb a b q1 q2) = a * ordGFT m q1 + b * ordGFT m q2 := by
  unfold ordGFT
  have : (fun t : Profile B S => ∑ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m (comb a b q1 q2) t e)
      = fun t => a * (∑ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m q1 t e) +
          b * (∑ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m q2 t e) := by
    funext t
    simp_rw [edgeProb_comb]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [this, integral_add (hI _) (hI _), integral_const_mul, integral_const_mul]

theorem virtGFT_comb (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ) :
    virtGFT m (comb a b q1 q2) = a * virtGFT m q1 + b * virtGFT m q2 := by
  unfold virtGFT
  have : (fun t : Profile B S => ∑ e ∈ m.edges, (discVirtualValue (m.buyerLaw e.1) (t.1 e.1) -
      discVirtualCost (m.sellerLaw e.2) (t.2 e.2)) * edgeProb m (comb a b q1 q2) t e)
      = fun t => a * (∑ e ∈ m.edges, (discVirtualValue (m.buyerLaw e.1) (t.1 e.1) -
      discVirtualCost (m.sellerLaw e.2) (t.2 e.2)) * edgeProb m q1 t e) +
          b * (∑ e ∈ m.edges, (discVirtualValue (m.buyerLaw e.1) (t.1 e.1) -
      discVirtualCost (m.sellerLaw e.2) (t.2 e.2)) * edgeProb m q2 t e) := by
    funext t
    simp_rw [edgeProb_comb]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [this, integral_add (hI _) (hI _), integral_const_mul, integral_const_mul]

theorem interimBuyer_comb (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ) (i : B) (z : ℝ) :
    interimBuyerService m (comb a b q1 q2) i z =
      a * interimBuyerService m q1 i z + b * interimBuyerService m q2 i z := by
  unfold interimBuyerService
  simp_rw [buyerService_comb]
  rw [integral_add (hI _) (hI _), integral_const_mul, integral_const_mul]

theorem interimSeller_comb (a b : ℝ) (q1 q2 : Profile B S → Finset (B × S) → ℝ) (j : S) (z : ℝ) :
    interimSellerService m (comb a b q1 q2) j z =
      a * interimSellerService m q1 j z + b * interimSellerService m q2 j z := by
  unfold interimSellerService
  simp_rw [sellerService_comb]
  rw [integral_add (hI _) (hI _), integral_const_mul, integral_const_mul]

theorem inPolytope_comb (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (q1 q2 : Profile B S → Finset (B × S) → ℝ) (h1 : InPolytope m q1) (h2 : InPolytope m q2) :
    InPolytope m (comb a b q1 q2) where
  nonneg t ht M := by
    unfold comb
    have := h1.nonneg t ht M; have := h2.nonneg t ht M; positivity
  feasible t ht M hM := by
    unfold comb; rw [h1.feasible t ht M hM, h2.feasible t ht M hM]; ring
  sum_one t ht := by
    unfold comb
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.sum_one t ht, h2.sum_one t ht]
    linarith
  buyer_mono i v hv v' hv' hvv := by
    rw [interimBuyer_comb m hI, interimBuyer_comb m hI]
    have := h1.buyer_mono i v hv v' hv' hvv
    have := h2.buyer_mono i v hv v' hv' hvv
    nlinarith
  seller_anti j c hc c' hc' hcc := by
    rw [interimSeller_comb m hI, interimSeller_comb m hI]
    have := h1.seller_anti j c hc c' hc' hcc
    have := h2.seller_anti j c hc c' hc' hcc
    nlinarith

theorem convex_image :
    Convex ℝ ((fun q => (ordGFT m q, virtGFT m q)) '' {q | InPolytope m q}) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨q1, hq1, rfl⟩ := hx
  obtain ⟨q2, hq2, rfl⟩ := hy
  refine ⟨comb a b q1 q2, inPolytope_comb m hI a b ha hb hab q1 q2 hq1 hq2, ?_⟩
  simp only [ordGFT_comb m hI, virtGFT_comb m hI, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

end


/-! ### The first-best allocation -/

noncomputable def fbAlloc (m : Market B S) (rank : Finset (B × S) → ℕ) :
    Profile B S → Finset (B × S) → ℝ :=
  fun t M => if M = firstBest m rank t then 1 else 0

theorem fb_mem (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) : firstBest m rank t ∈ m.family :=
  (Comb.tbm_spec m rank hm hrank _).1

theorem edgeProb_fb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (e : B × S) :
    edgeProb m (fbAlloc m rank) t e = if e ∈ firstBest m rank t then 1 else 0 := by
  unfold edgeProb fbAlloc
  rw [Finset.sum_ite_eq']
  have hmem := fb_mem m hm rank hrank t
  by_cases he : e ∈ firstBest m rank t <;> simp [Finset.mem_filter, hmem, he]

theorem gft_fb_eq_iSup (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) :
    gft (firstBest m rank t) t = ⨆ M : m.family, gft (M : Finset (B × S)) t := by
  have hmem := fb_mem m hm rank hrank t
  have : Nonempty m.family := ⟨⟨_, hmem⟩⟩
  refine le_antisymm ?_ ?_
  · exact le_ciSup (f := fun M : m.family => gft (M : Finset (B × S)) t)
      (Set.finite_range _).bddAbove ⟨_, hmem⟩
  · exact ciSup_le fun M => Comb.gft_le_firstBest m rank hm hrank t M.2

theorem iSup_nonneg (m : Market B S) (hm : m.IsValid) (t : Profile B S) :
    0 ≤ ⨆ M : m.family, gft (M : Finset (B × S)) t := by
  have h0 := Comb.AuxC.empty_mem m hm
  have := le_ciSup (f := fun M : m.family => gft (M : Finset (B × S)) t)
      (Set.finite_range _).bddAbove ⟨∅, h0⟩
  simpa [gft] using this

theorem firstBestGFT_nonneg (m : Market B S) (hm : m.IsValid) : 0 ≤ firstBestGFT m :=
  integral_nonneg fun t => iSup_nonneg m hm t

theorem ordGFT_fb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) : ordGFT m (fbAlloc m rank) = firstBestGFT m := by
  unfold ordGFT firstBestGFT
  congr 1
  funext t
  rw [← gft_fb_eq_iSup m hm rank hrank t]
  simp_rw [edgeProb_fb m hm rank hrank, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Comb.family_subset_edges m hm (fb_mem m hm rank hrank t))]
  rfl

theorem fb_buyer_mono (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (i : B) (v v' : ℝ) (h : v ≤ v') :
    buyerService m (fbAlloc m rank) (updateBuyer t i v) i ≤
      buyerService m (fbAlloc m rank) (updateBuyer t i v') i := by
  by_cases hmat : buyerMatched (firstBest m rank (updateBuyer t i v)) i
  · have := Comb.firstBest_buyer_mono m rank hm hrank (updateBuyer t i v) i v' hmat
      (by simp [updateBuyer]; exact h)
    rw [Meas.AuxM.updateBuyer_idem] at this
    unfold buyerService
    simp_rw [edgeProb_fb m hm rank hrank, this]
    exact le_rfl
  · have h0 : buyerService m (fbAlloc m rank) (updateBuyer t i v) i = 0 := by
      unfold buyerService
      apply Finset.sum_eq_zero
      intro e he
      rw [edgeProb_fb m hm rank hrank, if_neg]
      intro hin
      exact hmat ⟨e, hin, (Finset.mem_filter.1 he).2⟩
    rw [h0]
    unfold buyerService
    apply Finset.sum_nonneg
    intro e _
    rw [edgeProb_fb m hm rank hrank]
    split_ifs <;> norm_num

theorem fb_seller_anti (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (j : S) (c c' : ℝ) (h : c ≤ c') :
    sellerService m (fbAlloc m rank) (updateSeller t j c') j ≤
      sellerService m (fbAlloc m rank) (updateSeller t j c) j := by
  by_cases hmat : sellerMatched (firstBest m rank (updateSeller t j c')) j
  · have := Comb.firstBest_seller_mono m rank hm hrank (updateSeller t j c') j c hmat
      (by simp [updateSeller]; exact h)
    rw [Meas.AuxM.updateSeller_idem] at this
    unfold sellerService
    simp_rw [edgeProb_fb m hm rank hrank, this]
    exact le_rfl
  · have h0 : sellerService m (fbAlloc m rank) (updateSeller t j c') j = 0 := by
      unfold sellerService
      apply Finset.sum_eq_zero
      intro e he
      rw [edgeProb_fb m hm rank hrank, if_neg]
      intro hin
      exact hmat ⟨e, hin, (Finset.mem_filter.1 he).2⟩
    rw [h0]
    unfold sellerService
    apply Finset.sum_nonneg
    intro e _
    rw [edgeProb_fb m hm rank hrank]
    split_ifs <;> norm_num

theorem fb_inPolytope (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (hI : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) :
    InPolytope m (fbAlloc m rank) where
  nonneg t _ M := by unfold fbAlloc; split_ifs <;> norm_num
  feasible t _ M hM := by
    unfold fbAlloc; rw [if_neg]; rintro rfl; exact hM (fb_mem m hm rank hrank t)
  sum_one t _ := by
    unfold fbAlloc; rw [Finset.sum_ite_eq']; simp [fb_mem m hm rank hrank t]
  buyer_mono i v _ v' _ hvv := integral_mono (hI _) (hI _) fun t => fb_buyer_mono m hm rank hrank t i v v' hvv
  seller_anti j c _ c' _ hcc := integral_mono (hI _) (hI _) fun t => fb_seller_anti m hm rank hrank t j c c' hcc

/-! ### A cardinality-first tie order -/

noncomputable def cardRank : Finset (B × S) → ℕ := fun M =>
  M.card * Fintype.card (Finset (B × S)) + (Fintype.equivFin (Finset (B × S)) M : ℕ)

theorem cardRank_spec (m : Market B S) : IsCardTieOrder m cardRank := by
  have hlt : ∀ X : Finset (B × S), (Fintype.equivFin (Finset (B × S)) X : ℕ) <
      Fintype.card (Finset (B × S)) := fun X => (Fintype.equivFin _ X).isLt
  constructor
  · intro M _ M' _ h
    have e1 := congrArg (· % Fintype.card (Finset (B × S))) h
    simp only [cardRank] at e1
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt _), Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt _)] at e1
    exact (Fintype.equivFin _).injective (Fin.ext e1)
  · intro M _ M' _ hc
    unfold cardRank
    have h1 := hlt M
    have h2 : (M.card + 1) * Fintype.card (Finset (B × S)) ≤ M'.card * Fintype.card (Finset (B × S)) :=
      Nat.mul_le_mul_right _ hc
    nlinarith


/-! ### Atoms of a finite-support law -/

theorem null_of_no_atoms (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) (U : Set ℝ)
    (hU : ∀ x ∈ U, x ∉ atoms μ) : μ U = 0 := by
  obtain ⟨s, hs⟩ := hfs
  have hsub : U ⊆ (↑s : Set ℝ)ᶜ ∪ ⋃ x ∈ (↑s : Set ℝ), ({x} ∩ U) := by
    intro x hx
    by_cases h : x ∈ (s : Set ℝ)
    · right; exact mem_biUnion h ⟨rfl, hx⟩
    · left; exact h
  refine measure_mono_null hsub (measure_union_null hs ?_)
  refine (measure_biUnion_null_iff s.countable_toSet).2 fun x _ => ?_
  by_cases hxU : x ∈ U
  · have := hU x hxU
    simp only [atoms, mem_setOf_eq, not_lt, nonpos_iff_eq_zero] at this
    exact measure_mono_null inter_subset_left this
  · rw [show ({x} ∩ U : Set ℝ) = ∅ by
      ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hxU]
    simp

theorem atoms_finite (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) : (atoms μ).Finite := by
  obtain ⟨s, hs⟩ := hfs
  refine s.finite_toSet.subset fun x hx => ?_
  by_contra h
  have h0 : μ {x} = 0 := measure_mono_null (by simpa using h) hs
  simp only [atoms, mem_setOf_eq] at hx
  rw [h0] at hx
  exact lt_irrefl _ hx

theorem exists_top (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) (x : ℝ) (hx : x ∈ atoms μ) :
    ∃ v ∈ atoms μ, x ≤ v ∧ ∀ y ∈ atoms μ, y ≤ v := by
  have hf := atoms_finite μ hfs
  exact ⟨hf.toFinset.max' ⟨x, hf.mem_toFinset.2 hx⟩, hf.mem_toFinset.1 (Finset.max'_mem _ _),
    Finset.le_max' _ _ (hf.mem_toFinset.2 hx), fun y hy => Finset.le_max' _ _ (hf.mem_toFinset.2 hy)⟩

theorem exists_bot (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) (x : ℝ) (hx : x ∈ atoms μ) :
    ∃ v ∈ atoms μ, v ≤ x ∧ ∀ y ∈ atoms μ, v ≤ y := by
  have hf := atoms_finite μ hfs
  exact ⟨hf.toFinset.min' ⟨x, hf.mem_toFinset.2 hx⟩, hf.mem_toFinset.1 (Finset.min'_mem _ _),
    Finset.min'_le _ _ (hf.mem_toFinset.2 hx), fun y hy => Finset.min'_le _ _ (hf.mem_toFinset.2 hy)⟩

theorem dvv_top (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) (v : ℝ) (h : ∀ y ∈ atoms μ, y ≤ v) :
    discVirtualValue μ v = v := by
  have : μ (Ioi v) = 0 := null_of_no_atoms μ hfs _ fun y hy hya => not_le.2 hy (h y hya)
  unfold discVirtualValue
  simp [Measure.real, this]

theorem dvc_bot (μ : Measure ℝ) (hfs : IsFiniteSupportLaw μ) (c : ℝ) (h : ∀ y ∈ atoms μ, c ≤ y) :
    discVirtualCost μ c = c := by
  have : μ (Iio c) = 0 := null_of_no_atoms μ hfs _ fun y hy hya => not_le.2 hy (h y hya)
  unfold discVirtualCost
  simp [Measure.real, this]

/-! ### A posted-price rule at the extreme atoms -/

open Classical in
noncomputable def ppAlloc (e : B × S) (vt cb : ℝ) : Profile B S → Finset (B × S) → ℝ :=
  fun t M => if t.1 e.1 = vt ∧ t.2 e.2 = cb then (if M = {e} then 1 else 0)
    else (if M = ∅ then 1 else 0)

section pp
variable (m : Market B S) (hm : m.IsValid) (e : B × S) (he : {e} ∈ m.family) (vt cb : ℝ)
include hm he

theorem edgeProb_pp_pos (t : Profile B S) (hc : t.1 e.1 = vt ∧ t.2 e.2 = cb) (e' : B × S) :
    edgeProb m (ppAlloc e vt cb) t e' = if e' = e then 1 else 0 := by
  unfold edgeProb ppAlloc
  simp only [hc.1, hc.2, and_self, if_true]
  rw [Finset.sum_ite_eq']
  by_cases h : e' = e
  · subst h; simp [Finset.mem_filter, he]
  · simp [Finset.mem_filter, he, h]

theorem edgeProb_pp_neg (t : Profile B S) (hc : ¬ (t.1 e.1 = vt ∧ t.2 e.2 = cb)) (e' : B × S) :
    edgeProb m (ppAlloc e vt cb) t e' = 0 := by
  unfold edgeProb ppAlloc
  rw [Finset.sum_congr rfl fun M _ => if_neg hc, Finset.sum_ite_eq']
  simp [Finset.mem_filter]

theorem pp_bs (t : Profile B S) (k : B) :
    ((t.1 e.1 = vt ∧ t.2 e.2 = cb) ∧ e.1 = k → buyerService m (ppAlloc e vt cb) t k = 1) ∧
    (¬ ((t.1 e.1 = vt ∧ t.2 e.2 = cb) ∧ e.1 = k) → buyerService m (ppAlloc e vt cb) t k = 0) := by
  have heE : e ∈ m.edges := Comb.family_subset_edges m hm he (Finset.mem_singleton_self e)
  constructor
  · rintro ⟨hc, hk⟩
    unfold buyerService
    simp_rw [edgeProb_pp_pos m hm e he vt cb t hc]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_filter, heE, hk]
  · intro h
    unfold buyerService
    by_cases hc : t.1 e.1 = vt ∧ t.2 e.2 = cb
    · simp_rw [edgeProb_pp_pos m hm e he vt cb t hc]
      rw [Finset.sum_ite_eq']
      have hk : ¬ e.1 = k := fun hk => h ⟨hc, hk⟩
      simp [Finset.mem_filter, hk]
    · simp_rw [edgeProb_pp_neg m hm e he vt cb t hc]
      simp

theorem pp_ss (t : Profile B S) (k : S) :
    ((t.1 e.1 = vt ∧ t.2 e.2 = cb) ∧ e.2 = k → sellerService m (ppAlloc e vt cb) t k = 1) ∧
    (¬ ((t.1 e.1 = vt ∧ t.2 e.2 = cb) ∧ e.2 = k) → sellerService m (ppAlloc e vt cb) t k = 0) := by
  have heE : e ∈ m.edges := Comb.family_subset_edges m hm he (Finset.mem_singleton_self e)
  constructor
  · rintro ⟨hc, hk⟩
    unfold sellerService
    simp_rw [edgeProb_pp_pos m hm e he vt cb t hc]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_filter, heE, hk]
  · intro h
    unfold sellerService
    by_cases hc : t.1 e.1 = vt ∧ t.2 e.2 = cb
    · simp_rw [edgeProb_pp_pos m hm e he vt cb t hc]
      rw [Finset.sum_ite_eq']
      have hk : ¬ e.2 = k := fun hk => h ⟨hc, hk⟩
      simp [Finset.mem_filter, hk]
    · simp_rw [edgeProb_pp_neg m hm e he vt cb t hc]
      simp

theorem pp_bs_nonneg (t : Profile B S) (k : B) : 0 ≤ buyerService m (ppAlloc e vt cb) t k := by
  by_cases h : (t.1 e.1 = vt ∧ t.2 e.2 = cb) ∧ e.1 = k
  · rw [(pp_bs m hm e he vt cb t k).1 h]; norm_num
  · rw [(pp_bs m hm e he vt cb t k).2 h]

theorem pp_ss_nonneg (t : Profile B S) (k : S) : 0 ≤ sellerService m (ppAlloc e vt cb) t k := by
  by_cases h : (t.1 e.1 = vt ∧ t.2 e.2 = cb) ∧ e.2 = k
  · rw [(pp_ss m hm e he vt cb t k).1 h]; norm_num
  · rw [(pp_ss m hm e he vt cb t k).2 h]

theorem pp_inPolytope (hI : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
    (hvt : ∀ y ∈ atoms (m.buyerLaw e.1), y ≤ vt) (hcb : ∀ y ∈ atoms (m.sellerLaw e.2), cb ≤ y) :
    InPolytope m (ppAlloc e vt cb) where
  nonneg t _ M := by unfold ppAlloc; split_ifs <;> norm_num
  feasible t _ M hM := by
    unfold ppAlloc
    split_ifs with h1 h2 h3
    · subst h2; exact absurd he hM
    · rfl
    · subst h3; exact absurd (Comb.AuxC.empty_mem m hm) hM
    · rfl
  sum_one t _ := by
    unfold ppAlloc
    split_ifs
    · rw [Finset.sum_ite_eq']; simp [he]
    · rw [Finset.sum_ite_eq']; simp [Comb.AuxC.empty_mem m hm]
  buyer_mono k v _ v' hv' hvv := by
    refine integral_mono (hI _) (hI _) fun t => ?_
    by_cases h : ((updateBuyer t k v).1 e.1 = vt ∧ (updateBuyer t k v).2 e.2 = cb) ∧ e.1 = k
    · have h' : ((updateBuyer t k v').1 e.1 = vt ∧ (updateBuyer t k v').2 e.2 = cb) ∧ e.1 = k := by
        obtain ⟨⟨h1, h2⟩, hk⟩ := h
        subst hk
        simp only [updateBuyer, Function.update_self] at h1 h2 ⊢
        exact ⟨⟨le_antisymm (hvt v' hv') (h1 ▸ hvv), h2⟩, trivial⟩
      rw [(pp_bs m hm e he vt cb _ k).1 h, (pp_bs m hm e he vt cb _ k).1 h']
    · rw [(pp_bs m hm e he vt cb _ k).2 h]
      exact pp_bs_nonneg m hm e he vt cb _ k
  seller_anti k c hc c' hc' hcc := by
    refine integral_mono (hI _) (hI _) fun t => ?_
    by_cases h : ((updateSeller t k c').1 e.1 = vt ∧ (updateSeller t k c').2 e.2 = cb) ∧ e.2 = k
    · have h' : ((updateSeller t k c).1 e.1 = vt ∧ (updateSeller t k c).2 e.2 = cb) ∧ e.2 = k := by
        obtain ⟨⟨h1, h2⟩, hk⟩ := h
        subst hk
        simp only [updateSeller, Function.update_self] at h1 h2 ⊢
        exact ⟨⟨h1, le_antisymm (h2 ▸ hcc) (hcb c hc)⟩, trivial⟩
      rw [(pp_ss m hm e he vt cb _ k).1 h, (pp_ss m hm e he vt cb _ k).1 h']
    · rw [(pp_ss m hm e he vt cb _ k).2 h]
      exact pp_ss_nonneg m hm e he vt cb _ k

end pp


theorem pp_virtGFT_pos (m : Market B S) (hm : m.IsValid) (hfs : IsFiniteSupportMarket m)
    (e : B × S) (he : {e} ∈ m.family) (vt cb : ℝ)
    (hvt0 : vt ∈ atoms (m.buyerLaw e.1)) (hcb0 : cb ∈ atoms (m.sellerLaw e.2))
    (hvt : ∀ y ∈ atoms (m.buyerLaw e.1), y ≤ vt) (hcb : ∀ y ∈ atoms (m.sellerLaw e.2), cb ≤ y)
    (hlt : cb < vt) : 0 < virtGFT m (ppAlloc e vt cb) := by
  have heE : e ∈ m.edges := Comb.family_subset_edges m hm he (Finset.mem_singleton_self e)
  set A : Set (Profile B S) := {t | t.1 e.1 = vt ∧ t.2 e.2 = cb} with hA
  have hpt : ∀ t : Profile B S, ∑ e' ∈ m.edges, (discVirtualValue (m.buyerLaw e'.1) (t.1 e'.1) -
      discVirtualCost (m.sellerLaw e'.2) (t.2 e'.2)) * edgeProb m (ppAlloc e vt cb) t e' =
      A.indicator (fun _ => vt - cb) t := by
    intro t
    by_cases hc : t.1 e.1 = vt ∧ t.2 e.2 = cb
    · simp_rw [edgeProb_pp_pos m hm e he vt cb t hc, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', if_pos heE, Set.indicator_of_mem (show t ∈ A from hc), hc.1, hc.2,
        dvv_top _ (hfs.1 e.1) vt hvt, dvc_bot _ (hfs.2 e.2) cb hcb]
    · simp_rw [edgeProb_pp_neg m hm e he vt cb t hc, mul_zero]
      rw [Finset.sum_const_zero, Set.indicator_of_notMem (show t ∉ A from hc)]
  have hAeq : A = {b : B → ℝ | b e.1 = vt} ×ˢ {c : S → ℝ | c e.2 = cb} := by
    ext ⟨b, c⟩; simp [hA]
  have hmeasA : MeasurableSet A := by
    rw [hAeq]
    exact (measurableSet_singleton vt).preimage (measurable_pi_apply e.1) |>.prod
      ((measurableSet_singleton cb).preimage (measurable_pi_apply e.2))
  have := fun i => (hm.buyerLaw_valid i).1
  have := fun j => (hm.sellerLaw_valid j).1
  have := Meas.AuxM.sellerMeasure_isProb m hm
  have := Meas.AuxM.buyerMeasure_isProb m hm
  have h1 : buyerMeasure m {b : B → ℝ | b e.1 = vt} = m.buyerLaw e.1 {vt} :=
    (measurePreserving_eval m.buyerLaw e.1).measure_preimage (measurableSet_singleton vt).nullMeasurableSet
  have h2 : sellerMeasure m {c : S → ℝ | c e.2 = cb} = m.sellerLaw e.2 {cb} :=
    (measurePreserving_eval m.sellerLaw e.2).measure_preimage (measurableSet_singleton cb).nullMeasurableSet
  have hApos : 0 < (typeMeasure m).real A := by
    have := Meas.typeMeasure_isProb m hm
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [hAeq]; unfold typeMeasure
    rw [Measure.prod_prod, h1, h2]
    exact ENNReal.mul_pos (ne_of_gt hvt0) (ne_of_gt hcb0)
  unfold virtGFT
  simp_rw [hpt]
  rw [integral_indicator_const _ hmeasA, smul_eq_mul]
  exact mul_pos hApos (by linarith)

theorem exists_pos_edge (m : Market B S) (hm : m.IsValid) (hpos : 0 < firstBestGFT m)
    (hae : ∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t) :
    ∃ t, IsSupportProfile m t ∧ ∃ e ∈ m.edges, {e} ∈ m.family ∧ t.2 e.2 < t.1 e.1 := by
  by_contra h
  push Not at h
  have hle : ∀ᵐ t ∂typeMeasure m, (⨆ M : m.family, gft (M : Finset (B × S)) t) ≤ 0 := by
    filter_upwards [hae] with t ht
    have : Nonempty m.family := ⟨⟨∅, Comb.AuxC.empty_mem m hm⟩⟩
    refine ciSup_le fun M => ?_
    unfold gft
    refine Finset.sum_nonpos fun e he => ?_
    have h1 := h t ht.1 e (Comb.family_subset_edges m hm M.2 he)
      (hm.family_downward _ M.2 _ (Finset.singleton_subset_iff.2 he))
    linarith
  have := integral_nonpos_of_ae hle
  unfold firstBestGFT at hpos
  linarith

theorem main (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m) :
    1 / 2 * firstBestGFT m ≤ secondBest m := by
  obtain ⟨hae, hI⟩ := finiteSupport_ae_integrable m hm hfs
  have hv := hm.1
  have sb_ge : ∀ A : Mechanism B S, IsSBFeasible m A → ordGFT m A.alloc ≤ secondBest m := by
    intro A hA
    apply le_csSup
    · refine ⟨(m.edges.card : ℝ), ?_⟩
      rintro g ⟨A', hA', rfl⟩
      exact (sb_wellposed m hm).2 A' hA'
    · exact ⟨A, hA, rfl⟩
  rcases eq_or_lt_of_le (firstBestGFT_nonneg m hv) with h0 | hpos
  · rw [← h0]
    obtain ⟨A, hA, hA0⟩ := (sb_wellposed m hm).1
    have := sb_ge A hA
    rw [hA0] at this; linarith
  obtain ⟨t0, ht0, e, heE, heF, hlt⟩ := exists_pos_edge m hv hpos hae
  obtain ⟨vt, hvt0, hvt1, hvt2⟩ := exists_top (m.buyerLaw e.1) (hfs.1 e.1) _ (ht0.1 e.1)
  obtain ⟨cb, hcb0, hcb1, hcb2⟩ := exists_bot (m.sellerLaw e.2) (hfs.2 e.2) _ (ht0.2 e.2)
  have hpp := pp_inPolytope m hv e heF vt cb hI hvt2 hcb2
  have hppB := pp_virtGFT_pos m hv hfs e heF vt cb hvt0 hcb0 hvt2 hcb2 (by linarith)
  have hrank := cardRank_spec (B := B) (S := S) m
  obtain ⟨p, ⟨q, hq, rfl⟩, h1, h2⟩ := sep2 _ (convex_image m hI) (1 / 2 * firstBestGFT m)
    ⟨_, ⟨_, hpp, rfl⟩, hppB⟩ (by
      intro α hα
      rcases eq_or_lt_of_le hα with rfl | hα'
      · refine ⟨_, ⟨fbAlloc m cardRank, fb_inPolytope m hv cardRank hrank.1 hI, rfl⟩, ?_⟩
        simp only [zero_mul, add_zero]
        rw [ordGFT_fb m hv cardRank hrank.1]
        linarith
      · refine ⟨_, ⟨qAlpha m cardRank α, lemma_4_8 m hm hfs cardRank hrank α hα', rfl⟩, ?_⟩
        have h49 := lemma_4_9 m hm hfs cardRank hrank α hα'
        have := h49.2.2 hpos
        dsimp only
        linarith [h49.1])
  dsimp only at h1 h2
  obtain ⟨A, hAadm, hAbic, hAir, hAwbb, hAagree⟩ := (lemma_3_2 m hm hfs q hq).2.2.2 h2.le
  obtain ⟨p', r', h1', h2', h3', h4'⟩ :=
    (lemma_2_3 m hm A.alloc).1 ⟨A.pay, A.recv, hAadm, hAbic, hAir, hAwbb⟩
  have hfeas : IsSBFeasible m ⟨A.alloc, p', r'⟩ := ⟨h1', h2', h3', h4'⟩
  have heq : ordGFT m A.alloc = ordGFT m q := by
    unfold ordGFT
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold edgeProb
    rw [Finset.sum_congr rfl fun M _ => hAagree t ht.1 M]
  have := sb_ge _ hfeas
  dsimp only at this
  linarith

end SecondBestMatch.T410Aux

theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S) (hm : SecondBestMatch.IsUnitMarket m)
    (hfs : SecondBestMatch.IsFiniteSupportMarket m) :
    1 / 2 * SecondBestMatch.firstBestGFT m ≤ SecondBestMatch.secondBest m :=
  SecondBestMatch.T410Aux.main m hm hfs
