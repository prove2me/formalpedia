-- Prove2me | solution 1 for SecondBestMatch.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:07.415997+00:00
-- url     : https://prove2.me/submissions/9002c209-f406-4b30-85e1-49a827ced37c

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Definitions.hex_7c.hex_ed.Def_SecondBestMatch_secondBest
import Definitions.hex_c9.hex_39.Def_SecondBestMatch_lagrangianValue
import Theorems.hex_b3.hex_89.Thm_SecondBestMatch_lemma_3_2
import Theorems.hex_c7.hex_43.Thm_SecondBestMatch_lemma_2_3
import Theorems.hex_cf.hex_a9.Thm_SecondBestMatch_sb_wellposed
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable
import Theorems.hex_28.hex_44.Thm_SecondBestMatch_feasible_virtGFT_nonneg

open MeasureTheory Set MatchingGFT.TightE

set_option linter.unusedSectionVars false

namespace SecondBestMatch.P33Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

/-- The finite set of support profiles. -/
theorem exists_T (m : Market B S) (hfs : IsFiniteSupportMarket m) :
    ∃ T : Finset (Profile B S), ∀ t, t ∈ T ↔ IsSupportProfile m t := by
  classical
  choose sB hsB using hfs.1
  choose sS hsS using hfs.2
  have hsub : {t : Profile B S | IsSupportProfile m t} ⊆
      (Set.pi univ fun i => (↑(sB i) : Set ℝ)) ×ˢ (Set.pi univ fun j => (↑(sS j) : Set ℝ)) := by
    intro t ht
    refine ⟨fun i _ => ?_, fun j _ => ?_⟩
    · by_contra h
      have h1 := ht.1 i
      have : m.buyerLaw i {t.1 i} ≤ m.buyerLaw i (↑(sB i) : Set ℝ)ᶜ :=
        measure_mono (singleton_subset_iff.2 h)
      rw [hsB i] at this
      exact absurd h1 (by simp [atoms]; exact nonpos_iff_eq_zero.1 this)
    · by_contra h
      have h1 := ht.2 j
      have : m.sellerLaw j {t.2 j} ≤ m.sellerLaw j (↑(sS j) : Set ℝ)ᶜ :=
        measure_mono (singleton_subset_iff.2 h)
      rw [hsS j] at this
      exact absurd h1 (by simp [atoms]; exact nonpos_iff_eq_zero.1 this)
  have hfin : ({t : Profile B S | IsSupportProfile m t}).Finite :=
    ((Set.Finite.pi fun i => (sB i).finite_toSet).prod
      (Set.Finite.pi fun j => (sS j).finite_toSet)).subset hsub
  exact ⟨hfin.toFinset, fun t => by simp⟩

theorem integral_eq_sum (μ : Measure (Profile B S)) (T : Finset (Profile B S))
    (hae : ∀ᵐ t ∂μ, t ∈ T) (f : Profile B S → ℝ) (hf : Integrable f μ) :
    ∫ t, f t ∂μ = ∑ t ∈ T, μ.real {t} * f t := by
  have h1 : μ.restrict (↑T : Set (Profile B S)) = μ := Measure.restrict_eq_self_of_ae_mem hae
  rw [← h1, setIntegral_finset T hf.integrableOn]
  simp only [smul_eq_mul, h1]

theorem cont_int (μ : Measure (Profile B S)) (T : Finset (Profile B S))
    (hae : ∀ᵐ t ∂μ, t ∈ T) (hint : ∀ f : Profile B S → ℝ, Integrable f μ)
    (F : (Profile B S → Finset (B × S) → ℝ) → Profile B S → ℝ)
    (hF : ∀ t, Continuous fun q => F q t) :
    Continuous fun q => ∫ t, F q t ∂μ := by
  have : (fun q => ∫ t, F q t ∂μ) = fun q => ∑ t ∈ T, μ.real {t} * F q t := by
    funext q; exact integral_eq_sum μ T hae _ (hint _)
  rw [this]
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (hF t)

theorem cont_edgeProb (m : Market B S) (t : Profile B S) (e : B × S) :
    Continuous fun q : Profile B S → Finset (B × S) → ℝ => edgeProb m q t e := by
  unfold edgeProb; fun_prop

theorem edgeProb_comb (m : Market B S) (q1 q2 : Profile B S → Finset (B × S) → ℝ) (a b : ℝ)
    (t : Profile B S) (e : B × S) :
    edgeProb m (fun t M => a * q1 t M + b * q2 t M) t e = a * edgeProb m q1 t e + b * edgeProb m q2 t e := by
  simp [edgeProb, Finset.sum_add_distrib, Finset.mul_sum]


section Ctx

variable (m : Market B S) (T : Finset (Profile B S))
  (hT : ∀ t, t ∈ T ↔ IsSupportProfile m t) (hae : ∀ᵐ t ∂typeMeasure m, t ∈ T)
  (hint : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m))
include hT hae hint

omit hae hint in
theorem upd_buyer {t : Profile B S} (ht : t ∈ T) (i : B) {z : ℝ} (hz : z ∈ atoms (m.buyerLaw i)) :
    updateBuyer t i z ∈ T := by
  rw [hT] at ht ⊢
  refine ⟨fun i' => ?_, fun j => ht.2 j⟩
  simp only [updateBuyer, Function.update_apply]
  split_ifs with h
  · subst h; exact hz
  · exact ht.1 i'

omit hae hint in
theorem upd_seller {t : Profile B S} (ht : t ∈ T) (j : S) {z : ℝ} (hz : z ∈ atoms (m.sellerLaw j)) :
    updateSeller t j z ∈ T := by
  rw [hT] at ht ⊢
  refine ⟨fun i => ht.1 i, fun j' => ?_⟩
  simp only [updateSeller, Function.update_apply]
  split_ifs with h
  · subst h; exact hz
  · exact ht.2 j'

omit hT hae hint in
theorem edgeProb_congr {q q' : Profile B S → Finset (B × S) → ℝ} {t : Profile B S}
    (h : ∀ M, q t M = q' t M) (e : B × S) : edgeProb m q t e = edgeProb m q' t e := by
  simp [edgeProb, h]

section Congr
variable {q q' : Profile B S → Finset (B × S) → ℝ} (hq : ∀ t ∈ T, ∀ M, q t M = q' t M)
include hq

omit hT hint in
theorem ordGFT_congr : ordGFT m q = ordGFT m q' := by
  unfold ordGFT
  refine integral_congr_ae (hae.mono fun t ht => ?_)
  simp only [edgeProb_congr m (hq t ht)]

omit hT hint in
theorem virtGFT_congr : virtGFT m q = virtGFT m q' := by
  unfold virtGFT
  refine integral_congr_ae (hae.mono fun t ht => ?_)
  simp only [edgeProb_congr m (hq t ht)]

omit hint in
theorem ibs_congr (i : B) {z : ℝ} (hz : z ∈ atoms (m.buyerLaw i)) :
    interimBuyerService m q i z = interimBuyerService m q' i z := by
  unfold interimBuyerService buyerService
  refine integral_congr_ae (hae.mono fun t ht => ?_)
  simp only [edgeProb_congr m (hq _ (upd_buyer m T hT ht i hz))]

omit hint in
theorem iss_congr (j : S) {z : ℝ} (hz : z ∈ atoms (m.sellerLaw j)) :
    interimSellerService m q j z = interimSellerService m q' j z := by
  unfold interimSellerService sellerService
  refine integral_congr_ae (hae.mono fun t ht => ?_)
  simp only [edgeProb_congr m (hq _ (upd_seller m T hT ht j hz))]

omit hint in
theorem inPolytope_congr (h : InPolytope m q) : InPolytope m q' where
  nonneg t ht M := by rw [← hq t ((hT t).2 ht)]; exact h.nonneg t ht M
  feasible t ht M hM := by rw [← hq t ((hT t).2 ht)]; exact h.feasible t ht M hM
  sum_one t ht := by simp only [← hq t ((hT t).2 ht)]; exact h.sum_one t ht
  buyer_mono i v hv v' hv' hvv := by
    rw [← ibs_congr m T hT hae hq i hv, ← ibs_congr m T hT hae hq i hv']
    exact h.buyer_mono i v hv v' hv' hvv
  seller_anti j c hc c' hc' hcc := by
    rw [← iss_congr m T hT hae hq j hc, ← iss_congr m T hT hae hq j hc']
    exact h.seller_anti j c hc c' hc' hcc

end Congr

omit hT hae in
theorem int_comb (F : (Profile B S → Finset (B × S) → ℝ) → Profile B S → ℝ)
    (q1 q2 : Profile B S → Finset (B × S) → ℝ) (a b : ℝ)
    (hF : ∀ t, F (fun t M => a * q1 t M + b * q2 t M) t = a * F q1 t + b * F q2 t) :
    ∫ t, F (fun t M => a * q1 t M + b * q2 t M) t ∂typeMeasure m =
      a * ∫ t, F q1 t ∂typeMeasure m + b * ∫ t, F q2 t ∂typeMeasure m := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint _) (hint _)]
  exact integral_congr_ae (Filter.Eventually.of_forall hF)

omit hT hae in
theorem ordGFT_comb (q1 q2 : Profile B S → Finset (B × S) → ℝ) (a b : ℝ) :
    ordGFT m (fun t M => a * q1 t M + b * q2 t M) = a * ordGFT m q1 + b * ordGFT m q2 := by
  unfold ordGFT
  refine int_comb m hint (fun q t => ∑ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m q t e) q1 q2 a b
    fun t => ?_
  simp only [edgeProb_comb, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

omit hT hae in
theorem virtGFT_comb (q1 q2 : Profile B S → Finset (B × S) → ℝ) (a b : ℝ) :
    virtGFT m (fun t M => a * q1 t M + b * q2 t M) = a * virtGFT m q1 + b * virtGFT m q2 := by
  unfold virtGFT
  refine int_comb m hint (fun q t => ∑ e ∈ m.edges, (discVirtualValue (m.buyerLaw e.1) (t.1 e.1) -
    discVirtualCost (m.sellerLaw e.2) (t.2 e.2)) * edgeProb m q t e) q1 q2 a b fun t => ?_
  simp only [edgeProb_comb, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

omit hT hae in
theorem ibs_comb (q1 q2 : Profile B S → Finset (B × S) → ℝ) (a b : ℝ) (i : B) (z : ℝ) :
    interimBuyerService m (fun t M => a * q1 t M + b * q2 t M) i z =
      a * interimBuyerService m q1 i z + b * interimBuyerService m q2 i z := by
  unfold interimBuyerService
  refine int_comb m hint (fun q t => buyerService m q (updateBuyer t i z) i) q1 q2 a b fun t => ?_
  simp only [buyerService, edgeProb_comb, Finset.mul_sum, ← Finset.sum_add_distrib]

omit hT hae in
theorem iss_comb (q1 q2 : Profile B S → Finset (B × S) → ℝ) (a b : ℝ) (j : S) (z : ℝ) :
    interimSellerService m (fun t M => a * q1 t M + b * q2 t M) j z =
      a * interimSellerService m q1 j z + b * interimSellerService m q2 j z := by
  unfold interimSellerService
  refine int_comb m hint (fun q t => sellerService m q (updateSeller t j z) j) q1 q2 a b fun t => ?_
  simp only [sellerService, edgeProb_comb, Finset.mul_sum, ← Finset.sum_add_distrib]

omit hT hae in
theorem inPolytope_comb {q1 q2 : Profile B S → Finset (B × S) → ℝ} (h1 : InPolytope m q1)
    (h2 : InPolytope m q2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    InPolytope m (fun t M => a * q1 t M + b * q2 t M) where
  nonneg t ht M := by
    have := h1.nonneg t ht M; have := h2.nonneg t ht M; positivity
  feasible t ht M hM := by simp [h1.feasible t ht M hM, h2.feasible t ht M hM]
  sum_one t ht := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.sum_one t ht,
      h2.sum_one t ht, mul_one, mul_one, hab]
  buyer_mono i v hv v' hv' hvv := by
    rw [ibs_comb m hint, ibs_comb m hint]
    have := h1.buyer_mono i v hv v' hv' hvv; have := h2.buyer_mono i v hv v' hv' hvv
    nlinarith
  seller_anti j c hc c' hc' hcc := by
    rw [iss_comb m hint, iss_comb m hint]
    have := h1.seller_anti j c hc c' hc' hcc; have := h2.seller_anti j c hc c' hc' hcc
    nlinarith

omit hT in
theorem cont_ordGFT : Continuous fun q => ordGFT m q := by
  unfold ordGFT
  exact cont_int _ T hae hint _ fun t =>
    continuous_finsetSum _ fun e _ => continuous_const.mul (cont_edgeProb m t e)

omit hT in
theorem cont_virtGFT : Continuous fun q => virtGFT m q := by
  unfold virtGFT
  exact cont_int _ T hae hint _ fun t =>
    continuous_finsetSum _ fun e _ => continuous_const.mul (cont_edgeProb m t e)

omit hT in
theorem cont_ibs (i : B) (z : ℝ) : Continuous fun q => interimBuyerService m q i z := by
  unfold interimBuyerService
  exact cont_int _ T hae hint _ fun t => by
    unfold buyerService; exact continuous_finsetSum _ fun e _ => cont_edgeProb m _ e

omit hT in
theorem cont_iss (j : S) (z : ℝ) : Continuous fun q => interimSellerService m q j z := by
  unfold interimSellerService
  exact cont_int _ T hae hint _ fun t => by
    unfold sellerService; exact continuous_finsetSum _ fun e _ => cont_edgeProb m _ e

omit hT in
theorem isClosed_polytope : IsClosed {q : Profile B S → Finset (B × S) → ℝ | InPolytope m q} := by
  have : {q : Profile B S → Finset (B × S) → ℝ | InPolytope m q} =
      {q | ∀ t, IsSupportProfile m t → ∀ M, 0 ≤ q t M} ∩
      {q | ∀ t, IsSupportProfile m t → ∀ M, M ∉ m.family → q t M = 0} ∩
      {q | ∀ t, IsSupportProfile m t → ∑ M ∈ m.family, q t M = 1} ∩
      {q | ∀ i, ∀ v ∈ atoms (m.buyerLaw i), ∀ v' ∈ atoms (m.buyerLaw i), v ≤ v' →
        interimBuyerService m q i v ≤ interimBuyerService m q i v'} ∩
      {q | ∀ j, ∀ c ∈ atoms (m.sellerLaw j), ∀ c' ∈ atoms (m.sellerLaw j), c ≤ c' →
        interimSellerService m q j c' ≤ interimSellerService m q j c} := by
    ext q
    constructor
    · intro h; exact ⟨⟨⟨⟨h.nonneg, h.feasible⟩, h.sum_one⟩, h.buyer_mono⟩, h.seller_anti⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  rw [this]
  simp only [ofPred_forall]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun M =>
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun M =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_iInter fun v' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (cont_ibs m T hae hint i v) (cont_ibs m T hae hint i v')
  · exact isClosed_iInter fun j => isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_iInter fun c' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (cont_iss m T hae hint j c') (cont_iss m T hae hint j c)

/-- The truncated polytope. -/
def Kset : Set (Profile B S → Finset (B × S) → ℝ) :=
  {q | InPolytope m q ∧ ∀ t, t ∉ T → ∀ M, q t M = 0}

theorem isCompact_K : IsCompact (Kset m T) := by
  have hbox : IsCompact (Set.pi univ fun _ : Profile B S =>
      Set.pi univ fun _ : Finset (B × S) => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · show IsClosed ({q | InPolytope m q} ∩ {q | ∀ t, t ∉ T → ∀ M, q t M = 0})
    refine (isClosed_polytope m T hae hint).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun M =>
      isClosed_eq (by fun_prop) continuous_const
  · rintro q ⟨hq, hoff⟩ t - M -
    by_cases ht : t ∈ T
    · have hsp := (hT t).1 ht
      refine ⟨hq.nonneg t hsp M, ?_⟩
      by_cases hM : M ∈ m.family
      · rw [← hq.sum_one t hsp]
        exact Finset.single_le_sum (fun M' _ => hq.nonneg t hsp M') hM
      · rw [hq.feasible t hsp M hM]; norm_num
    · rw [hoff t ht M]; norm_num

omit hint in
theorem trunc_mem {q : Profile B S → Finset (B × S) → ℝ} (hq : InPolytope m q) :
    (fun t M => if t ∈ T then q t M else 0) ∈ Kset m T ∧
      ∀ t ∈ T, ∀ M, q t M = (fun t M => if t ∈ T then q t M else 0) t M := by
  have hag : ∀ t ∈ T, ∀ M, q t M = (fun t M => if t ∈ T then q t M else 0) t M := by
    intro t ht M; simp [ht]
  exact ⟨⟨inPolytope_congr m T hT hae hag hq, fun t ht M => by simp [ht]⟩, hag⟩

theorem convex_K : Convex ℝ (Kset m T) := by
  intro q1 h1 q2 h2 a b ha hb hab
  have : a • q1 + b • q2 = fun t M => a * q1 t M + b * q2 t M := by
    funext t M; simp
  rw [this]
  exact ⟨inPolytope_comb m hint h1.1 h2.1 ha hb hab, fun t ht M => by simp [h1.2 t ht M, h2.2 t ht M]⟩

end Ctx

theorem lin_nonneg {c a v : ℝ} (h : ∀ s : ℝ, 0 ≤ s → v < c + s * a) : 0 ≤ a := by
  by_contra h'
  push Not at h'
  have hs : 0 ≤ |c - v| / (-a) := div_nonneg (abs_nonneg _) (by linarith)
  have h1 := h _ hs
  have hne : a ≠ 0 := ne_of_lt h'
  have h2 : |c - v| / (-a) * a = -|c - v| := by field_simp
  rw [h2] at h1
  have := le_abs_self (c - v)
  linarith

end SecondBestMatch.P33Aux

open SecondBestMatch SecondBestMatch.P33Aux in
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m)
    (hfs : IsFiniteSupportMarket m) :
    ((∃ q, InPolytope m q ∧ 0 ≤ virtGFT m q ∧ ordGFT m q = secondBest m) ∧
      ∀ q, InPolytope m q → 0 ≤ virtGFT m q → ordGFT m q ≤ secondBest m) ∧
    (∀ α : ℝ, 0 ≤ α → ∃ q, InPolytope m q ∧
      (∀ q', InPolytope m q' → ordGFT m q' + α * virtGFT m q' ≤ ordGFT m q + α * virtGFT m q) ∧
      ordGFT m q + α * virtGFT m q = lagrangianValue m α) ∧
    secondBest m = sInf (lagrangianValue m '' Ici 0) := by
  obtain ⟨T, hT⟩ := exists_T m hfs
  obtain ⟨hae0, hint⟩ := finiteSupport_ae_integrable m hm hfs
  have hae : ∀ᵐ t ∂typeMeasure m, t ∈ T := hae0.mono fun t ht => (hT t).2 ht.1
  have hle : ∀ A, IsSBFeasible m A → ordGFT m A.alloc ≤ secondBest m := by
    intro A hA
    unfold secondBest
    exact le_csSup ⟨(m.edges.card : ℝ), by rintro g ⟨A', hA', rfl⟩; exact (sb_wellposed m hm).2 A' hA'⟩
      ⟨A, hA, rfl⟩
  have hsble : ∀ c : ℝ, (∀ A, IsSBFeasible m A → ordGFT m A.alloc ≤ c) → secondBest m ≤ c := by
    intro c h
    unfold secondBest
    obtain ⟨A0, hA0, -⟩ := (sb_wellposed m hm).1
    exact csSup_le ⟨_, A0, hA0, rfl⟩ (by rintro g ⟨A, hA, rfl⟩; exact h A hA)
  have hfeas : ∀ q, InPolytope m q → 0 ≤ virtGFT m q → ordGFT m q ≤ secondBest m := by
    intro q hq hB
    obtain ⟨A, hAd, hAB, hAI, hAW, hag⟩ := ((lemma_3_2 m hm hfs q hq).2.2).2 hB
    obtain ⟨a, p, r⟩ := A
    obtain ⟨p', r', h1, h2, h3, h4⟩ := (lemma_2_3 m hm a).1 ⟨p, r, hAd, hAB, hAI, hAW⟩
    have := hle ⟨a, p', r'⟩ ⟨h1, h2, h3, h4⟩
    rw [ordGFT_congr m T hae (q' := a) (fun t ht M => (hag t ((hT t).1 ht) M).symm)]
    exact this
  -- a point of `K` with nonnegative virtual surplus
  obtain ⟨A0, hA0, -⟩ := (sb_wellposed m hm).1
  obtain ⟨hP0, hB0⟩ := feasible_virtGFT_nonneg m hm hfs A0 hA0
  obtain ⟨hK0, hag0⟩ := trunc_mem m T hT hae hP0
  have hB0' := hB0
  rw [virtGFT_congr m T hae hag0] at hB0'
  have hKc := isCompact_K m T hT hae hint
  have hGc := cont_ordGFT m T hae hint
  have hBc := cont_virtGFT m T hae hint
  -- part (i)
  obtain ⟨q1, hq1, hmax1⟩ := (hKc.inter_right (isClosed_le continuous_const hBc)).exists_isMaxOn
    ⟨_, hK0, hB0'⟩ hGc.continuousOn
  have hq1eq : ordGFT m q1 = secondBest m := by
    refine le_antisymm (hfeas q1 hq1.1.1 hq1.2) (hsble _ fun A hA => ?_)
    obtain ⟨hP, hBA⟩ := feasible_virtGFT_nonneg m hm hfs A hA
    obtain ⟨hmem, hag⟩ := trunc_mem m T hT hae hP
    rw [ordGFT_congr m T hae hag]
    exact isMaxOn_iff.1 hmax1 _ ⟨hmem, by show 0 ≤ virtGFT m _; rw [← virtGFT_congr m T hae hag]; exact hBA⟩
  -- part (ii)
  have hL : ∀ α : ℝ, ∃ q, InPolytope m q ∧
      (∀ q', InPolytope m q' → ordGFT m q' + α * virtGFT m q' ≤ ordGFT m q + α * virtGFT m q) ∧
      ordGFT m q + α * virtGFT m q = lagrangianValue m α := by
    intro α
    obtain ⟨q2, hq2, hmax2⟩ := hKc.exists_isMaxOn ⟨_, hK0⟩
      (hGc.add (continuous_const.mul hBc)).continuousOn
    have hbd : ∀ q', InPolytope m q' →
        ordGFT m q' + α * virtGFT m q' ≤ ordGFT m q2 + α * virtGFT m q2 := by
      intro q' hq'
      obtain ⟨hmem, hag⟩ := trunc_mem m T hT hae hq'
      rw [ordGFT_congr m T hae hag, virtGFT_congr m T hae hag]
      exact isMaxOn_iff.1 hmax2 _ hmem
    refine ⟨q2, hq2.1, hbd, ?_⟩
    unfold lagrangianValue
    have hG : IsGreatest ((fun q => ordGFT m q + α * virtGFT m q) '' {q | InPolytope m q})
        (ordGFT m q2 + α * virtGFT m q2) :=
      ⟨⟨q2, hq2.1, rfl⟩, by rintro _ ⟨q', hq', rfl⟩; exact hbd q' hq'⟩
    exact hG.csSup_eq.symm
  have hweak : ∀ α : ℝ, 0 ≤ α → secondBest m ≤ lagrangianValue m α := by
    intro α hα
    obtain ⟨q, hq, hbd, heq⟩ := hL α
    rw [← heq, ← hq1eq]
    have := hbd q1 hq1.1.1
    nlinarith [mul_nonneg hα hq1.2]
  refine ⟨⟨⟨q1, hq1.1.1, hq1.2, hq1eq⟩, hfeas⟩, fun α _ => hL α, ?_⟩
  -- part (iii)
  apply le_antisymm
  · exact le_csInf ⟨lagrangianValue m 0, ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩⟩ (by rintro _ ⟨α, hα, rfl⟩; exact hweak α hα)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hCconv : Convex ℝ ((fun q => (ordGFT m q, virtGFT m q)) '' Kset m T) := by
    rintro _ ⟨q1, h1, rfl⟩ _ ⟨q2, h2, rfl⟩ a b ha hb hab
    refine ⟨a • q1 + b • q2, convex_K m T hT hae hint h1 h2 ha hb hab, ?_⟩
    have : a • q1 + b • q2 = fun t M => a * q1 t M + b * q2 t M := by funext t M; simp
    simp only [this, ordGFT_comb m hint, virtGFT_comb m hint]
    ext <;> simp
  have hCcomp : IsCompact ((fun q => (ordGFT m q, virtGFT m q)) '' Kset m T) :=
    hKc.image (hGc.prodMk hBc)
  have hQconv : Convex ℝ {p : ℝ × ℝ | secondBest m + δ ≤ p.1 ∧ 0 ≤ p.2} := by
    intro x hx y hy a b ha hb hab
    have e1 := mul_le_mul_of_nonneg_left hx.1 ha
    have e2 := mul_le_mul_of_nonneg_left hy.1 hb
    have e3 := mul_nonneg ha hx.2
    have e4 := mul_nonneg hb hy.2
    have e5 : (a + b) * (secondBest m + δ) = secondBest m + δ := by rw [hab, one_mul]
    refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> nlinarith
  have hQcl : IsClosed {p : ℝ × ℝ | secondBest m + δ ≤ p.1 ∧ 0 ≤ p.2} :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)
  have hdisj : Disjoint ((fun q => (ordGFT m q, virtGFT m q)) '' Kset m T)
      {p : ℝ × ℝ | secondBest m + δ ≤ p.1 ∧ 0 ≤ p.2} := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨h1, h2⟩
    have := hfeas q hq.1 h2
    simp only at h1
    linarith
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed hCconv hCcomp hQconv hQcl hdisj
  have hf : ∀ x y : ℝ, f (x, y) = x * f (1, 0) + y * f (0, 1) := by
    intro x y
    have : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hQmem : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → v < (secondBest m + δ + s) * f (1, 0) + t * f (0, 1) := by
    intro s t hs ht
    have := hfv (secondBest m + δ + s, t) ⟨by simp only; linarith, ht⟩
    rwa [hf] at this
  have ha1 : 0 ≤ f (1, 0) := lin_nonneg (c := (secondBest m + δ) * f (1, 0)) (v := v) fun s hs => by
    have := hQmem s 0 hs le_rfl; linarith
  have ha2 : 0 ≤ f (0, 1) := lin_nonneg (c := (secondBest m + δ) * f (1, 0)) (v := v) fun s hs => by
    have := hQmem 0 s le_rfl hs; linarith
  have hC0 := hfu _ ⟨_, hK0, rfl⟩
  rw [hf] at hC0
  have ha1pos : 0 < f (1, 0) := by
    rcases ha1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h00 := hQmem 0 0 le_rfl le_rfl
      rw [← h] at hC0 h00
      have := mul_nonneg hB0' ha2
      nlinarith
  obtain ⟨q, hq, hbd, heq⟩ := hL (f (0, 1) / f (1, 0))
  have hval : ordGFT m q + f (0, 1) / f (1, 0) * virtGFT m q ≤ secondBest m + δ := by
    obtain ⟨hmem, hag⟩ := trunc_mem m T hT hae hq
    rw [ordGFT_congr m T hae hag, virtGFT_congr m T hae hag]
    have h1 := hfu _ ⟨_, hmem, rfl⟩
    rw [hf] at h1
    have h2 := hQmem 0 0 le_rfl le_rfl
    set G := ordGFT m (fun t M => if t ∈ T then q t M else 0)
    set Bv := virtGFT m (fun t M => if t ∈ T then q t M else 0)
    have key : (G + f (0, 1) / f (1, 0) * Bv) * f (1, 0) = G * f (1, 0) + Bv * f (0, 1) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ ha1pos
    rw [key]
    nlinarith
  rw [heq] at hval
  refine le_trans (csInf_le ⟨secondBest m, by rintro _ ⟨α, hα, rfl⟩; exact hweak α hα⟩
    ⟨_, div_nonneg ha2 ha1, rfl⟩) hval
