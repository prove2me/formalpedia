-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_S1_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:44.578121+00:00
-- url     : https://prove2.me/submissions/2645831a-ade6-4f0d-b633-137c8fb72010

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_e3.hex_53.Thm_MajorityDepthThree_Exact_Cover_restrict_IH
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
import Theorems.hex_3c.hex_05.Thm_MajorityDepthThree_Exact_Cover_case_iso_pair
import Theorems.hex_bb.hex_a7.Thm_MajorityDepthThree_Exact_Cover_iso_bound

set_option autoImplicit false

namespace MajorityDepthThree.Exact.S1AAux


variable {α : Type} [DecidableEq α]

/-- restriction with given positive and negative parts and no extra clauses -/
def mkR (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) : Restriction V where
  pos := P
  neg := N
  pos_sub := hP
  neg_sub := hN
  disjoint := hd
  extra := ∅
  extra_valid := by intro c hc; simp at hc

@[simp] theorem mkR_pos (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).pos = P := rfl
@[simp] theorem mkR_neg (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).neg = N := rfl
@[simp] theorem mkR_extra (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).extra = ∅ := rfl
@[simp] theorem mkR_support (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).support = P ∪ N := rfl

theorem mem_restrict {V : Finset α} (F : CNF α) (ρ : Restriction V) (x : Clause α) (hx : x ∈ F)
    (h1 : Disjoint x.1 ρ.pos) (h2 : Disjoint x.2 ρ.neg) :
    (x.1 \ ρ.support, x.2 \ ρ.support) ∈ restrictCNF F ρ := by
  unfold restrictCNF
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h1, h2⟩, rfl⟩

theorem restrict_cases {V : Finset α} (F : CNF α) (ρ : Restriction V) (y : Clause α)
    (hy : y ∈ restrictCNF F ρ) :
    (∃ x ∈ F, Disjoint x.1 ρ.pos ∧ Disjoint x.2 ρ.neg ∧ y = (x.1 \ ρ.support, x.2 \ ρ.support))
      ∨ y ∈ ρ.extra := by
  unfold restrictCNF at hy
  rcases Finset.mem_union.mp hy with h | h
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
    exact Or.inl ⟨x, hx, h1, h2, rfl⟩
  · exact Or.inr h

theorem restrict_valid_mono_width {V : Finset α} (F : CNF α) (hv : ValidCNF V F)
    (hm : Monotone F) (hw : Width 3 F) (ρ : Restriction V) (he : ρ.extra = ∅) :
    ValidCNF (V \ ρ.support) (restrictCNF F ρ) ∧ Monotone (restrictCNF F ρ) ∧
      Width 3 (restrictCNF F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases restrict_cases F ρ y hy with ⟨x, hx, -, -, rfl⟩ | h
    · obtain ⟨h1, h2, h3⟩ := hv x hx
      refine ⟨Finset.sdiff_subset_sdiff h1 le_rfl, Finset.sdiff_subset_sdiff h2 le_rfl, ?_⟩
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset h3)
    · rw [he] at h; simp at h
  · intro y hy
    rcases restrict_cases F ρ y hy with ⟨x, hx, -, -, rfl⟩ | h
    · simp [hm x hx]
    · rw [he] at h; simp at h
  · intro y hy
    rcases restrict_cases F ρ y hy with ⟨x, hx, -, -, rfl⟩ | h
    · have := hw x hx
      unfold Clause.width at *
      have a1 := Finset.card_le_card (Finset.sdiff_subset (s := x.1) (t := ρ.support))
      have a2 := Finset.card_le_card (Finset.sdiff_subset (s := x.2) (t := ρ.support))
      simp only at *
      omega
    · rw [he] at h; simp at h

theorem ih_mono {n m : ℕ} (h : CoverIH α n) (hmn : m ≤ n) : CoverIH α m :=
  fun V F hV => h V F (lt_of_lt_of_le hV hmn)

/-- transversal meets each monotone clause -/
theorem trans_meets {V : Finset α} {F : CNF α} (hm : Monotone F) {S : Finset α}
    (hS : S ∈ transversals V F) {c : Clause α} (hc : c ∈ F) : ∃ x ∈ c.1, x ∈ S := by
  classical
  unfold transversals at hS
  have h := (Finset.mem_filter.mp hS).2 c hc
  rcases h with h | h
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
  · rw [hm c hc] at h; simp at h

theorem trans_sub {V : Finset α} {F : CNF α} {S : Finset α}
    (hS : S ∈ transversals V F) : S ⊆ V := by
  classical
  unfold transversals at hS
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1

/-- compatibility via private variables -/
theorem compat_priv {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (he : ρ.extra = ∅) (S : Finset α) (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S) (hpriv : ∀ c ∈ F, Disjoint c.1 ρ.pos → ∀ x ∈ c.1, x ∈ S → x ∉ ρ.neg) :
    Compatible (transversals V F) ρ S := by
  apply Cover.compatible_of_hits V F hv hm ρ S hS hpos
  · intro c hc hd
    obtain ⟨x, hx, hxS⟩ := trans_meets hm hS hc
    refine ⟨x, hx, hxS, ?_⟩
    unfold Restriction.support
    intro hx'
    rcases Finset.mem_union.mp hx' with h | h
    · exact Finset.disjoint_left.mp hd hx h
    · exact hpriv c hc hd x hx hxS h
  · intro c hc; rw [he] at hc; simp at hc

theorem compat_strong {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (he : ρ.extra = ∅) (S : Finset α) (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S) (hneg : Disjoint S ρ.neg) :
    Compatible (transversals V F) ρ S :=
  compat_priv F hv hm ρ he S hS hpos (fun _ _ _ x _ hxS hxn => Finset.disjoint_left.mp hneg hxS hxn)

theorem cov_sub {k : ℕ} (P : Fin k → Prop) {inst : DecidablePred P}
    (g : Fin k → ℝ) (hg : ∀ i, 0 ≤ g i) (J : Finset (Fin k)) (hJ : ∀ i ∈ J, P i) :
    ∑ i ∈ J, g i ≤ ∑ i ∈ Finset.univ.filter P, g i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ i hi⟩
  · intro i _ _; exact hg i

theorem tc_ge {G : CNF α} (E : Finset (Clause α)) (hE : E ⊆ G) (hw : ∀ e ∈ E, e.width = 2) :
    E.card ≤ twoClauseCount G := by
  unfold twoClauseCount
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨hE he, hw e he⟩

theorem budget_le_of {k : ℕ} (G : CNF α) (h : k ≤ twoClauseCount G) :
    coverBudget (twoClauseCount G) ≤ coverBudget k :=
  (Cover.constants).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ h

theorem p_pos' : 0 < p := (Cover.constants).2.2.2.2.2.1

theorem res_le {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (ρ : Restriction V) (he : ρ.extra = ∅)
    (hne : ρ.support.Nonempty) (k : ℕ) (hk : k ≤ twoClauseCount (restrictCNF F ρ)) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget k * p ^ (V \ ρ.support).card := by
  refine le_trans (Cover.restrict_IH V F hv hm hw hIH ρ hne ?_ ?_) ?_
  · rw [he]; intro c hc; simp at hc
  · rw [he]; intro c hc; simp at hc
  · exact mul_le_mul_of_nonneg_right (budget_le_of _ hk) (pow_nonneg p_pos'.le _)

theorem budget_le_one (k : ℕ) : coverBudget k ≤ 1 :=
  ((Cover.constants).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).2

theorem pair_width {x y : α} (h : x ≠ y) : Clause.width (({x, y} : Finset α), (∅ : Finset α)) = 2 := by
  unfold Clause.width; simp [Finset.card_pair h]

theorem valid_shrink {W I : Finset α} {G : CNF α} (hv : ValidCNF W G)
    (h : ∀ y ∈ G, Disjoint y.1 I ∧ Disjoint y.2 I) : ValidCNF (W \ I) G := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := hv y hy
  exact ⟨Finset.subset_sdiff.mpr ⟨h1, (h y hy).1⟩, Finset.subset_sdiff.mpr ⟨h2, (h y hy).2⟩, h3⟩

theorem card_sdiff_lt {V T : Finset α} {x : α} (hx : x ∈ V) (hxT : x ∈ T) :
    (V \ T).card < V.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hx)).2 hxT⟩

theorem q_pow_ge (k : ℕ) (hk : k ≤ 2) : q ^ 2 ≤ q ^ k := by
  obtain ⟨-, -, -, -, hq0, -, -, -, hqu, -⟩ := Cover.constants
  exact pow_le_pow_of_le_one hq0.le (by linarith) hk


theorem d1_caseA {V : Finset α} (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e ≠ (({a, b, c} : Finset α), (∅ : Finset α)) → a ∉ e.1 ∧ b ∉ e.1)
    (e0 : Clause α) (he0 : e0 ∈ F) (hne0 : e0 ≠ (({a, b, c} : Finset α), (∅ : Finset α)))
    (hce0 : c ∈ e0.1) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  have haV : a ∈ V := (hv _ h1).1 (by simp)
  have hbV : b ∈ V := (hv _ h1).1 (by simp)
  have hcV : c ∈ V := (hv _ h1).1 (by simp)
  have hsub : ({c} : Finset α) ⊆ V := by simpa using hcV
  let ρ0 := mkR V {c} ∅ hsub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  let ρ1 := mkR V ∅ {c} (Finset.empty_subset _) hsub (Finset.disjoint_empty_left _)
  have K := Cover.constants
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, -⟩ := Cover.constants
  have hc1 : c₁ = 1 / (2 - q) := K.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hβ : isoFactor = (1 + q) / 2 := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb1 : coverBudget 1 = c₁ := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hanti := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hab' : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  have key := Cover.restriction_cover_bound V F hv ![ρ0, ρ1] ![1, 1] ![isoFactor ^ 2, q * c₁]
    (by intro i; fin_cases i <;> simp) ?cov ?res
  · refine le_trans key ?_
    have hsum : (∑ i, ![(1:ℝ), 1] i * ![isoFactor ^ 2, q * c₁] i * (1 / 2 : ℝ) ^ (![ρ0, ρ1] i).pos.card *
        q ^ (![ρ0, ρ1] i).neg.card) = isoFactor ^ 2 / 2 + q ^ 2 * c₁ := by
      simp [Fin.sum_univ_two, ρ0, ρ1]; ring
    rw [hsum]
    have hpn : 0 < p ^ V.card := pow_pos hp0 _
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hpn.le) (by rw [one_mul])
    rw [hβ, hq2, hc1]
    have h2q : 0 < 2 - q := by linarith
    have e1 : (2 / 3 : ℝ) * (1 / (2 - q)) ≤ 0.5634 := by
      rw [mul_one_div, div_le_iff₀ h2q]; nlinarith
    have e2 : ((1 + q) / 2) ^ 2 / 2 ≤ 0.4126 := by nlinarith
    linarith
  case cov =>
    intro S hS
    have gnn : ∀ i, 0 ≤ ![(1:ℝ), 1] i * q ^ (S ∩ (![ρ0, ρ1] i).neg).card :=
      fun i => mul_nonneg (by fin_cases i <;> simp) (pow_nonneg hq0.le _)
    by_cases hc : c ∈ S
    · refine le_trans ?_ (cov_sub _ _ gnn {0} ?_)
      · simp [ρ0]
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        exact compat_strong F hv hm ρ0 rfl S hS (by simpa [ρ0] using hc) (by simp [ρ0])
    · refine le_trans ?_ (cov_sub _ _ gnn {1} ?_)
      · simp [ρ1, hc]
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        exact compat_strong F hv hm ρ1 rfl S hS (by simp [ρ1]) (by simpa [ρ1] using hc)
  case res =>
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      obtain ⟨hv0, hm0, hw0⟩ := restrict_valid_mono_width F hv hm hw ρ0 rfl
      have hiso : ∀ y ∈ restrictCNF F ρ0, Disjoint y.1 {a, b} := by
        intro y hy
        rcases restrict_cases F ρ0 y hy with ⟨x, hx, hd1, -, rfl⟩ | h
        · have hxne : x ≠ (({a, b, c} : Finset α), (∅ : Finset α)) := by
            rintro rfl; simp [ρ0] at hd1
          obtain ⟨hax, hbx⟩ := honly x hx hxne
          simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right,
            Finset.mem_sdiff]
          exact ⟨fun h => hax h.1, fun h => hbx h.1⟩
        · simp [ρ0] at h
      have hI : ({a, b} : Finset α) ⊆ V \ ρ0.support := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp [ρ0, haV, hac]
        · simp [ρ0, hbV, hbc]
      have hb : coverValue (transversals ((V \ ρ0.support) \ {a, b}) (restrictCNF F ρ0)) r q ≤
          1 * p ^ ((V \ ρ0.support) \ {a, b}).card := by
        have hlt : ((V \ ρ0.support) \ {a, b}).card < V.card :=
          lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
            (card_sdiff_lt hcV (by simp [ρ0]))
        have hv' : ValidCNF ((V \ ρ0.support) \ {a, b}) (restrictCNF F ρ0) :=
          valid_shrink hv0 (fun y hy => ⟨hiso y hy, by rw [hm0 y hy]; exact Finset.disjoint_empty_left _⟩)
        refine le_trans (hIH _ _ hlt hv' hm0 hw0) ?_
        exact mul_le_mul_of_nonneg_right (budget_le_one _) (pow_nonneg hp0.le _)
      have := Cover.iso_bound (V \ ρ0.support) {a, b} (restrictCNF F ρ0) hv0 hm0 hI hiso 1
        zero_le_one hb
      simpa [hab'] using this
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      obtain ⟨hv1, hm1, hw1⟩ := restrict_valid_mono_width F hv hm hw ρ1 rfl
      have hIH1 : CoverIH α (V \ ρ1.support).card :=
        ih_mono hIH (Finset.card_le_card Finset.sdiff_subset)
      have eab : ({a, b, c} : Finset α) \ ρ1.support = {a, b} := by
        ext y; simp [ρ1]; constructor
        · rintro ⟨h | h | h, hy⟩ <;> simp_all
        · rintro (h | h) <;> subst h <;> simp_all [eq_comm]
      have hmem : (({a, b} : Finset α), (∅ : Finset α)) ∈ restrictCNF F ρ1 := by
        have := mem_restrict F ρ1 _ h1 (by simp [ρ1]) (by simp [ρ1])
        simpa [eab] using this
      have hiso1 : ∀ y ∈ restrictCNF F ρ1, y ≠ (({a, b} : Finset α), (∅ : Finset α)) →
          a ∉ y.1 ∧ b ∉ y.1 := by
        intro y hy hyne
        rcases restrict_cases F ρ1 y hy with ⟨x, hx, -, -, rfl⟩ | h
        · by_cases hxe : x = (({a, b, c} : Finset α), (∅ : Finset α))
          · subst hxe; exact absurd (by simp [eab]) hyne
          · obtain ⟨hax, hbx⟩ := honly x hx hxe
            exact ⟨fun h => hax (Finset.mem_sdiff.mp h).1, fun h => hbx (Finset.mem_sdiff.mp h).1⟩
        · simp [ρ1] at h
      have htc : 2 ≤ twoClauseCount (restrictCNF F ρ1) := by
        have m2 := mem_restrict F ρ1 e0 he0 (by simp [ρ1]) (by rw [hm e0 he0]; simp)
        have hae : a ∉ e0.1 := (honly e0 he0 hne0).1
        have hw2 : (e0.1 \ ρ1.support).card = 2 := by
          have : e0.1 \ ρ1.support = e0.1.erase c := by
            ext y; simp [ρ1, and_comm]
          rw [this, Finset.card_erase_of_mem hce0, h3 e0 he0]
        have hcard : ({(({a, b} : Finset α), (∅ : Finset α)),
            (e0.1 \ ρ1.support, e0.2 \ ρ1.support)} : Finset (Clause α)).card = 2 := by
          apply Finset.card_pair
          intro h
          have := congrArg (fun z : Clause α => a ∈ z.1) h
          simp [hae] at this
        rw [← hcard]
        apply tc_ge
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact pair_width hab
          · unfold Clause.width; simp [hw2, hm e0 he0]
      have := Cover.case_iso_pair (V \ ρ1.support) (restrictCNF F ρ1) hv1 hm1 hw1 hIH1 a b hab
        hmem hiso1
      refine le_trans this ?_
      have hb : coverBudget (twoClauseCount (restrictCNF F ρ1) - 1) ≤ c₁ := by
        rw [← hb1]; exact hanti _ _ (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hq0.le)
        (pow_nonneg hp0.le _)

theorem d1_caseB {V : Finset α} (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e ≠ (({a, b, c} : Finset α), (∅ : Finset α)) →
      a ∉ e.1 ∧ b ∉ e.1 ∧ c ∉ e.1) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  have haV : a ∈ V := (hv _ h1).1 (by simp)
  have hbV : b ∈ V := (hv _ h1).1 (by simp)
  have hcV : c ∈ V := (hv _ h1).1 (by simp)
  have sa : ({a} : Finset α) ⊆ V := by simpa using haV
  have sb : ({b} : Finset α) ⊆ V := by simpa using hbV
  have sc : ({c} : Finset α) ⊆ V := by simpa using hcV
  have sab : ({a, b} : Finset α) ⊆ V := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have sac : ({a, c} : Finset α) ⊆ V := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have sbc : ({b, c} : Finset α) ⊆ V := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  let ρa := mkR V {a} {b, c} sa sbc (by simp [hab, hac])
  let ρb := mkR V {b} {a, c} sb sac (by simp [hab.symm, hbc])
  let ρc := mkR V {c} {a, b} sc sab (by simp [hac.symm, hbc.symm])
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, -⟩ := Cover.constants
  have key := Cover.restriction_cover_bound V F hv ![ρa, ρb, ρc] ![1, 1, 1] ![1, 1, 1]
    (by intro i; fin_cases i <;> simp) ?cov ?res
  · refine le_trans key (le_of_eq ?_)
    simp [Fin.sum_univ_three, ρa, ρb, ρc, Finset.card_pair hab, Finset.card_pair hac,
      Finset.card_pair hbc]
    rw [hq2]; ring
  case cov =>
    classical
    intro S hS
    have hcomp : ∀ i, (![ρa, ρb, ρc] i).pos ⊆ S →
        Compatible (transversals V F) (![ρa, ρb, ρc] i) S := by
      intro i hi
      apply compat_priv F hv hm _ (by fin_cases i <;> rfl) S hS hi
      intro cl hcl hd x hx _ hxn
      by_cases he : cl = (({a, b, c} : Finset α), (∅ : Finset α))
      · subst he; fin_cases i <;> simp [ρa, ρb, ρc] at hd
      · obtain ⟨h1', h2', h3'⟩ := honly cl hcl he
        fin_cases i <;> simp [ρa, ρb, ρc] at hxn <;> rcases hxn with rfl | rfl <;> contradiction
    have gnn : ∀ i, 0 ≤ ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρa, ρb, ρc] i).neg).card :=
      fun i => mul_nonneg (by fin_cases i <;> simp) (pow_nonneg hq0.le _)
    have hge : ∀ i, q ^ 2 ≤ ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρa, ρb, ρc] i).neg).card := by
      intro i
      have hle : (S ∩ (![ρa, ρb, ρc] i).neg).card ≤ 2 := by
        refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
        fin_cases i <;> simp [ρa, ρb, ρc, Finset.card_le_two]
      fin_cases i <;> simpa using q_pow_ge _ hle
    have two : ∀ i j : Fin 3, i ≠ j → (![ρa, ρb, ρc] i).pos ⊆ S → (![ρa, ρb, ρc] j).pos ⊆ S →
        1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (![ρa, ρb, ρc] i) S),
          ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρa, ρb, ρc] i).neg).card := by
      intro i j hij hi hj
      refine le_trans ?_ (cov_sub _ _ gnn {i, j} ?_)
      · rw [Finset.sum_pair hij]
        have := hge i; have := hge j; linarith
      · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hcomp _ hi
        · exact hcomp _ hj
    have one : ∀ i : Fin 3, (![ρa, ρb, ρc] i).pos ⊆ S → Disjoint S (![ρa, ρb, ρc] i).neg →
        1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (![ρa, ρb, ρc] i) S),
          ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρa, ρb, ρc] i).neg).card := by
      intro i hi hd
      refine le_trans ?_ (cov_sub _ _ gnn {i} ?_)
      · rw [Finset.sum_singleton, Finset.disjoint_iff_inter_eq_empty.mp hd]
        fin_cases i <;> simp
      · intro k hk; rw [Finset.mem_singleton] at hk; subst hk; exact hcomp _ hi
    obtain ⟨x, hx, hxS⟩ := trans_meets hm hS h1
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
    · exact two 0 1 (by decide) (by simpa [ρa] using ha) (by simpa [ρb] using hb)
    · exact two 0 1 (by decide) (by simpa [ρa] using ha) (by simpa [ρb] using hb)
    · exact two 0 2 (by decide) (by simpa [ρa] using ha) (by simpa [ρc] using hc)
    · exact one 0 (by simpa [ρa] using ha) (by simp [ρa, hb, hc])
    · exact two 1 2 (by decide) (by simpa [ρb] using hb) (by simpa [ρc] using hc)
    · exact one 1 (by simpa [ρb] using hb) (by simp [ρb, ha, hc])
    · exact one 2 (by simpa [ρc] using hc) (by simp [ρc, ha, hb])
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> contradiction
  case res =>
    intro i
    have h := res_le F hv hm hw hIH (![ρa, ρb, ρc] i) (by fin_cases i <;> rfl)
      (by fin_cases i <;> simp [ρa, ρb, ρc]) 0 (Nat.zero_le _)
    refine le_trans h ?_
    have : ![(1:ℝ), 1, 1] i = 1 := by fin_cases i <;> rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right (budget_le_one 0) (pow_nonneg hp0.le _)

end MajorityDepthThree.Exact.S1AAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.S1AAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) (a b c : α) (hdist : [a, b, c].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e ≠ (({a, b, c} : Finset α), (∅ : Finset α)) → a ∉ e.1 ∧ b ∉ e.1) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hab, hac⟩, hbc, -⟩ := hdist
  by_cases hex : ∃ e0 ∈ F, e0 ≠ (({a, b, c} : Finset α), (∅ : Finset α)) ∧ c ∈ e0.1
  · obtain ⟨e0, he0, hne, hce⟩ := hex
    exact d1_caseA F hv hm hw hIH h3 a b c hab hac hbc h1 honly e0 he0 hne hce
  · push Not at hex
    exact d1_caseB F hv hm hw hIH a b c hab hac hbc h1
      (fun e he hne => ⟨(honly e he hne).1, (honly e he hne).2, hex e he hne⟩)
