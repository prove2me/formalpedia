-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_S1_degree_one_both
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:47:11.778644+00:00
-- url     : https://prove2.me/submissions/459b615b-0c42-4016-b528-9d29418f5890

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_e3.hex_53.Thm_MajorityDepthThree_Exact_Cover_restrict_IH
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants

set_option autoImplicit false

namespace MajorityDepthThree.Exact.DOBAux

variable {α : Type} [DecidableEq α]

def mkR (V P N : Finset α) (E : CNF α)
    (h : P ⊆ V ∧ N ⊆ V ∧ Disjoint P N ∧ ValidCNF (V \ (P ∪ N)) E) : Restriction V :=
  ⟨P, N, h.1, h.2.1, h.2.2.1, E, h.2.2.2⟩

@[simp] lemma mkR_pos (V P N : Finset α) (E : CNF α) (h) : (mkR V P N E h).pos = P := rfl
@[simp] lemma mkR_neg (V P N : Finset α) (E : CNF α) (h) : (mkR V P N E h).neg = N := rfl
@[simp] lemma mkR_extra (V P N : Finset α) (E : CNF α) (h) : (mkR V P N E h).extra = E := rfl
@[simp] lemma mkR_support (V P N : Finset α) (E : CNF α) (h) :
    (mkR V P N E h).support = P ∪ N := rfl

lemma DOB_mem_restrict {V : Finset α} (F : CNF α) (ρ : Restriction V) (cl : Clause α)
    (hcl : cl ∈ F) (hd1 : Disjoint cl.1 ρ.pos) (hd2 : Disjoint cl.2 ρ.neg) (t : Clause α)
    (ht : (cl.1 \ ρ.support, cl.2 \ ρ.support) = t) : t ∈ restrictCNF F ρ := by
  classical
  unfold restrictCNF
  apply Finset.mem_union_left
  rw [Finset.mem_image]
  exact ⟨cl, Finset.mem_filter.mpr ⟨hcl, hd1, hd2⟩, ht⟩

lemma DOB_mem_restrict_extra {V : Finset α} (F : CNF α) (ρ : Restriction V) (t : Clause α)
    (ht : t ∈ ρ.extra) : t ∈ restrictCNF F ρ := by
  classical
  unfold restrictCNF
  exact Finset.mem_union_right _ ht

lemma DOB_two_le (G : CNF α) (E : Finset (Clause α)) (hE : E ⊆ G) (hw : ∀ c ∈ E, c.width = 2) :
    E.card ≤ twoClauseCount G := by
  classical
  unfold twoClauseCount
  apply Finset.card_le_card
  intro c hc
  exact Finset.mem_filter.mpr ⟨hE hc, hw c hc⟩

lemma DOB_qpow_nonneg (k : ℕ) : 0 ≤ q ^ k := by
  have := Cover.constants.2.2.2.2.1
  positivity

lemma DOB_res {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (ρ : Restriction V) (hne : ρ.support.Nonempty)
    (hem : Monotone ρ.extra) (hew : Width 3 ρ.extra) (k : ℕ)
    (hk : k ≤ twoClauseCount (restrictCNF F ρ)) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget k * p ^ (V \ ρ.support).card := by
  have h := Cover.restrict_IH V F hv hm hw hIH ρ hne hem hew
  have hc := Cover.constants
  have hanti := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : 0 < p := hc.2.2.2.2.2.1
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_right (hanti _ _ hk) (by positivity)


lemma DOB_holds3 (x y z : α) (S : Finset α) :
    Clause.Holds (({x, y, z} : Finset α), (∅ : Finset α)) S ↔ x ∈ S ∨ y ∈ S ∨ z ∈ S := by
  unfold Clause.Holds
  constructor
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with ⟨hwS, rfl | rfl | rfl⟩ <;> tauto
    · simp at hw
  · intro h
    left
    rcases h with h | h | h
    · exact ⟨x, by simp [h]⟩
    · exact ⟨y, by simp [h]⟩
    · exact ⟨z, by simp [h]⟩

lemma DOB_holds2 (x y : α) (S : Finset α) :
    Clause.Holds (({x, y} : Finset α), (∅ : Finset α)) S ↔ x ∈ S ∨ y ∈ S := by
  unfold Clause.Holds
  constructor
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with ⟨hwS, rfl | rfl⟩ <;> tauto
    · simp at hw
  · intro h
    left
    rcases h with h | h
    · exact ⟨x, by simp [h]⟩
    · exact ⟨y, by simp [h]⟩

lemma DOB_compat {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (a b c d e f g : α)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, d, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({c, f, g} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ x ∈ F, x ≠ (({a, b, c} : Finset α), (∅ : Finset α)) →
      x ≠ (({b, d, e} : Finset α), (∅ : Finset α)) →
      x ≠ (({c, f, g} : Finset α), (∅ : Finset α)) → a ∉ x.1 ∧ b ∉ x.1 ∧ c ∉ x.1)
    (ρ : Restriction V) (S : Finset α) (hS : S ∈ transversals V F) (hpos : ρ.pos ⊆ S)
    (hsupp : ∀ x ∈ S, x ∈ ρ.support → x = a ∨ x = b ∨ x = c)
    (k1 : Disjoint ({a, b, c} : Finset α) ρ.pos →
      ∃ x ∈ ({a, b, c} : Finset α), x ∈ S ∧ x ∉ ρ.support)
    (k2 : Disjoint ({b, d, e} : Finset α) ρ.pos →
      ∃ x ∈ ({b, d, e} : Finset α), x ∈ S ∧ x ∉ ρ.support)
    (k3 : Disjoint ({c, f, g} : Finset α) ρ.pos →
      ∃ x ∈ ({c, f, g} : Finset α), x ∈ S ∧ x ∉ ρ.support)
    (hext : ∀ cl ∈ ρ.extra, cl.Holds (S \ ρ.support)) :
    Compatible (transversals V F) ρ S := by
  classical
  apply Cover.compatible_of_hits V F hv hm ρ S hS hpos _ hext
  intro cl hcl hdisj
  by_cases e1 : cl = (({a, b, c} : Finset α), (∅ : Finset α))
  · subst e1; exact k1 hdisj
  by_cases e2 : cl = (({b, d, e} : Finset α), (∅ : Finset α))
  · subst e2; exact k2 hdisj
  by_cases e3 : cl = (({c, f, g} : Finset α), (∅ : Finset α))
  · subst e3; exact k3 hdisj
  obtain ⟨na, nb, nc⟩ := honly cl hcl e1 e2 e3
  have hH : cl.Holds S := by
    unfold transversals at hS
    exact (Finset.mem_filter.mp hS).2 cl hcl
  have hc2 : cl.2 = ∅ := hm cl hcl
  rcases hH with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [Finset.mem_inter] at hx
    refine ⟨x, hx.2, hx.1, fun hs => ?_⟩
    rcases hsupp x hx.1 hs with rfl | rfl | rfl
    · exact na hx.2
    · exact nb hx.2
    · exact nc hx.2
  · rw [hc2] at hx; simp at hx


lemma DOB_tc1 (G : CNF α) (t : Clause α) (ht : t ∈ G) (hw : t.width = 2) :
    1 ≤ twoClauseCount G := by
  have := DOB_two_le G {t} (by simpa using ht) (by simpa using hw)
  simpa using this

lemma DOB_tc2 (G : CNF α) (t1 t2 : Clause α) (ht1 : t1 ∈ G) (ht2 : t2 ∈ G)
    (hw1 : t1.width = 2) (hw2 : t2.width = 2) (hne : t1 ≠ t2) :
    2 ≤ twoClauseCount G := by
  have := DOB_two_le G {t1, t2} (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)
  rwa [Finset.card_pair hne] at this

lemma DOB_width2 (x y : α) (h : x ≠ y) :
    Clause.width ((({x, y} : Finset α), (∅ : Finset α)) : Clause α) = 2 := by
  simp [Clause.width, Finset.card_pair h]

set_option maxHeartbeats 1000000 in
lemma DOB_cov {α : Type} [DecidableEq α] (S : Finset α) (a b c d e f g : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t1 : a ∈ S ∨ b ∈ S ∨ c ∈ S) (t2 : b ∈ S ∨ d ∈ S ∨ e ∈ S) (t3 : c ∈ S ∨ f ∈ S ∨ g ∈ S) :
    1 ≤
    (if a ∈ S ∧ (d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S) then 1 * q ^ (S ∩ {b, c}).card else 0) +
      ((if b ∈ S ∧ (f ∈ S ∨ g ∈ S) then 1 * q ^ (S ∩ {a, c}).card else 0) +
        ((if c ∈ S ∧ (d ∈ S ∨ e ∈ S) then 1 * q ^ (S ∩ {a, b}).card else 0) +
          ((if a ∈ S ∧ b ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S) then (1 - q) * q ^ (S ∩ {c, d, e}).card else 0) +
            ((if a ∈ S ∧ c ∈ S ∧ ¬(f ∈ S ∨ g ∈ S) ∧ (d ∈ S ∨ e ∈ S) then (1 - q) * q ^ (S ∩ {b, f, g}).card else 0) +
              ((if b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ ¬(f ∈ S ∨ g ∈ S) then 1 * q ^ (S ∩ {a, d, e, f, g}).card else 0) +
                ((if b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S) then (1 - q) * q ^ (S ∩ {a, d, e}).card
                  else 0) +
                  ((if b ∈ S ∧ c ∈ S ∧ ¬(f ∈ S ∨ g ∈ S) ∧ (d ∈ S ∨ e ∈ S) then (1 - q) * q ^ (S ∩ {a, f, g}).card
                    else 0) +
                    ((if a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ ¬(f ∈ S ∨ g ∈ S) then
                        (1 - q) * q ^ (S ∩ {d, e, f, g}).card
                      else 0) +
                      ((if a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S) then
                          (1 - q) * (1 - q) * q ^ (S ∩ {d, e}).card
                        else 0) +
                        (if a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ¬(f ∈ S ∨ g ∈ S) ∧ (d ∈ S ∨ e ∈ S) then
                          (1 - q) * (1 - q) * q ^ (S ∩ {f, g}).card
                        else 0)))))))))) := by
  obtain ⟨hq2, -, -, -, hq0, -, -, hql, hqu, -⟩ := Cover.constants
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have hd0 : ∀ x : ℝ, 0 ≤ x → 1 ≤ 1 + x := fun x hx => by linarith
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    by_cases hI : (d ∈ S ∨ e ∈ S) <;> by_cases hJ : (f ∈ S ∨ g ∈ S)
  all_goals (try simp only [ha, hb, hc, hI, hJ, or_false, false_or, or_self] at t1 t2 t3)
  all_goals (try simp only [not_or] at hI)
  all_goals (try simp only [not_or] at hJ)
  all_goals (
       simp [ha, hb, hc, hI, hJ, Finset.inter_insert_of_mem, Finset.inter_insert_of_notMem,
          Finset.inter_singleton_of_mem, Finset.inter_singleton_of_notMem,
          Finset.card_insert_of_notMem, hab, hba, hac, hca, hbc, hcb] <;>
       nlinarith [hq2, hql, hqu])

end MajorityDepthThree.Exact.DOBAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.DOBAux

set_option maxHeartbeats 4000000 in
theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) (a b c d e f g : α) (hdist : [a, b, c, d, e, f, g].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, d, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({c, f, g} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ x ∈ F, x ≠ (({a, b, c} : Finset α), (∅ : Finset α)) →
      x ≠ (({b, d, e} : Finset α), (∅ : Finset α)) →
      x ≠ (({c, f, g} : Finset α), (∅ : Finset α)) → a ∉ x.1 ∧ b ∉ x.1 ∧ c ∉ x.1) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩, ⟨hcd, hce, hcf, hcg⟩,
    ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg, -⟩ := hdist
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hda : d ≠ a := Ne.symm had
  have hea : e ≠ a := Ne.symm hae
  have hfa : f ≠ a := Ne.symm haf
  have hga : g ≠ a := Ne.symm hag
  have hcb : c ≠ b := Ne.symm hbc
  have hdb : d ≠ b := Ne.symm hbd
  have heb : e ≠ b := Ne.symm hbe
  have hfb : f ≠ b := Ne.symm hbf
  have hgb : g ≠ b := Ne.symm hbg
  have hdc : d ≠ c := Ne.symm hcd
  have hec : e ≠ c := Ne.symm hce
  have hfc : f ≠ c := Ne.symm hcf
  have hgc : g ≠ c := Ne.symm hcg
  have hed : e ≠ d := Ne.symm hde
  have hfd : f ≠ d := Ne.symm hdf
  have hgd : g ≠ d := Ne.symm hdg
  have hfe : f ≠ e := Ne.symm hef
  have hge : g ≠ e := Ne.symm heg
  have hgf : g ≠ f := Ne.symm hfg
  have hV1 := (hv _ h1).1
  have hV2 := (hv _ h2).1
  have hV3 := (hv _ h3').1
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hV1 hV2 hV3
  obtain ⟨haV, hbV, hcV⟩ := hV1
  obtain ⟨-, hdV, heV⟩ := hV2
  obtain ⟨-, hfV, hgV⟩ := hV3
  have hval0 : ∀ W : Finset α, ValidCNF W (∅ : CNF α) := by
    intro W x hx; simp at hx
  have hvalfg : ∀ P N : Finset α, f ∉ P ∪ N → g ∉ P ∪ N →
      ValidCNF (V \ (P ∪ N)) {(({f, g} : Finset α), (∅ : Finset α))} := by
    intro P N hf hg x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨?_, Finset.empty_subset _, Finset.disjoint_empty_right _⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hfV, hf⟩
    · exact Finset.mem_sdiff.mpr ⟨hgV, hg⟩
  have hvalde : ∀ P N : Finset α, d ∉ P ∪ N → e ∉ P ∪ N →
      ValidCNF (V \ (P ∪ N)) {(({d, e} : Finset α), (∅ : Finset α))} := by
    intro P N hf hg x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨?_, Finset.empty_subset _, Finset.disjoint_empty_right _⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hdV, hf⟩
    · exact Finset.mem_sdiff.mpr ⟨heV, hg⟩
  let R1 := mkR V {a} {b, c} ∅ ⟨by simp [haV], by simp [Finset.insert_subset_iff, hbV, hcV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R2 := mkR V {b} {a, c} ∅ ⟨by simp [hbV], by simp [Finset.insert_subset_iff, haV, hcV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R3 := mkR V {c} {a, b} ∅ ⟨by simp [hcV], by simp [Finset.insert_subset_iff, haV, hbV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R4 := mkR V {a, b} {c, d, e} ∅ ⟨by simp [Finset.insert_subset_iff, haV, hbV],
    by simp [Finset.insert_subset_iff, hcV, hdV, heV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R5 := mkR V {a, c} {b, f, g} ∅ ⟨by simp [Finset.insert_subset_iff, haV, hcV],
    by simp [Finset.insert_subset_iff, hbV, hfV, hgV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R6 := mkR V {b, c} {a, d, e, f, g} ∅ ⟨by simp [Finset.insert_subset_iff, hbV, hcV],
    by simp [Finset.insert_subset_iff, haV, hdV, heV, hfV, hgV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R7 := mkR V {b, c} {a, d, e} {(({f, g} : Finset α), (∅ : Finset α))}
    ⟨by simp [Finset.insert_subset_iff, hbV, hcV],
    by simp [Finset.insert_subset_iff, haV, hdV, heV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption,
    hvalfg _ _ (by simp [(Ne.symm hbf), (Ne.symm hcf), (Ne.symm haf), (Ne.symm hdf), (Ne.symm hef)])
      (by simp [(Ne.symm hbg), (Ne.symm hcg), (Ne.symm hag), (Ne.symm hdg), (Ne.symm heg)])⟩
  let R8 := mkR V {b, c} {a, f, g} {(({d, e} : Finset α), (∅ : Finset α))}
    ⟨by simp [Finset.insert_subset_iff, hbV, hcV],
    by simp [Finset.insert_subset_iff, haV, hfV, hgV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption,
    hvalde _ _ (by simp [(Ne.symm hbd), (Ne.symm hcd), (Ne.symm had), hdf, hdg])
      (by simp [(Ne.symm hbe), (Ne.symm hce), (Ne.symm hae), hef, heg])⟩
  let R9 := mkR V {a, b, c} {d, e, f, g} ∅ ⟨by simp [Finset.insert_subset_iff, haV, hbV, hcV],
    by simp [Finset.insert_subset_iff, hdV, heV, hfV, hgV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption, hval0 _⟩
  let R10 := mkR V {a, b, c} {d, e} {(({f, g} : Finset α), (∅ : Finset α))}
    ⟨by simp [Finset.insert_subset_iff, haV, hbV, hcV],
    by simp [Finset.insert_subset_iff, hdV, heV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption,
    hvalfg _ _ (by simp [(Ne.symm hbf), (Ne.symm hcf), (Ne.symm haf), (Ne.symm hdf), (Ne.symm hef)])
      (by simp [(Ne.symm hbg), (Ne.symm hcg), (Ne.symm hag), (Ne.symm hdg), (Ne.symm heg)])⟩
  let R11 := mkR V {a, b, c} {f, g} {(({d, e} : Finset α), (∅ : Finset α))}
    ⟨by simp [Finset.insert_subset_iff, haV, hbV, hcV],
    by simp [Finset.insert_subset_iff, hfV, hgV],
    by simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption,
    hvalde _ _ (by simp [(Ne.symm hbd), (Ne.symm hcd), (Ne.symm had), hdf, hdg])
      (by simp [(Ne.symm hbe), (Ne.symm hce), (Ne.symm hae), hef, heg])⟩
  let ρ : Fin 11 → Restriction V := ![R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11]
  let δ : ℝ := 1 - q
  let coeff : Fin 11 → ℝ := ![1, 1, 1, δ, δ, 1, δ, δ, δ, δ * δ, δ * δ]
  let ω : Fin 11 → ℝ := ![coverBudget 2, coverBudget 1, coverBudget 1, coverBudget 1,
    coverBudget 1, coverBudget 0, coverBudget 1, coverBudget 1, coverBudget 0, coverBudget 1,
    coverBudget 1]
  have hem0 : Monotone (∅ : CNF α) := by intro x hx; simp at hx
  have hew0 : Width 3 (∅ : CNF α) := by intro x hx; simp at hx
  have hem1 : ∀ x y : α, Monotone {((({x, y} : Finset α), (∅ : Finset α)) : Clause α)} := by
    intro x y t ht; rw [Finset.mem_singleton] at ht; subst ht; rfl
  have hew1 : ∀ x y : α, Width 3 {((({x, y} : Finset α), (∅ : Finset α)) : Clause α)} := by
    intro x y t ht; rw [Finset.mem_singleton] at ht; subst ht
    simp only [Clause.width, Finset.card_empty, add_zero]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hde2 := DOB_width2 d e hde
  have hfg2 := DOB_width2 f g hfg
  have hres : ∀ i, coverValue (transversals (V \ (ρ i).support) (restrictCNF F (ρ i))) r q ≤
      ω i * p ^ (V \ (ρ i).support).card := by
    intro i
    fin_cases i
    · refine DOB_res F hv hm hw hIH _ ⟨a, by simp [ρ, R1]⟩ hem0 hew0 2 ?_
      refine DOB_tc2 _ _ _ (DOB_mem_restrict F _ _ h2 (by simp [ρ, R1, hab, hba, had, hda, hae, hea]) (by simp) _ ?_)
        (DOB_mem_restrict F _ _ h3' (by simp [ρ, R1, hac, hca, haf, hfa, hag, hga]) (by simp) _ ?_) hde2 hfg2 ?_
      · ext x <;> simp [ρ, R1] <;> aesop
      · ext x <;> simp [ρ, R1] <;> aesop
      · intro h; have := congrArg (fun t => d ∈ t.1) h; simp [hdf, hdg] at this
    · refine DOB_res F hv hm hw hIH _ ⟨b, by simp [ρ, R2]⟩ hem0 hew0 1 ?_
      refine DOB_tc1 _ _ (DOB_mem_restrict F _ _ h3' (by simp [ρ, R2, hab, hac, had, hae, haf, hag, hba, hbc, hbd, hbe, hbf, hbg, hca, hcb, hcd, hce, hcf, hcg, hda, hdb, hdc, hde, hdf, hdg, hea, heb, hec, hed, hef, heg, hfa, hfb, hfc, hfd, hfe, hfg, hga, hgb, hgc, hgd, hge, hgf]) (by simp) _ ?_) hfg2
      ext x <;> simp [ρ, R2] <;> aesop
    · refine DOB_res F hv hm hw hIH _ ⟨c, by simp [ρ, R3]⟩ hem0 hew0 1 ?_
      refine DOB_tc1 _ _ (DOB_mem_restrict F _ _ h2 (by simp [ρ, R3, hab, hac, had, hae, haf, hag, hba, hbc, hbd, hbe, hbf, hbg, hca, hcb, hcd, hce, hcf, hcg, hda, hdb, hdc, hde, hdf, hdg, hea, heb, hec, hed, hef, heg, hfa, hfb, hfc, hfd, hfe, hfg, hga, hgb, hgc, hgd, hge, hgf]) (by simp) _ ?_) hde2
      ext x <;> simp [ρ, R3] <;> aesop
    · refine DOB_res F hv hm hw hIH _ ⟨a, by simp [ρ, R4]⟩ hem0 hew0 1 ?_
      refine DOB_tc1 _ _ (DOB_mem_restrict F _ _ h3' (by simp [ρ, R4, hab, hac, had, hae, haf, hag, hba, hbc, hbd, hbe, hbf, hbg, hca, hcb, hcd, hce, hcf, hcg, hda, hdb, hdc, hde, hdf, hdg, hea, heb, hec, hed, hef, heg, hfa, hfb, hfc, hfd, hfe, hfg, hga, hgb, hgc, hgd, hge, hgf]) (by simp) _ ?_) hfg2
      ext x <;> simp [ρ, R4] <;> aesop
    · refine DOB_res F hv hm hw hIH _ ⟨a, by simp [ρ, R5]⟩ hem0 hew0 1 ?_
      refine DOB_tc1 _ _ (DOB_mem_restrict F _ _ h2 (by simp [ρ, R5, hab, hac, had, hae, haf, hag, hba, hbc, hbd, hbe, hbf, hbg, hca, hcb, hcd, hce, hcf, hcg, hda, hdb, hdc, hde, hdf, hdg, hea, heb, hec, hed, hef, heg, hfa, hfb, hfc, hfd, hfe, hfg, hga, hgb, hgc, hgd, hge, hgf]) (by simp) _ ?_) hde2
      ext x <;> simp [ρ, R5] <;> aesop
    · exact DOB_res F hv hm hw hIH _ ⟨b, by simp [ρ, R6]⟩ hem0 hew0 0 (Nat.zero_le _)
    · refine DOB_res F hv hm hw hIH _ ⟨b, by simp [ρ, R7]⟩ (hem1 f g) (hew1 f g) 1 ?_
      exact DOB_tc1 _ _ (DOB_mem_restrict_extra F _ _ (by simp [ρ, R7])) hfg2
    · refine DOB_res F hv hm hw hIH _ ⟨b, by simp [ρ, R8]⟩ (hem1 d e) (hew1 d e) 1 ?_
      exact DOB_tc1 _ _ (DOB_mem_restrict_extra F _ _ (by simp [ρ, R8])) hde2
    · exact DOB_res F hv hm hw hIH _ ⟨a, by simp [ρ, R9]⟩ hem0 hew0 0 (Nat.zero_le _)
    · refine DOB_res F hv hm hw hIH _ ⟨a, by simp [ρ, R10]⟩ (hem1 f g) (hew1 f g) 1 ?_
      exact DOB_tc1 _ _ (DOB_mem_restrict_extra F _ _ (by simp [ρ, R10])) hfg2
    · refine DOB_res F hv hm hw hIH _ ⟨a, by simp [ρ, R11]⟩ (hem1 d e) (hew1 d e) 1 ?_
      exact DOB_tc1 _ _ (DOB_mem_restrict_extra F _ _ (by simp [ρ, R11])) hde2
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, -, -, hc0, hc1, hc2, hc3, -, -, -, -, -, -, -,
    hbud, -, hb0, hb1, hb2, -⟩ := Cover.constants
  have hnum : (∑ i, coeff i * ω i * (1 / 2 : ℝ) ^ (ρ i).pos.card * q ^ (ρ i).neg.card) ≤ 1 := by
    simp [Fin.sum_univ_succ, ρ, coeff, ω, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11,
      Finset.card_insert_of_notMem, hab, hac, had, hae, haf, hag, hba, hbc, hbd, hbe, hbf, hbg, hca, hcb, hcd, hce, hcf, hcg, hda, hdb, hdc, hde, hdf, hdg, hea, heb, hec, hed, hef, heg, hfa, hfb, hfc, hfd, hfe, hfg, hga, hgb, hgc, hgd, hge, hgf, hb0, hb1, hb2]
    have q3 : q ^ 3 = 2 / 3 * q := by rw [pow_succ, hq2]
    have q4 : q ^ 4 = 4 / 9 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hq2]; norm_num
    have q5 : q ^ 5 = 4 / 9 * q := by rw [pow_succ, q4]
    rw [q3, q4, q5, hq2, hc2]
    have h2q : 0 < 2 - q := by linarith
    have ht : c₁ * (2 - q) = 1 := by rw [hc1]; field_simp
    have htU : c₁ ≤ 0.84496 := by
      rw [hc1, div_le_iff₀ h2q]; nlinarith
    have htL : 0 ≤ c₁ := by rw [hc1]; positivity
    simp only [δ]
    nlinarith [congrArg (fun x => c₁ * x) hq2, ht, htU, hqu, mul_le_mul htU htU htL (by norm_num)]
  have hcoeff : ∀ i, 0 ≤ coeff i := by
    intro i
    have hδ : 0 ≤ δ := by simp only [δ]; linarith
    fin_cases i <;> simp only [coeff] <;> simp <;> first | positivity | exact hδ | exact mul_nonneg hδ hδ
  have hcov : ∀ S ∈ transversals V F,
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (ρ i) S),
        coeff i * q ^ (S ∩ (ρ i).neg).card := by
    intro S hS
    have hH : ∀ cl ∈ F, cl.Holds S := by
      unfold transversals at hS
      exact (Finset.mem_filter.mp hS).2
    have t1 := (DOB_holds3 a b c S).1 (hH _ h1)
    have t2 := (DOB_holds3 b d e S).1 (hH _ h2)
    have t3 := (DOB_holds3 c f g S).1 (hH _ h3')
    let suff : Fin 11 → Prop := ![a ∈ S ∧ (d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S), b ∈ S ∧ (f ∈ S ∨ g ∈ S), c ∈ S ∧ (d ∈ S ∨ e ∈ S), a ∈ S ∧ b ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S), a ∈ S ∧ c ∈ S ∧ ¬(f ∈ S ∨ g ∈ S) ∧ (d ∈ S ∨ e ∈ S), b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ ¬(f ∈ S ∨ g ∈ S), b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S), b ∈ S ∧ c ∈ S ∧ ¬(f ∈ S ∨ g ∈ S) ∧ (d ∈ S ∨ e ∈ S), a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ ¬(f ∈ S ∨ g ∈ S), a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ¬(d ∈ S ∨ e ∈ S) ∧ (f ∈ S ∨ g ∈ S), a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ¬(f ∈ S ∨ g ∈ S) ∧ (d ∈ S ∨ e ∈ S)]
    have hc1 : a ∈ S → (d ∈ S ∨ e ∈ S) → (f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R1 S := by
      intro ha hI hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R1 S hS
      · intro x hx
        simp only [R1, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl <;> assumption
      · intro x hx hs
        simp only [R1, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl)|(rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show a ∈ _ by simp) (show a ∈ _ by simp [R1])
      · intro _
        rcases hI with hy | hy
        · exact ⟨d, by simp, hy, by simp only [R1, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · exact ⟨e, by simp, hy, by simp only [R1, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
      · intro _
        rcases hJ with hy | hy
        · exact ⟨f, by simp, hy, by simp only [R1, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · exact ⟨g, by simp, hy, by simp only [R1, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
      · intro cl hcl; simp [R1] at hcl
    have hc2 : b ∈ S → (f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R2 S := by
      intro hb hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R2 S hS
      · intro x hx
        simp only [R2, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl <;> assumption
      · intro x hx hs
        simp only [R2, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl)|(rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R2])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R2])
      · intro _
        rcases hJ with hy | hy
        · exact ⟨f, by simp, hy, by simp only [R2, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · exact ⟨g, by simp, hy, by simp only [R2, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
      · intro cl hcl; simp [R2] at hcl
    have hc3 : c ∈ S → (d ∈ S ∨ e ∈ S) → Compatible (transversals V F) R3 S := by
      intro hc hI
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R3 S hS
      · intro x hx
        simp only [R3, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl <;> assumption
      · intro x hx hs
        simp only [R3, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl)|(rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R3])
      · intro _
        rcases hI with hy | hy
        · exact ⟨d, by simp, hy, by simp only [R3, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · exact ⟨e, by simp, hy, by simp only [R3, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R3])
      · intro cl hcl; simp [R3] at hcl
    have hc4 : a ∈ S → b ∈ S → ¬(d ∈ S ∨ e ∈ S) → (f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R4 S := by
      intro ha hb hI hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R4 S hS
      · intro x hx
        simp only [R4, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R4, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl)|(rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show a ∈ _ by simp) (show a ∈ _ by simp [R4])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R4])
      · intro _
        rcases hJ with hy | hy
        · exact ⟨f, by simp, hy, by simp only [R4, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · exact ⟨g, by simp, hy, by simp only [R4, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
      · intro cl hcl; simp [R4] at hcl
    have hc5 : a ∈ S → c ∈ S → ¬(f ∈ S ∨ g ∈ S) → (d ∈ S ∨ e ∈ S) → Compatible (transversals V F) R5 S := by
      intro ha hc hJ hI
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R5 S hS
      · intro x hx
        simp only [R5, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R5, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl)|(rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show a ∈ _ by simp) (show a ∈ _ by simp [R5])
      · intro _
        rcases hI with hy | hy
        · exact ⟨d, by simp, hy, by simp only [R5, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · exact ⟨e, by simp, hy, by simp only [R5, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R5])
      · intro cl hcl; simp [R5] at hcl
    have hc6 : b ∈ S → c ∈ S → ¬(d ∈ S ∨ e ∈ S) → ¬(f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R6 S := by
      intro hb hc hI hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R6 S hS
      · intro x hx
        simp only [R6, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R6, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl)|(rfl|rfl|rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R6])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R6])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R6])
      · intro cl hcl; simp [R6] at hcl
    have hc7 : b ∈ S → c ∈ S → ¬(d ∈ S ∨ e ∈ S) → (f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R7 S := by
      intro hb hc hI hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R7 S hS
      · intro x hx
        simp only [R7, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R7, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl)|(rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R7])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R7])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R7])
      · intro cl hcl
        simp only [R7, mkR_extra, Finset.mem_singleton] at hcl
        subst hcl
        rw [DOB_holds2]
        rcases hJ with hy | hy
        · left; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R7, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · right; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R7, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
    have hc8 : b ∈ S → c ∈ S → ¬(f ∈ S ∨ g ∈ S) → (d ∈ S ∨ e ∈ S) → Compatible (transversals V F) R8 S := by
      intro hb hc hJ hI
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R8 S hS
      · intro x hx
        simp only [R8, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R8, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl)|(rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R8])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R8])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R8])
      · intro cl hcl
        simp only [R8, mkR_extra, Finset.mem_singleton] at hcl
        subst hcl
        rw [DOB_holds2]
        rcases hI with hy | hy
        · left; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R8, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · right; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R8, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
    have hc9 : a ∈ S → b ∈ S → c ∈ S → ¬(d ∈ S ∨ e ∈ S) → ¬(f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R9 S := by
      intro ha hb hc hI hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R9 S hS
      · intro x hx
        simp only [R9, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R9, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show a ∈ _ by simp) (show a ∈ _ by simp [R9])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R9])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R9])
      · intro cl hcl; simp [R9] at hcl
    have hc10 : a ∈ S → b ∈ S → c ∈ S → ¬(d ∈ S ∨ e ∈ S) → (f ∈ S ∨ g ∈ S) → Compatible (transversals V F) R10 S := by
      intro ha hb hc hI hJ
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R10 S hS
      · intro x hx
        simp only [R10, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R10, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl|rfl)|(rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show a ∈ _ by simp) (show a ∈ _ by simp [R10])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R10])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R10])
      · intro cl hcl
        simp only [R10, mkR_extra, Finset.mem_singleton] at hcl
        subst hcl
        rw [DOB_holds2]
        rcases hJ with hy | hy
        · left; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R10, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · right; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R10, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
    have hc11 : a ∈ S → b ∈ S → c ∈ S → ¬(f ∈ S ∨ g ∈ S) → (d ∈ S ∨ e ∈ S) → Compatible (transversals V F) R11 S := by
      intro ha hb hc hJ hI
      apply DOB_compat F hv hm a b c d e f g h1 h2 h3' honly R11 S hS
      · intro x hx
        simp only [R11, mkR_pos, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      · intro x hx hs
        simp only [R11, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with (rfl|rfl|rfl)|(rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd (Or.inl hx) hI | exact absurd (Or.inr hx) hI | exact absurd (Or.inl hx) hJ | exact absurd (Or.inr hx) hJ
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show a ∈ _ by simp) (show a ∈ _ by simp [R11])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show b ∈ _ by simp) (show b ∈ _ by simp [R11])
      · intro hdisj; exfalso
        exact Finset.disjoint_left.mp hdisj (show c ∈ _ by simp) (show c ∈ _ by simp [R11])
      · intro cl hcl
        simp only [R11, mkR_extra, Finset.mem_singleton] at hcl
        subst hcl
        rw [DOB_holds2]
        rcases hI with hy | hy
        · left; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R11, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
        · right; exact Finset.mem_sdiff.mpr ⟨hy, by simp only [R11, mkR_support, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]; and_intros <;> assumption⟩
    have hsuff : ∀ i, suff i → Compatible (transversals V F) (ρ i) S := by
      intro i hi
      fin_cases i
      · exact hc1 hi.1 hi.2.1 hi.2.2
      · exact hc2 hi.1 hi.2
      · exact hc3 hi.1 hi.2
      · exact hc4 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      · exact hc5 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      · exact hc6 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      · exact hc7 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      · exact hc8 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      · exact hc9 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
      · exact hc10 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
      · exact hc11 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
    have hle : (∑ i, if suff i then coeff i * q ^ (S ∩ (ρ i).neg).card else 0) ≤
        ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (ρ i) S),
          coeff i * q ^ (S ∩ (ρ i).neg).card := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hsuff i hi
      · intro i _ _
        exact mul_nonneg (hcoeff i) (DOB_qpow_nonneg _)
    refine le_trans ?_ hle
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, suff, ρ, coeff, Matrix.cons_val_zero,
      Matrix.cons_val_succ, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, mkR_neg, add_zero]
    have hδ : δ = 1 - q := rfl
    rw [hδ]
    convert DOB_cov S a b c d e f g hab hac hbc t1 t2 t3 using 0
    exact iff_of_eq (by congr)
  have key := Cover.restriction_cover_bound V F hv ρ coeff ω hcoeff hcov hres
  calc coverValue (transversals V F) r q
      ≤ (∑ i, coeff i * ω i * (1 / 2 : ℝ) ^ (ρ i).pos.card * q ^ (ρ i).neg.card) * p ^ V.card :=
        key
    _ ≤ 1 * p ^ V.card := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = p ^ V.card := one_mul _


