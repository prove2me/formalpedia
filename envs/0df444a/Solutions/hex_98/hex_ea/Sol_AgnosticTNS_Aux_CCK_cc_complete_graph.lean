-- Prove2me | solution 1 for AgnosticTNS.Aux.CCK.cc_complete_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:54:25.296881+00:00
-- url     : https://prove2.me/submissions/1a7289db-6160-4bdb-95dc-07fd64a520db

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS AgnosticTNS.Supplement
namespace AgnosticTNS.Aux.CCKpf

variable {n : ℕ}

def mergeP (P : Finset (Finset (Fin n))) (s : Finset (Fin n) × Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert (s.1 ∪ s.2) ((P.erase s.1).erase s.2)

lemma contrParts_take_succ (steps : List (Finset (Fin n) × Finset (Fin n))) (k : ℕ)
    (hk : k < steps.length) :
    contrParts (steps.take (k+1)) = mergeP (contrParts (steps.take k)) steps[k] := by
  unfold contrParts
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

structure IsPart (P : Finset (Finset (Fin n))) : Prop where
  ne : ∀ X ∈ P, X.Nonempty
  disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  cover : ∀ v, ∃ X ∈ P, v ∈ X

lemma isPart_init : IsPart (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX; simp only [Finset.mem_image] at hX; obtain ⟨v, _, rfl⟩ := hX; simp
  · intro X hX Y hY hXY
    simp only [Finset.mem_image] at hX hY
    obtain ⟨v, _, rfl⟩ := hX; obtain ⟨w, _, rfl⟩ := hY
    simp only [Finset.disjoint_singleton]
    intro h; exact hXY (by rw [h])
  · intro v; exact ⟨{v}, by simp, by simp⟩

lemma card_init : (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))).card = n := by
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp

lemma eq_of_mem_inter {P : Finset (Finset (Fin n))} (hP : IsPart P) {X Y : Finset (Fin n)}
    (hX : X ∈ P) (hY : Y ∈ P) (h : (X ∩ Y).Nonempty) : X = Y := by
  by_contra hne
  have := hP.disj X hX Y hY hne
  rw [Finset.disjoint_iff_inter_eq_empty] at this
  rw [this] at h; simp at h

lemma isPart_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : IsPart (mergeP P (A, B)) := by
  unfold mergeP
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · exact (hP.ne A hA).mono Finset.subset_union_left
    · exact hP.ne X hX
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
    have key : ∀ Z, Z ≠ B → Z ≠ A → Z ∈ P → Disjoint (A ∪ B) Z := by
      intro Z h1 h2 hZ
      rw [Finset.disjoint_union_left]
      exact ⟨hP.disj A hA Z hZ (Ne.symm h2), hP.disj B hB Z hZ (Ne.symm h1)⟩
    rcases hX with rfl | ⟨hX1, hX2, hX⟩ <;> rcases hY with rfl | ⟨hY1, hY2, hY⟩
    · exact absurd rfl hXY
    · exact key Y hY1 hY2 hY
    · exact (key X hX1 hX2 hX).symm
    · exact hP.disj X hX Y hY hXY
  · intro v
    obtain ⟨X, hX, hv⟩ := hP.cover v
    by_cases h1 : X = A
    · subst h1; exact ⟨X ∪ B, by simp, Finset.mem_union_left _ hv⟩
    by_cases h2 : X = B
    · subst h2; exact ⟨A ∪ X, by simp, Finset.mem_union_right _ hv⟩
    exact ⟨X, by simp [h1, h2, hX], hv⟩

lemma card_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : (mergeP P (A, B)).card + 1 = P.card := by
  unfold mergeP
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    simp only [Finset.mem_erase] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := eq_of_mem_inter hP h3 hA (by
      obtain ⟨a, ha⟩ := hP.ne A hA
      exact ⟨a, Finset.mem_inter.2 ⟨Finset.mem_union_left _ ha, ha⟩⟩)
    have hBsub : B ⊆ A := this ▸ Finset.subset_union_right
    obtain ⟨b, hb⟩ := hP.ne B hB
    exact hAB (eq_of_mem_inter hP hA hB ⟨b, Finset.mem_inter.2 ⟨hBsub hb, hb⟩⟩)
  rw [Finset.card_insert_of_notMem hnot]
  have hBA : B ∈ P.erase A := Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩
  rw [Finset.card_erase_of_mem hBA, Finset.card_erase_of_mem hA]
  have : 2 ≤ P.card := by
    have : ({A, B} : Finset _) ⊆ P := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hAB] at this; exact this
  omega

/-- one-step coarsening -/
lemma coarse_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) {X Y : Finset (Fin n)} (hX : X ∈ mergeP P (A, B)) (hY : Y ∈ P)
    (h : (X ∩ Y).Nonempty) : Y ⊆ X := by
  unfold mergeP at hX
  simp only [Finset.mem_insert, Finset.mem_erase] at hX
  rcases hX with rfl | ⟨_, _, hX⟩
  · obtain ⟨v, hv⟩ := h
    rw [Finset.mem_inter, Finset.mem_union] at hv
    rcases hv with ⟨hvA | hvB, hvY⟩
    · rw [← eq_of_mem_inter hP hA hY ⟨v, Finset.mem_inter.2 ⟨hvA, hvY⟩⟩]
      exact Finset.subset_union_left
    · rw [← eq_of_mem_inter hP hB hY ⟨v, Finset.mem_inter.2 ⟨hvB, hvY⟩⟩]
      exact Finset.subset_union_right
  · rw [eq_of_mem_inter hP hX hY h]


section Seq
variable (steps : List (Finset (Fin n) × Finset (Fin n)))

def PP (k : ℕ) : Finset (Finset (Fin n)) := contrParts (steps.take k)
def sA (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).1
def sB (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).2
def sS (k : ℕ) : Finset (Fin n) := sA steps k ∪ sB steps k

def Valid : Prop := ∀ (k : ℕ) (hk : k < steps.length),
  steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
    steps[k].1 ≠ steps[k].2

variable {steps}

lemma getD_eq {k : ℕ} (hk : k < steps.length) : steps.getD k (∅, ∅) = steps[k] :=
  List.getD_eq_getElem _ _ hk

lemma PP_succ {k : ℕ} (hk : k < steps.length) :
    PP steps (k+1) = mergeP (PP steps k) (sA steps k, sB steps k) := by
  unfold PP sA sB; rw [contrParts_take_succ _ _ hk, getD_eq hk]

lemma valid_k (hv : Valid steps) {k : ℕ} (hk : k < steps.length) :
    sA steps k ∈ PP steps k ∧ sB steps k ∈ PP steps k ∧ sA steps k ≠ sB steps k := by
  unfold sA sB PP; rw [getD_eq hk]; exact hv k hk

lemma PP_zero : PP steps 0 = Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)) := by
  simp [PP, contrParts]

theorem inv (hv : Valid steps) : ∀ k ≤ steps.length, IsPart (PP steps k) ∧ (PP steps k).card + k = n := by
  intro k
  induction k with
  | zero => intro _; rw [PP_zero]; exact ⟨isPart_init, by rw [card_init, Nat.add_zero]⟩
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    obtain ⟨hP, hc⟩ := ih (by omega)
    obtain ⟨hA, hB, hAB⟩ := valid_k hv hk'
    rw [PP_succ hk']
    refine ⟨isPart_merge hP hA hB hAB, ?_⟩
    have := card_merge hP hA hB hAB; omega

lemma coarse (hv : Valid steps) {j : ℕ} : ∀ (t : ℕ), j + t ≤ steps.length →
    ∀ {X Y : Finset (Fin n)}, X ∈ PP steps (j + t) → Y ∈ PP steps j → (X ∩ Y).Nonempty → Y ⊆ X := by
  intro t
  induction t with
  | zero =>
    intro hk X Y hX hY h
    rw [eq_of_mem_inter (inv hv j (by omega)).1 hX hY h]
  | succ t ih =>
    intro hk X Y hX hY h
    have hk' : j + t < steps.length := by omega
    obtain ⟨v, hv'⟩ := h
    rw [Finset.mem_inter] at hv'
    obtain ⟨Z, hZ, hvZ⟩ := (inv hv (j+t) (by omega)).1.cover v
    have h1 := ih (by omega) hZ hY ⟨v, Finset.mem_inter.2 ⟨hvZ, hv'.2⟩⟩
    obtain ⟨hA, hB, _⟩ := valid_k hv hk'
    rw [show j + (t+1) = (j+t) + 1 by omega, PP_succ hk'] at hX
    have h2 := coarse_merge (inv hv (j+t) (by omega)).1 hA hB hX hZ ⟨v, Finset.mem_inter.2 ⟨hv'.1, hvZ⟩⟩
    exact h1.trans h2

lemma coarse' (hv : Valid steps) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps.length)
    {X Y : Finset (Fin n)} (hX : X ∈ PP steps k) (hY : Y ∈ PP steps j) (h : (X ∩ Y).Nonempty) :
    Y ⊆ X := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact coarse hv t hk hX hY h

lemma sS_mem (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : sS steps k ∈ PP steps (k+1) := by
  rw [PP_succ hk]; simp [mergeP, sS]

lemma sS_card (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : 2 ≤ (sS steps k).card := by
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  unfold sS
  rw [Finset.card_union_of_disjoint (hP.disj _ hA _ hB hAB)]
  have := (hP.ne _ hA).card_pos; have := (hP.ne _ hB).card_pos; omega

lemma origin (hv : Valid steps) : ∀ k ≤ steps.length, ∀ X ∈ PP steps k,
    X.card = 1 ∨ ∃ j < k, sS steps j = X := by
  intro k
  induction k with
  | zero =>
    intro _ X hX; rw [PP_zero] at hX; simp only [Finset.mem_image] at hX
    obtain ⟨v, _, rfl⟩ := hX; left; simp
  | succ k ih =>
    intro hk X hX
    have hk' : k < steps.length := by omega
    rw [PP_succ hk'] at hX
    unfold mergeP at hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · right; exact ⟨k, by omega, rfl⟩
    · rcases ih (by omega) X hX with h | ⟨j, hj, h⟩
      · left; exact h
      · right; exact ⟨j, by omega, h⟩

lemma inj (hv : Valid steps) {j k : ℕ} (hjk : j < k) (hk : k < steps.length) :
    sS steps j ≠ sS steps k := by
  intro h
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  have hSj := sS_mem hv (show j < steps.length by omega)
  obtain ⟨a, ha⟩ := hP.ne _ hA
  have haj : a ∈ sS steps j := h ▸ Finset.mem_union_left _ ha
  have h1 : sS steps j ⊆ sA steps k :=
    coarse' hv (show j + 1 ≤ k by omega) (by omega) hA hSj ⟨a, Finset.mem_inter.2 ⟨ha, haj⟩⟩
  obtain ⟨b, hb⟩ := hP.ne _ hB
  have hbA : b ∈ sA steps k := h1 (h ▸ Finset.mem_union_right _ hb)
  exact Finset.disjoint_left.1 (hP.disj _ hA _ hB hAB) hbA hb

lemma not_singleton_later (hv : Valid steps) {i j : ℕ} (hij : i < j) (hj : j < steps.length)
    {v : Fin n} (hv1 : v ∈ sS steps i) : sA steps j ≠ {v} ∧ sB steps j ≠ {v} := by
  obtain ⟨hA, hB, _⟩ := valid_k hv hj
  have hSi := sS_mem hv (show i < steps.length by omega)
  have hc := sS_card hv (show i < steps.length by omega)
  constructor
  · intro h
    have := coarse' hv (show i + 1 ≤ j by omega) (by omega) hA hSi
      ⟨v, Finset.mem_inter.2 ⟨by rw [h]; simp, hv1⟩⟩
    rw [h] at this; have := Finset.card_le_card this; simp at this; omega
  · intro h
    have := coarse' hv (show i + 1 ≤ j by omega) (by omega) hB hSi
      ⟨v, Finset.mem_inter.2 ⟨by rw [h]; simp, hv1⟩⟩
    rw [h] at this; have := Finset.card_le_card this; simp at this; omega

lemma consumer_lt (hv : Valid steps) {j i i' : ℕ} (hji : j < i) (hii' : i < i')
    (hi' : i' < steps.length) (h1 : sS steps j = sA steps i ∨ sS steps j = sB steps i)
    (h2 : sS steps j = sA steps i' ∨ sS steps j = sB steps i') : False := by
  obtain ⟨hA, hB, _⟩ := valid_k hv hi'
  have hmem : sS steps j ∈ PP steps i' := by rcases h2 with h | h <;> rw [h] <;> assumption
  have hSi := sS_mem hv (show i < steps.length by omega)
  have hsub : sS steps j ⊆ sS steps i := by
    rcases h1 with h | h <;> rw [h] <;> simp [sS]
  have hc := sS_card hv (show j < steps.length by omega)
  obtain ⟨a, ha⟩ : (sS steps j).Nonempty := Finset.card_pos.1 (by omega)
  have := coarse' hv (show i + 1 ≤ i' by omega) (by omega) hmem hSi
    ⟨a, Finset.mem_inter.2 ⟨ha, hsub ha⟩⟩
  exact inj hv hji (by omega) (Finset.Subset.antisymm hsub this)

lemma consumer_exists (hv : Valid steps) {j : ℕ} (hj : j < steps.length)
    (hnot : sS steps j ∉ PP steps steps.length) :
    ∃ i, j < i ∧ i < steps.length ∧ (sS steps j = sA steps i ∨ sS steps j = sB steps i) := by
  classical
  have hex : ∃ t, sS steps j ∉ PP steps (j + 1 + t) := ⟨steps.length - (j+1), by
    rw [show j + 1 + (steps.length - (j+1)) = steps.length by omega]; exact hnot⟩
  set m := Nat.find hex with hm
  have hspec : sS steps j ∉ PP steps (j + 1 + m) := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hspec; exact hspec (sS_mem hv hj)
  have hmin : sS steps j ∈ PP steps (j + 1 + (m - 1)) := by
    have := Nat.find_min hex (show m - 1 < m by omega); simpa using this
  have hle : m ≤ steps.length - (j+1) := Nat.find_min' hex (by
    rw [show j + 1 + (steps.length - (j+1)) = steps.length by omega]; exact hnot)
  refine ⟨j + m, by omega, by omega, ?_⟩
  rw [show j + 1 + (m - 1) = j + m by omega] at hmin
  rw [show j + 1 + m = (j + m) + 1 by omega, PP_succ (show j + m < steps.length by omega)] at hspec
  by_contra hc
  push Not at hc
  apply hspec
  unfold mergeP
  simp only [Finset.mem_insert, Finset.mem_erase]
  right; exact ⟨hc.2, hc.1, hmin⟩

end Seq
lemma le_foldr_max : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max l x hx).trans (le_max_right _ _)

end AgnosticTNS.Aux.CCKpf

namespace AgnosticTNS.Aux.CCKpf
open AgnosticTNS AgnosticTNS.Supplement

def VS {n : ℕ} (G : SimpleGraph (Fin n)) (steps : List (Finset (Fin n) × Finset (Fin n))) : Prop :=
  ∀ (k : ℕ) (hk : k < steps.length),
      steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
      steps[k].1 ≠ steps[k].2 ∧ ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, G.Adj u v

lemma VS_valid {n : ℕ} {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (h : VS G steps) : Valid steps :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.1, (h k hk).2.2.1⟩

lemma final_parts {n : ℕ} {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (h : VS G steps) : IsPart (contrParts steps) ∧ (contrParts steps).card + steps.length = n := by
  have hI := inv (VS_valid h) steps.length le_rfl
  have hP : PP steps steps.length = contrParts steps := by simp [PP]
  rwa [hP] at hI

lemma exists_VS {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    ∀ k, k + 1 ≤ n → ∃ steps : List (Finset (Fin n) × Finset (Fin n)), steps.length = k ∧ VS G steps := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, fun k hk => absurd hk (by simp)⟩
  | succ k ih =>
    intro hk
    obtain ⟨steps, hlen, hvs⟩ := ih (by omega)
    have hI := final_parts hvs
    have hc : 1 < (contrParts steps).card := by have := hI.2; omega
    obtain ⟨X, hX⟩ := Finset.card_pos.1 (by omega : 0 < (contrParts steps).card)
    obtain ⟨Y, hY, hYX⟩ := Finset.exists_mem_ne hc X
    obtain ⟨u, hu⟩ := hI.1.ne X hX
    obtain ⟨v, hv'⟩ := hI.1.ne Y hY
    have hvX : v ∉ X := fun h => Finset.disjoint_left.1 (hI.1.disj Y hY X hX hYX) hv' h
    obtain ⟨p⟩ := hG.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑X : Set (Fin n))
      (by simpa using hu) (by simpa using hvX)
    obtain ⟨Z, hZ, hbZ⟩ := hI.1.cover d.toProd.2
    have hZX : X ≠ Z := by
      rintro rfl; exact hd2 (by simpa using hbZ)
    refine ⟨steps ++ [(X, Z)], by simp [hlen], ?_⟩
    intro k' hk'
    simp only [List.length_append, List.length_singleton] at hk'
    rcases Nat.lt_or_ge k' steps.length with h | h
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact hvs k' h
    · have he : k' = steps.length := by omega
      subst he
      rw [List.getElem_concat_length rfl, List.take_append_of_le_length le_rfl, List.take_length]
      exact ⟨hX, hZ, hZX, d.toProd.1, by simpa using hd1, d.toProd.2, hbZ, d.adj⟩

lemma exists_cs {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 1 ≤ n) :
    ∃ steps, IsContractionSeq G steps := by
  obtain ⟨steps, hlen, hvs⟩ := exists_VS hG (n - 1) (by omega)
  refine ⟨steps, hvs, ?_⟩
  have hI := final_parts hvs
  have h1 : (contrParts steps).card = 1 := by have := hI.2; omega
  intro S hS u _ v _
  obtain ⟨X, hX, hvX⟩ := hI.1.cover v
  obtain ⟨W, hW⟩ := Finset.card_eq_one.1 h1
  rw [hW, Finset.mem_singleton] at hS hX
  rw [hS, ← hX]; exact hvX

end AgnosticTNS.Aux.CCKpf

namespace AgnosticTNS.Aux.CCKpf
open AgnosticTNS AgnosticTNS.Supplement

/-- In `K_n` the cut of `S` has exactly `|S| (n - |S|)` edges (cf. Eq. (5.36)). -/
lemma card_cut_top {n : ℕ} (S : Finset (Fin n)) :
    (cut (⊤ : SimpleGraph (Fin n)) S).card = S.card * (n - S.card) := by
  classical
  have hc : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_product]
  apply le_antisymm
  · rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (s := S ×ˢ (Finset.univ \ S)) (f := fun p => s(p.1, p.2)))
    intro e he
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at he
    obtain ⟨e', he', rfl⟩ := he
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨u, hu, v, hv, h⟩ := he'
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨(u, v), ⟨hu, hv⟩, h.symm⟩
  · rw [← Finset.card_attach (s := S ×ˢ (Finset.univ \ S))]
    refine Finset.card_le_card_of_injOn
      (fun p : {p // p ∈ S ×ˢ (Finset.univ \ S)} =>
        (⟨s(p.1.1, p.1.2), by
          have hp := p.2
          simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
          rintro he; exact hp.2 (he ▸ hp.1)⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet)) ?_ ?_
    · intro p _
      have hp := p.2
      simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, cut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.1.1, hp.1, p.1.2, hp.2, rfl⟩
    · intro p _ q _ hpq
      have hp := p.2
      have hq := q.2
      simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp hq
      simp only [Subtype.mk.injEq] at hpq
      apply Subtype.ext
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp.1) hq.2

lemma foldr_max_le : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _, _ => by simp
  | a :: l, B, h => by
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (foldr_max_le l B (fun x hx => h x (by simp [hx])))

lemma four_mul_le (n s : ℕ) (hs : s ≤ n) : 4 * (s * (n - s)) ≤ n ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  nlinarith [sq_nonneg ((s : ℤ) - t)]

lemma top_connected {n : ℕ} (hn : 1 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact SimpleGraph.connected_top

lemma complexity_le {n : ℕ} (steps : List (Finset (Fin n) × Finset (Fin n))) :
    contrComplexity (⊤ : SimpleGraph (Fin n)) steps ≤ n ^ 2 / 4 := by
  unfold contrComplexity
  apply foldr_max_le
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨s, -, rfl⟩ := hx
  rw [card_cut_top, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  exact four_mul_le n _ (by simpa using Finset.card_le_univ (s.1 ∪ s.2))

lemma complexity_ge {n : ℕ} (hn : 4 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hcs : IsContractionSeq (⊤ : SimpleGraph (Fin n)) steps) :
    ((n + 2) / 3) ^ 2 ≤ contrComplexity (⊤ : SimpleGraph (Fin n)) steps := by
  classical
  set m := (n + 2) / 3 with hm
  have hm2 : 2 ≤ m := by omega
  have hvs : VS ⊤ steps := hcs.1
  have hv : Valid steps := VS_valid hvs
  have hI := final_parts hvs
  -- the final partition contains `univ`
  obtain ⟨X, hX, hx0⟩ := hI.1.cover ⟨0, by omega⟩
  have hXuniv : X = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    exact hcs.2 X hX _ hx0 v ((top_connected (by omega)).preconnected _ v)
  have hPP : PP steps steps.length = contrParts steps := by simp [PP]
  have hex : ∃ j, j < steps.length ∧ m ≤ (sS steps j).card := by
    rcases origin hv steps.length le_rfl X (hPP ▸ hX) with h | ⟨j, hj, h⟩
    · rw [hXuniv, Finset.card_univ, Fintype.card_fin] at h; omega
    · refine ⟨j, hj, ?_⟩
      rw [h, hXuniv, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j0, ⟨hj0len, hj0m⟩, hmin⟩ : ∃ j0, (j0 < steps.length ∧ m ≤ (sS steps j0).card) ∧
      ∀ j < j0, ¬ (j < steps.length ∧ m ≤ (sS steps j).card) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hsmall : ∀ Y ∈ PP steps j0, Y.card < m := by
    intro Y hY
    rcases origin hv j0 hj0len.le Y hY with h | ⟨j', hj', h⟩
    · omega
    · have := hmin j' hj'
      simp only [not_and, not_le] at this
      rw [← h]
      exact this (by omega)
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hj0len
  have hP := (inv hv j0 hj0len.le).1
  have hcardS : (sS steps j0).card = (sA steps j0).card + (sB steps j0).card := by
    unfold sS
    exact Finset.card_union_of_disjoint (hP.disj _ hA _ hB hAB)
  have hsA := hsmall _ hA
  have hsB := hsmall _ hB
  have hle : (sS steps j0).card ≤ n := by simpa using Finset.card_le_univ (sS steps j0)
  have hmm : m * m ≤ (sS steps j0).card * (n - (sS steps j0).card) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmem : (cut (⊤ : SimpleGraph (Fin n)) (sS steps j0)).card ∈
      steps.map (fun s => (cut (⊤ : SimpleGraph (Fin n)) (s.1 ∪ s.2)).card) := by
    rw [List.mem_map]
    refine ⟨steps[j0], List.getElem_mem _, ?_⟩
    unfold sS sA sB
    rw [getD_eq hj0len]
  have := le_foldr_max _ _ hmem
  rw [card_cut_top] at this
  unfold contrComplexity
  rw [sq]
  omega

end AgnosticTNS.Aux.CCKpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.CCKpf in
theorem solution (n : ℕ) (hn : 4 ≤ n) :
    ((n + 2) / 3) ^ 2 ≤ cc (⊤ : SimpleGraph (Fin n)) ∧ cc (⊤ : SimpleGraph (Fin n)) ≤ n ^ 2 / 4 := by
  obtain ⟨steps, hcs⟩ := exists_cs (top_connected (n := n) (by omega)) (by omega)
  have hmem : contrComplexity (⊤ : SimpleGraph (Fin n)) steps ∈
      {c | ∃ steps, IsContractionSeq (⊤ : SimpleGraph (Fin n)) steps ∧
        contrComplexity (⊤ : SimpleGraph (Fin n)) steps = c} := ⟨steps, hcs, rfl⟩
  have hne := Set.nonempty_of_mem hmem
  unfold cc
  constructor
  · refine le_csInf hne ?_
    rintro c ⟨st, hst, rfl⟩
    exact complexity_ge hn st hst
  · exact (Nat.sInf_le hmem).trans (complexity_le steps)
