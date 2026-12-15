-- Prove2me | solution 1 for HalfIndMatch.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:23:54.874318+00:00
-- url     : https://prove2.me/submissions/e0dd3f5a-feaf-42a4-85fe-f4aed969a34f

import Mathlib
import Definitions.hex_02.hex_59.Def_LPCommunity_SBMRecovery_Setting
import Definitions.hex_c1.hex_a3.Def_HalfIndMatch_Rset

open LPCommunity.SBMRecovery
open HalfIndMatch
open scoped Classical

namespace Eq4Aux

noncomputable def U (n : ℕ) : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ¬ e.IsDiag

noncomputable def wt {n : ℕ} (p : ℝ) (X F : Finset (Sym2 (Fin n))) : ℝ :=
  ∏ e ∈ X, if e ∈ F then p else 1 - p

def gr {n : ℕ} (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑F)

lemma gr_adj {n : ℕ} (F : Finset (Sym2 (Fin n))) (a b : Fin n) :
    (gr F).Adj a b ↔ s(a, b) ∈ F ∧ a ≠ b := by
  simp [gr]

lemma U_eq (n : ℕ) : U n = (pairs n).image (fun q => s(q.1, q.2)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [U, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Sym2.mk_isDiag_iff, Prod.exists, Sym2.eq_iff]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h1 | h1
      · exact ⟨a, b, h1, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, h1, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, hxy, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ne_of_lt hxy
      · exact ne_of_gt hxy

lemma clamp_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : clamp01 p = p := by
  unfold clamp01
  rw [min_eq_right hp1, max_eq_right hp0]

lemma edgeWeight_eq {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : SimpleGraph (Fin n)) :
    edgeWeight G (fun _ _ => p) = wt p (U n) G.edgeFinset := by
  unfold edgeWeight wt
  rw [U_eq, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro q _
    simp [clamp_eq p hp0 hp1]
  · intro q hq q' hq' h
    simp only [pairs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at hq; exact lt_asymm hq hq'

lemma gr_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) : gr G.edgeFinset = G := by
  ext a b
  rw [gr_adj]
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩

lemma edgeFinset_gr {n : ℕ} (F : Finset (Sym2 (Fin n))) (hF : F ⊆ U n) :
    (gr F).edgeFinset = F := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, gr_adj]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := hF h
      simpa [U] using this

lemma erProb_eq {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : SimpleGraph (Fin n) → Prop) :
    erProb n p E = ∑ F ∈ (U n).powerset, wt p (U n) F * (if E (gr F) then 1 else 0) := by
  unfold erProb
  refine Finset.sum_nbij' (fun G => G.edgeFinset) (fun F => gr F) ?_ ?_ ?_ ?_ ?_
  · intro G _
    rw [Finset.mem_powerset]
    intro e he
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
  · intro F _; exact Finset.mem_univ _
  · intro G _; exact gr_edgeFinset G
  · intro F hF; exact edgeFinset_gr F (Finset.mem_powerset.1 hF)
  · intro G _
    rw [gr_edgeFinset, edgeWeight_eq p hp0 hp1]

lemma sum_insert_step {n : ℕ} (p : ℝ) (X : Finset (Sym2 (Fin n))) (a : Sym2 (Fin n))
    (ha : a ∉ X) (φ : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ F ∈ (insert a X).powerset, wt p (insert a X) F * φ F =
      ∑ F ∈ X.powerset, wt p X F * ((1 - p) * φ F + p * φ (insert a F)) := by
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  have hF' := Finset.mem_powerset.1 hF
  have haF : a ∉ F := fun h => ha (hF' h)
  unfold wt
  rw [Finset.prod_insert ha, Finset.prod_insert ha, if_neg haF, if_pos (Finset.mem_insert_self _ _)]
  have : ∏ e ∈ X, (if e ∈ insert a F then p else 1 - p) = ∏ e ∈ X, if e ∈ F then p else 1 - p := by
    apply Finset.prod_congr rfl
    intro e he
    have : e ≠ a := fun h => ha (h ▸ he)
    simp [this]
  rw [this]
  ring

lemma sum_reduce {n : ℕ} (p : ℝ) (X : Finset (Sym2 (Fin n))) (φ : Finset (Sym2 (Fin n)) → ℝ)
    (hφ : ∀ a, a ∉ X → ∀ F, φ (insert a F) = φ F) (D : Finset (Sym2 (Fin n))) :
    Disjoint D X →
    ∑ F ∈ (D ∪ X).powerset, wt p (D ∪ X) F * φ F = ∑ F ∈ X.powerset, wt p X F * φ F := by
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert a D ha ih =>
    intro hd
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.insert_union, sum_insert_step p _ a (by simp [ha, hd.1]), ← ih hd.2]
    apply Finset.sum_congr rfl
    intro F _
    rw [hφ a hd.1]
    ring

lemma wt_eq {n : ℕ} (p : ℝ) (X F : Finset (Sym2 (Fin n))) (hF : F ⊆ X) :
    wt p X F = p ^ F.card * (1 - p) ^ (X.card - F.card) := by
  unfold wt
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : X.filter (fun e => e ∈ F) = F := by
    ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hF h, h⟩⟩
  have h2 : X.filter (fun e => e ∉ F) = X \ F := by
    ext e; simp
  rw [h1, h2, Finset.card_sdiff_of_subset hF]


noncomputable def PS {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S

lemma mem_PS {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    s(a, b) ∈ PS S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  simp [PS]

lemma PS_card {n : ℕ} (S : Finset (Fin n)) : (PS S).card = S.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_PS]
    simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨a, b, ⟨h2, h3, h1⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, ⟨h2, h3, h1⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1.symm, h3, h2⟩

/-- combinatorial perfectness -/
def Perf {n : ℕ} (F : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∃! w, w ∈ S ∧ s(v, w) ∈ F ∧ v ≠ w

lemma perf_iff {n : ℕ} (F : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    IsPerfectOn (gr F) S ↔ Perf F S := by
  unfold IsPerfectOn Perf
  simp only [gr_adj]

noncomputable def PM {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  (PS S).powerset.filter fun F => Perf F S

lemma mem_PM {n : ℕ} (S : Finset (Fin n)) (F : Finset (Sym2 (Fin n))) :
    F ∈ PM S ↔ F ⊆ PS S ∧ Perf F S := by
  simp [PM]

lemma PS_mono {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) : PS S ⊆ PS T := by
  intro e he
  simp only [PS, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨he.1, fun x hx => h (he.2 x hx)⟩

lemma decomp {n : ℕ} (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) :
    PM S = (S.erase v).biUnion
      (fun w => (PM ((S.erase v).erase w)).image (insert s(v, w))) := by
  ext F
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
  constructor
  · intro hF
    rw [mem_PM] at hF
    obtain ⟨hF, hP⟩ := hF
    obtain ⟨w, ⟨hwS, hvw, hne⟩, huniq⟩ := hP v hv
    have T : ∀ a b, s(a, b) ∈ F → a ≠ b → a ∈ S → b ∈ S → (a = v → b = w) ∧ (a = w → b = v) := by
      intro a b hab hne' ha hb
      constructor
      · rintro rfl
        exact huniq b ⟨hb, hab, hne'⟩
      · rintro rfl
        obtain ⟨z, _, hz⟩ := hP a ha
        rw [hz b ⟨hb, hab, hne'⟩, hz v ⟨hv, Sym2.eq_swap ▸ hvw, hne.symm⟩]
    refine ⟨w, ⟨hne.symm, hwS⟩, F.erase s(v, w), ?_, Finset.insert_erase hvw⟩
    rw [mem_PM]
    constructor
    · intro e he
      rw [Finset.mem_erase] at he
      obtain ⟨hene, heF⟩ := he
      have hePS := hF heF
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_PS] at hePS ⊢
        obtain ⟨hab, ha, hb⟩ := hePS
        have T1 := T a b heF hab ha hb
        have T2 := T b a (Sym2.eq_swap ▸ heF) hab.symm hb ha
        have hav : a ≠ v := by
          rintro rfl; apply hene; rw [T1.1 rfl]
        have haw : a ≠ w := by
          rintro rfl; apply hene; rw [T1.2 rfl]; exact Sym2.eq_swap
        have hbv : b ≠ v := by
          rintro rfl; apply hene; rw [T2.1 rfl]; exact Sym2.eq_swap
        have hbw : b ≠ w := by
          rintro rfl; apply hene; rw [T2.2 rfl]
        simp only [Finset.mem_erase]
        exact ⟨hab, ⟨haw, hav, ha⟩, ⟨hbw, hbv, hb⟩⟩
    · intro x hx
      simp only [Finset.mem_erase] at hx
      obtain ⟨hxw, hxv, hxS⟩ := hx
      obtain ⟨y, ⟨hyS, hxy, hxyne⟩, hyu⟩ := hP x hxS
      have T2 := T y x (Sym2.eq_swap ▸ hxy) hxyne.symm hyS hxS
      have hyv : y ≠ v := fun h => hxw (T2.1 h)
      have hyw : y ≠ w := fun h => hxv (T2.2 h)
      refine ⟨y, ⟨?_, ?_, hxyne⟩, ?_⟩
      · simp only [Finset.mem_erase]; exact ⟨hyw, hyv, hyS⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, hxy⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxv h1
        · exact hxw h1
      · rintro y' ⟨hy'S, hxy', hne'⟩
        simp only [Finset.mem_erase] at hy'S
        exact hyu y' ⟨hy'S.2.2, (Finset.mem_erase.1 hxy').2, hne'⟩
  · rintro ⟨w, ⟨hwv, hwS⟩, F', hF', rfl⟩
    rw [mem_PM] at hF' ⊢
    obtain ⟨hF', hP'⟩ := hF'
    have N : ∀ a b, s(a, b) ∈ F' → a ≠ v ∧ a ≠ w ∧ a ∈ S ∧ b ≠ v ∧ b ≠ w ∧ b ∈ S := by
      intro a b hab
      have := hF' hab
      rw [mem_PS] at this
      simp only [Finset.mem_erase] at this
      tauto
    constructor
    · intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [mem_PS]; exact ⟨hwv.symm, hv, hwS⟩
      · exact PS_mono (fun x hx => (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2) (hF' he)
    · intro x hxS
      by_cases hxv : x = v
      · subst hxv
        refine ⟨w, ⟨hwS, Finset.mem_insert_self _ _, hwv.symm⟩, ?_⟩
        rintro y ⟨hyS, hxy, hne⟩
        rw [Finset.mem_insert] at hxy
        rcases hxy with h | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1.symm hwv
        · exact absurd rfl (N _ _ h).1
      by_cases hxw : x = w
      · subst hxw
        refine ⟨v, ⟨hv, Finset.mem_insert.2 (Or.inl Sym2.eq_swap), hxv⟩, ?_⟩
        rintro y ⟨hyS, hxy, hne⟩
        rw [Finset.mem_insert] at hxy
        rcases hxy with h | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hxv
          · exact h2
        · exact absurd rfl (N _ _ h).2.1
      have hx' : x ∈ (S.erase v).erase w := by
        simp only [Finset.mem_erase]; exact ⟨hxw, hxv, hxS⟩
      obtain ⟨y, ⟨hyS, hxy, hxyne⟩, hyu⟩ := hP' x hx'
      refine ⟨y, ⟨(N _ _ hxy).2.2.2.2.2, Finset.mem_insert_of_mem hxy, hxyne⟩, ?_⟩
      rintro y' ⟨hy'S, hxy', hne'⟩
      rw [Finset.mem_insert] at hxy'
      rcases hxy' with h | h
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hxv
        · exact absurd h1 hxw
      · have hN := N _ _ h
        apply hyu y' ⟨?_, h, hne'⟩
        simp only [Finset.mem_erase]
        exact ⟨hN.2.2.2.2.1, hN.2.2.2.1, hN.2.2.2.2.2⟩

lemma count {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = 2 * k →
    (PM S).card * (2 ^ k * k.factorial) = (2 * k).factorial ∧ ∀ F ∈ PM S, F.card = k := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by simpa using hS)
    subst hS0
    have hPS : PS (∅ : Finset (Fin n)) = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => rw [mem_PS]; simp
    have hPM : PM (∅ : Finset (Fin n)) = {∅} := by
      ext F
      rw [mem_PM, hPS]
      simp [Perf]
    rw [hPM]
    simp
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨v, hv⟩ := hne
    have hcardw : ∀ w ∈ S.erase v, ((S.erase v).erase w).card = 2 * k := by
      intro w hw
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv]; omega
    have hnotin : ∀ w, ∀ F' ∈ PM ((S.erase v).erase w), s(v, w) ∉ F' := by
      intro w F' hF' h
      have := ((mem_PM _ _).1 hF').1 h
      rw [mem_PS] at this
      simp at this
    have hinj : ∀ w, Set.InjOn (insert s(v, w))
        (↑(PM ((S.erase v).erase w)) : Set (Finset (Sym2 (Fin n)))) := by
      intro w F1 h1 F2 h2 h
      have e1 := Finset.erase_insert (hnotin w F1 h1)
      have e2 := Finset.erase_insert (hnotin w F2 h2)
      rw [← e1, ← e2, h]
    constructor
    · rw [decomp S v hv, Finset.card_biUnion]
      · have : ∀ w ∈ S.erase v,
            ((PM ((S.erase v).erase w)).image (insert s(v, w))).card * (2 ^ k * k.factorial)
              = (2 * k).factorial := by
          intro w hw
          rw [Finset.card_image_of_injOn (hinj w)]
          exact (ih _ (hcardw w hw)).1
        have h2 : (∑ w ∈ S.erase v,
            ((PM ((S.erase v).erase w)).image (insert s(v, w))).card) * (2 ^ k * k.factorial)
              = (2 * k + 1) * (2 * k).factorial := by
          rw [Finset.sum_mul, Finset.sum_congr rfl this, Finset.sum_const,
            Finset.card_erase_of_mem hv, hS, smul_eq_mul]
          congr 1
        have e3 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, ← h2]
        ring
      · intro w hw w' hw' hww'
        rw [Function.onFun, Finset.disjoint_left]
        intro F h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨F1, hF1, rfl⟩ := h1
        obtain ⟨F2, hF2, h⟩ := h2
        have hmem : s(v, w) ∈ insert s(v, w') F2 := by
          rw [h]; exact Finset.mem_insert_self _ _
        rw [Finset.mem_insert] at hmem
        rcases hmem with h' | h'
        · rw [Sym2.eq_iff] at h'
          rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hww' h2
          · exact (Finset.mem_erase.1 hw').1 h1.symm
        · have := ((mem_PM _ _).1 hF2).1 h'
          rw [mem_PS] at this
          simp at this
    · intro F hF
      rw [decomp S v hv] at hF
      simp only [Finset.mem_biUnion, Finset.mem_image] at hF
      obtain ⟨w, hw, F', hF', rfl⟩ := hF
      rw [Finset.card_insert_of_notMem (hnotin w F' hF'), (ih _ (hcardw w hw)).2 F' hF']

lemma perf_insert {n : ℕ} (S : Finset (Fin n)) (a : Sym2 (Fin n)) (ha : a ∉ PS S)
    (F : Finset (Sym2 (Fin n))) : Perf (insert a F) S ↔ Perf F S := by
  unfold Perf
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro hv
  apply existsUnique_congr
  intro w
  constructor
  · rintro ⟨hw, h, hne⟩
    refine ⟨hw, ?_, hne⟩
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exfalso; apply ha; rw [← h, mem_PS]; exact ⟨hne, hv, hw⟩
    · exact h
  · rintro ⟨hw, h, hne⟩
    exact ⟨hw, Finset.mem_insert_of_mem h, hne⟩

lemma PS_sub_U {n : ℕ} (S : Finset (Fin n)) : PS S ⊆ U n := by
  intro e he
  simp only [PS, U, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.1

lemma prob_eq {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    erProb n p (fun G => IsPerfectOn G S) =
      ((PM S).card : ℝ) * (p ^ k * (1 - p) ^ (Nat.choose (2 * k) 2 - k)) := by
  rw [erProb_eq p hp0 hp1]
  have hU : U n = (U n \ PS S) ∪ PS S := (Finset.sdiff_union_of_subset (PS_sub_U S)).symm
  rw [hU, sum_reduce p (PS S) (fun F => if IsPerfectOn (gr F) S then (1 : ℝ) else 0) ?_ _
    Finset.sdiff_disjoint]
  · have h1 : ∀ F ∈ (PS S).powerset,
        wt p (PS S) F * (if IsPerfectOn (gr F) S then (1 : ℝ) else 0) =
          if Perf F S then p ^ k * (1 - p) ^ (Nat.choose (2 * k) 2 - k) else 0 := by
      intro F hF
      rw [perf_iff]
      split_ifs with h
      · have hmem : F ∈ PM S := (mem_PM S F).2 ⟨Finset.mem_powerset.1 hF, h⟩
        rw [wt_eq p _ _ (Finset.mem_powerset.1 hF), (count k S hS).2 F hmem, PS_card, hS, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    change ∑ F ∈ PM S, _ = _
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro a ha F
    simp only [perf_iff, perf_insert S a ha F]


theorem eq4 {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    erProb n p (fun G => IsPerfectOn G S) =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
        (1 - p) ^ (Nat.choose (2 * k) 2 - k) * p ^ k := by
  rw [prob_eq k S hS p hp0 hp1]
  have hc := (count k S hS).1
  have hc' : ((PM S).card : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) = ((2 * k).factorial : ℝ) := by
    exact_mod_cast hc
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
  rw [← hc']
  field_simp

lemma sum_graph_eq {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n), edgeWeight G (fun _ _ => p) * f G =
      ∑ F ∈ (U n).powerset, wt p (U n) F * f (gr F) := by
  refine Finset.sum_nbij' (fun G => G.edgeFinset) (fun F => gr F) ?_ ?_ ?_ ?_ ?_
  · intro G _
    rw [Finset.mem_powerset]
    intro e he
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
  · intro F _; exact Finset.mem_univ _
  · intro G _; exact gr_edgeFinset G
  · intro F hF; exact edgeFinset_gr F (Finset.mem_powerset.1 hF)
  · intro G _
    rw [gr_edgeFinset, edgeWeight_eq p hp0 hp1]

lemma sum_split {n : ℕ} (p : ℝ) (X : Finset (Sym2 (Fin n))) (D : Finset (Sym2 (Fin n))) :
    ∀ φ : Finset (Sym2 (Fin n)) → ℝ, Disjoint D X →
    ∑ F ∈ (D ∪ X).powerset, wt p (D ∪ X) F * φ F =
      ∑ F1 ∈ X.powerset, wt p X F1 * ∑ F2 ∈ D.powerset, wt p D F2 * φ (F2 ∪ F1) := by
  induction D using Finset.induction_on with
  | empty => intro φ _; simp [wt]
  | insert a D ha ih =>
    intro φ hd
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.insert_union, sum_insert_step p _ a (by simp [ha, hd.1]),
      ih (fun F => (1 - p) * φ F + p * φ (insert a F)) hd.2]
    apply Finset.sum_congr rfl
    intro F1 _
    rw [sum_insert_step p D a ha (fun F2 => φ (F2 ∪ F1))]
    simp only [Finset.insert_union]

noncomputable def X1 {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∃ x ∈ e, x ∈ S

lemma mem_X1 {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    s(a, b) ∈ X1 S ↔ a ≠ b ∧ (a ∈ S ∨ b ∈ S) := by
  simp [X1]

lemma mem_U {n : ℕ} (a b : Fin n) : s(a, b) ∈ U n ↔ a ≠ b := by
  simp [U]

lemma mem_R {n : ℕ} (S : Finset (Fin n)) (F : Finset (Sym2 (Fin n))) (v : Fin n) :
    v ∈ Rset (gr F) S ↔ v ∉ S ∧ ∀ u ∈ S, ¬ (s(u, v) ∈ F ∧ u ≠ v) := by
  simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, gr_adj]

lemma R_congr {n : ℕ} (S : Finset (Fin n)) (F F' : Finset (Sym2 (Fin n)))
    (h : ∀ u ∈ S, ∀ v, v ∉ S → (s(u, v) ∈ F ↔ s(u, v) ∈ F')) :
    Rset (gr F) S = Rset (gr F') S := by
  ext v
  rw [mem_R, mem_R]
  constructor
  · rintro ⟨hv, h1⟩
    exact ⟨hv, fun u hu => by rw [← h u hu v hv]; exact h1 u hu⟩
  · rintro ⟨hv, h1⟩
    exact ⟨hv, fun u hu => by rw [h u hu v hv]; exact h1 u hu⟩

lemma perf_congr {n : ℕ} (S : Finset (Fin n)) (F F' : Finset (Sym2 (Fin n)))
    (h : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → (s(v, w) ∈ F ↔ s(v, w) ∈ F')) :
    Perf F S ↔ Perf F' S := by
  unfold Perf
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro hv
  apply existsUnique_congr
  intro w
  constructor
  · rintro ⟨hw, h1, hne⟩
    exact ⟨hw, (h v hv w hw hne).1 h1, hne⟩
  · rintro ⟨hw, h1, hne⟩
    exact ⟨hw, (h v hv w hw hne).2 h1, hne⟩

lemma indep_sum {n : ℕ} (p : ℝ) (D : Finset (Sym2 (Fin n))) (T : Finset (Fin n))
    (hT : PS T ⊆ D) :
    ∑ F ∈ D.powerset, wt p D F * (if ∀ e ∈ PS T, e ∉ F then (1 : ℝ) else 0) =
      (1 - p) ^ (T.card.choose 2) := by
  have hD : D = (D \ PS T) ∪ PS T := (Finset.sdiff_union_of_subset hT).symm
  rw [hD, sum_reduce p (PS T) (fun F => if ∀ e ∈ PS T, e ∉ F then (1 : ℝ) else 0) ?_ _
    Finset.sdiff_disjoint]
  · have h1 : ∀ F ∈ (PS T).powerset,
        wt p (PS T) F * (if ∀ e ∈ PS T, e ∉ F then (1 : ℝ) else 0) =
          if F = ∅ then (1 - p) ^ (T.card.choose 2) else 0 := by
      intro F hF
      have hF' := Finset.mem_powerset.1 hF
      by_cases hFe : F = ∅
      · subst hFe
        rw [wt_eq p _ _ hF', PS_card]
        simp
      · rw [if_neg hFe, if_neg, mul_zero]
        intro hh
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hFe
        exact hh e (hF' he) he
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' ]
    simp
  · intro a ha F
    have : (∀ e ∈ PS T, e ∉ insert a F) ↔ (∀ e ∈ PS T, e ∉ F) := by
      constructor
      · intro h e he hF; exact h e he (Finset.mem_insert_of_mem hF)
      · intro h e he hF
        rw [Finset.mem_insert] at hF
        rcases hF with rfl | hF
        · exact ha he
        · exact h e he hF
    simp only [this]

lemma indep_iff {n : ℕ} (S : Finset (Fin n)) (F1 F2 : Finset (Sym2 (Fin n)))
    (T : Finset (Fin n)) (hT : ∀ x ∈ T, x ∉ S) (hF1 : F1 ⊆ X1 S) :
    IsIndep (gr (F2 ∪ F1)) T ↔ ∀ e ∈ PS T, e ∉ F2 := by
  unfold IsIndep
  constructor
  · intro h e he heF
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_PS] at he
      apply h a he.2.1 b he.2.2
      rw [gr_adj]
      exact ⟨Finset.mem_union_left _ heF, he.1⟩
  · intro h a ha b hb hadj
    rw [gr_adj, Finset.mem_union] at hadj
    obtain ⟨hmem, hne⟩ := hadj
    rcases hmem with hmem | hmem
    · exact h _ ((mem_PS T a b).2 ⟨hne, ha, hb⟩) hmem
    · have := hF1 hmem
      rw [mem_X1] at this
      rcases this.2 with h' | h'
      · exact hT a ha h'
      · exact hT b hb h'

end Eq4Aux

open Eq4Aux in
theorem solution {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    erProb n p (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) /
        erProb n p (fun G => IsPerfectOn G S) =
      ∑ G : SimpleGraph (Fin n),
        edgeWeight G (fun _ _ => p) * (1 - p) ^ Nat.choose (Rset G S).card 2 := by
  have hp0' := hp0.le
  have hp1' := hp1.le
  have hApos : 0 < erProb n p (fun G => IsPerfectOn G S) := by
    rw [eq4 k S hS p hp0' hp1']
    have : (0 : ℝ) < 1 - p := by linarith
    positivity
  set D1 : Finset (Sym2 (Fin n)) := U n \ X1 S with hD1
  set D2 : Finset (Sym2 (Fin n)) := X1 S \ PS S with hD2
  have hX1U : X1 S ⊆ U n := by
    intro e he
    simp only [X1, U, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1
  have hPSX1 : PS S ⊆ X1 S := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_PS] at he; rw [mem_X1]; exact ⟨he.1, Or.inl he.2.1⟩
  have hU1 : U n = D1 ∪ X1 S := (Finset.sdiff_union_of_subset hX1U).symm
  have hX1 : X1 S = D2 ∪ PS S := (Finset.sdiff_union_of_subset hPSX1).symm
  have memD1 : ∀ a b, s(a, b) ∈ D1 → a ∉ S ∧ b ∉ S := by
    intro a b h
    rw [hD1, Finset.mem_sdiff, mem_U, mem_X1] at h
    tauto
  have memD2 : ∀ a b, s(a, b) ∈ D2 → ¬ (a ∈ S ∧ b ∈ S) := by
    intro a b h
    rw [hD2, Finset.mem_sdiff, mem_X1, mem_PS] at h
    tauto
  set E2 : ℝ := ∑ F4 ∈ D2.powerset,
    wt p D2 F4 * (1 - p) ^ Nat.choose (Rset (gr F4) S).card 2 with hE2
  -- right-hand side
  have hR : ∑ G : SimpleGraph (Fin n),
        edgeWeight G (fun _ _ => p) * (1 - p) ^ Nat.choose (Rset G S).card 2 = E2 := by
    rw [sum_graph_eq p hp0' hp1' (fun G => (1 - p) ^ Nat.choose (Rset G S).card 2)]
    have hD2U : D2 ⊆ U n := fun e he => hX1U (Finset.mem_sdiff.1 he).1
    have hU2 : U n = (U n \ D2) ∪ D2 := (Finset.sdiff_union_of_subset hD2U).symm
    rw [hU2, sum_reduce p D2 (fun F => (1 - p) ^ Nat.choose (Rset (gr F) S).card 2) ?_ _
      Finset.sdiff_disjoint]
    intro a ha F
    have : Rset (gr (insert a F)) S = Rset (gr F) S := by
      apply R_congr
      intro u hu v hv
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exfalso; apply ha
          rw [← h, hD2, Finset.mem_sdiff, mem_X1, mem_PS]
          have : u ≠ v := fun h' => hv (h' ▸ hu)
          tauto
        · exact h
      · exact fun h => Or.inr h
    simp only [this]
  -- P[A]
  have hA : erProb n p (fun G => IsPerfectOn G S) =
      ∑ F3 ∈ (PS S).powerset, wt p (PS S) F3 * (if Perf F3 S then (1 : ℝ) else 0) := by
    rw [erProb_eq p hp0' hp1']
    have hU : U n = (U n \ PS S) ∪ PS S := (Finset.sdiff_union_of_subset (PS_sub_U S)).symm
    rw [hU, sum_reduce p (PS S) (fun F => if IsPerfectOn (gr F) S then (1 : ℝ) else 0) ?_ _
      Finset.sdiff_disjoint]
    · simp only [perf_iff]
    · intro a ha F
      simp only [perf_iff, perf_insert S a ha F]
  -- numerator
  have hN : erProb n p (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) =
      erProb n p (fun G => IsPerfectOn G S) * E2 := by
    have hstart : erProb n p (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) =
        ∑ F ∈ (U n).powerset, wt p (U n) F *
          (if IsPerfectOn (gr F) S ∧ IsIndep (gr F) (Rset (gr F) S) then (1 : ℝ) else 0) := by
      rw [erProb_eq p hp0' hp1']
      apply Finset.sum_congr rfl
      intro F _
      congr
    rw [hstart, hU1, sum_split p (X1 S) D1 _ Finset.sdiff_disjoint]
    have inner : ∀ F1 ∈ (X1 S).powerset,
        wt p (X1 S) F1 * ∑ F2 ∈ D1.powerset, wt p D1 F2 *
          (if IsPerfectOn (gr (F2 ∪ F1)) S ∧ IsIndep (gr (F2 ∪ F1)) (Rset (gr (F2 ∪ F1)) S)
            then (1 : ℝ) else 0) =
        wt p (X1 S) F1 * ((if Perf F1 S then (1 : ℝ) else 0) *
          (1 - p) ^ Nat.choose (Rset (gr F1) S).card 2) := by
      intro F1 hF1
      have hF1' := Finset.mem_powerset.1 hF1
      congr 1
      have hRS : ∀ x ∈ Rset (gr F1) S, x ∉ S := fun x hx => ((mem_R S F1 x).1 hx).1
      have hPST : PS (Rset (gr F1) S) ⊆ D1 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_PS] at he
          rw [hD1, Finset.mem_sdiff, mem_U, mem_X1]
          have := hRS a he.2.1
          have := hRS b he.2.2
          tauto
      rw [← indep_sum p D1 (Rset (gr F1) S) hPST, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F2 hF2
      have hF2' := Finset.mem_powerset.1 hF2
      have e1 : Rset (gr (F2 ∪ F1)) S = Rset (gr F1) S := by
        apply R_congr
        intro u hu v hv
        rw [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact absurd hu (memD1 _ _ (hF2' h)).1
          · exact h
        · exact fun h => Or.inr h
      have e2 : Perf (F2 ∪ F1) S ↔ Perf F1 S := by
        apply perf_congr
        intro v hv w hw _
        rw [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact absurd hv (memD1 _ _ (hF2' h)).1
          · exact h
        · exact fun h => Or.inr h
      rw [e1, perf_iff, e2, indep_iff S F1 F2 _ hRS hF1']
      by_cases h1 : Perf F1 S <;> by_cases h2 : ∀ e ∈ PS (Rset (gr F1) S), e ∉ F2 <;>
        simp [h1, h2]
    refine (Finset.sum_congr rfl inner).trans ?_
    rw [hX1, sum_split p (PS S) D2 _ Finset.sdiff_disjoint, hA, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro F3 hF3
    have hF3' := Finset.mem_powerset.1 hF3
    rw [mul_assoc]
    congr 1
    rw [hE2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F4 hF4
    have hF4' := Finset.mem_powerset.1 hF4
    have e1 : Rset (gr (F4 ∪ F3)) S = Rset (gr F4) S := by
      apply R_congr
      intro u hu v hv
      rw [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact h
        · have := hF3' h
          rw [mem_PS] at this
          exact absurd this.2.2 hv
      · exact fun h => Or.inl h
    have e2 : Perf (F4 ∪ F3) S ↔ Perf F3 S := by
      apply perf_congr
      intro v hv w hw _
      rw [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact absurd ⟨hv, hw⟩ (memD2 _ _ (hF4' h))
        · exact h
      · exact fun h => Or.inr h
    rw [e1]
    simp only [e2]
    ring
  rw [hN, hR]
  field_simp
