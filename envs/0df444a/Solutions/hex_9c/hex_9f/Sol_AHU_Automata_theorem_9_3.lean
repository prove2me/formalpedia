-- Prove2me | solution 1 for AHU.Automata.theorem_9_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:54:24.769606+00:00
-- url     : https://prove2.me/submissions/e1a8bc56-19b1-4fde-b522-d0a2485395ab

import Mathlib
import Definitions.hex_b3.hex_d1.Def_AHU_Automata_Regex
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA

open AHU.Automata

namespace AHU93Aux

variable {α : Type}

lemma lq_mem (L : Language α) (w x : List α) : x ∈ L.leftQuotient w ↔ w ++ x ∈ L := Iff.rfl

lemma fin_of_sub {L : Language α} {S : Set (Language α)} (hS : S.Finite)
    (h : ∀ w, L.leftQuotient w ∈ S) : (Set.range L.leftQuotient).Finite :=
  hS.subset (by rintro _ ⟨w, rfl⟩; exact h w)

lemma fin_zero : (Set.range (0 : Language α).leftQuotient).Finite := by
  apply fin_of_sub (Set.finite_singleton (0 : Language α))
  intro w; ext x; exact Iff.rfl

lemma fin_one : (Set.range (1 : Language α).leftQuotient).Finite := by
  apply fin_of_sub ((Set.finite_singleton (0 : Language α)).insert 1)
  intro w
  rcases w with _ | ⟨a, w⟩
  · left; rfl
  · right; ext x
    rw [lq_mem, Language.mem_one]
    simp only [List.cons_append, reduceCtorEq, false_iff]
    exact fun h => h

lemma fin_single (a : α) : (Set.range ({[a]} : Language α).leftQuotient).Finite := by
  apply fin_of_sub (((Set.finite_singleton (0 : Language α)).insert 1).insert {[a]})
  intro w
  rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
  · left; rfl
  · by_cases hb : b = a
    · subst hb; right; left; ext x
      change b :: x = [b] ↔ x ∈ (1 : Language α)
      rw [Language.mem_one]; simp
    · right; right; ext x
      change b :: x = [a] ↔ False
      simp [hb]
  · right; right; ext x
    change b :: c :: (w ++ x) = [a] ↔ False
    simp

lemma fin_add (P Q : Language α) (hP : (Set.range P.leftQuotient).Finite)
    (hQ : (Set.range Q.leftQuotient).Finite) : (Set.range (P + Q).leftQuotient).Finite := by
  apply fin_of_sub ((hP.prod hQ).image (fun p => p.1 + p.2))
  intro w
  refine ⟨(P.leftQuotient w, Q.leftQuotient w), ⟨⟨w, rfl⟩, ⟨w, rfl⟩⟩, ?_⟩
  ext x; simp [lq_mem, Language.mem_add]

def mulF (Q : Language α) (p : Language α × Set (Language α)) : Language α :=
  {x | x ∈ p.1 * Q ∨ ∃ B ∈ p.2, x ∈ B}

lemma fin_mul (P Q : Language α) (hP : (Set.range P.leftQuotient).Finite)
    (hQ : (Set.range Q.leftQuotient).Finite) : (Set.range (P * Q).leftQuotient).Finite := by
  apply fin_of_sub ((hP.prod hQ.finite_subsets).image (mulF Q))
  intro w
  refine ⟨(P.leftQuotient w, {B | ∃ u v, u ∈ P ∧ u ++ v = w ∧ B = Q.leftQuotient v}),
    ⟨⟨w, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨u, v, -, -, rfl⟩; exact ⟨v, rfl⟩
  ext x
  simp only [mulF, Set.mem_setOf_eq, Language.mem_mul, lq_mem]
  constructor
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨B, ⟨u, v, hu, rfl, rfl⟩, hx⟩)
    · exact ⟨w ++ a, ha, b, hb, by simp⟩
    · exact ⟨u, hu, v ++ x, hx, by simp⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases List.append_eq_append_iff.1 hab with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · right; refine ⟨_, ⟨a, a', ha, h1.symm, rfl⟩, ?_⟩
      show a' ++ x ∈ Q; rw [← h2]; exact hb
    · left; exact ⟨c', by rw [← h1]; exact ha, b, hb, h2.symm⟩

lemma star_decomp (P : Language α) :
    ∀ (L : List (List α)) (w x : List α), w ≠ [] → w ++ x = L.flatten → (∀ y ∈ L, y ∈ P) →
      ∃ u v c r, u ∈ (KStar.kstar P) ∧ v ≠ [] ∧ u ++ v = w ∧ v ++ c ∈ P ∧ r ∈ (KStar.kstar P) ∧ x = c ++ r := by
  intro L
  induction L with
  | nil => intro w x hw h _; simp at h; exact absurd h.1 hw
  | cons c L ih =>
    intro w x hw h hL
    simp only [List.flatten_cons] at h
    have hc : c ∈ P := hL c (by simp)
    have hLs : L.flatten ∈ KStar.kstar P :=
      Language.join_mem_kstar (fun y hy => hL y (by simp [hy]))
    rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · exact ⟨[], w, a', L.flatten, Language.nil_mem_kstar _, hw, by simp,
        by rw [← h1]; exact hc, hLs, h2⟩
    · by_cases ha : c' = []
      · subst ha
        simp only [List.append_nil, List.nil_append] at h1 h2
        exact ⟨[], w, [], L.flatten, Language.nil_mem_kstar _, hw, by simp,
          by rw [h1]; simpa using hc, hLs, by simp [h2]⟩
      · obtain ⟨u, v, c0, r, hu, hv, huv, hvc, hr, hx⟩ :=
          ih c' x ha h2.symm (fun y hy => hL y (by simp [hy]))
        refine ⟨c ++ u, v, c0, r, ?_, hv, by rw [h1, ← huv]; simp, hvc, hr, hx⟩
        rw [Language.mem_kstar] at hu ⊢
        obtain ⟨Lu, rfl, hLu⟩ := hu
        exact ⟨c :: Lu, by simp, by
          intro y hy; simp at hy; rcases hy with rfl | hy
          · exact hc
          · exact hLu y hy⟩

lemma star_compose (P : Language α) (u v c r : List α) (hu : u ∈ KStar.kstar P)
    (hvc : v ++ c ∈ P) (hr : r ∈ KStar.kstar P) : u ++ v ++ (c ++ r) ∈ KStar.kstar P := by
  rw [Language.mem_kstar] at hu hr ⊢
  obtain ⟨Lu, rfl, hLu⟩ := hu
  obtain ⟨Lr, rfl, hLr⟩ := hr
  refine ⟨Lu ++ [v ++ c] ++ Lr, by simp, ?_⟩
  intro y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with (hy | rfl) | hy
  · exact hLu y hy
  · exact hvc
  · exact hLr y hy

def starG (P : Language α) (T : Set (Language α)) : Language α :=
  {x | ∃ B ∈ T, x ∈ B * KStar.kstar P}

lemma fin_star (P : Language α) (hP : (Set.range P.leftQuotient).Finite) :
    (Set.range (KStar.kstar P).leftQuotient).Finite := by
  apply fin_of_sub ((hP.finite_subsets.image (starG P)).insert (KStar.kstar P))
  intro w
  by_cases hw : w = []
  · left; subst hw; rfl
  right
  refine ⟨{B | ∃ u v, u ∈ KStar.kstar P ∧ v ≠ [] ∧ u ++ v = w ∧ B = P.leftQuotient v}, ?_, ?_⟩
  · rintro _ ⟨u, v, -, -, -, rfl⟩; exact ⟨v, rfl⟩
  ext x
  simp only [starG, Set.mem_setOf_eq, lq_mem, Language.mem_mul]
  constructor
  · rintro ⟨B, ⟨u, v, hu, hv, rfl, rfl⟩, c, hc, r, hr, rfl⟩
    have := star_compose P u v c r hu hc hr
    simpa [List.append_assoc] using this
  · intro h
    rw [Language.mem_kstar] at h
    obtain ⟨L, hL, hLP⟩ := h
    obtain ⟨u, v, c, r, hu, hv, huv, hvc, hr, hx⟩ := star_decomp P L w x hw hL hLP
    exact ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, c, hvc, r, hr, hx.symm⟩

lemma fin_regex : ∀ R : RegularExpression α, (Set.range R.matches'.leftQuotient).Finite
  | RegularExpression.zero => fin_zero
  | RegularExpression.epsilon => fin_one
  | RegularExpression.char a => fin_single a
  | RegularExpression.plus p q => fin_add _ _ (fin_regex p) (fin_regex q)
  | RegularExpression.comp p q => fin_mul _ _ (fin_regex p) (fin_regex q)
  | RegularExpression.star p => fin_star _ (fin_regex p)

end AHU93Aux

open AHU93Aux in
def ahuOfDFA {I σ : Type} (M : DFA I σ) : NDFA I σ where
  δ s a := match a with
    | none => ∅
    | some b => {M.step s b}
  s₀ := M.start
  F := M.accept

lemma ahu_reaches {I σ : Type} (M : DFA I σ) :
    ∀ (w : List I) (s t : σ), (ahuOfDFA M).Reaches (s, w) (t, []) ↔ t = M.evalFrom s w := by
  intro w
  induction w with
  | nil =>
    intro s t
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, -⟩
      · simp at h; rw [h]; rfl
      · rcases hz with ⟨h1, -⟩ | ⟨a, -, h2⟩
        · exact absurd h1 (by simp [ahuOfDFA])
        · simp at h2
    · rintro rfl; exact Relation.ReflTransGen.refl
  | cons a w ih =>
    intro s t
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, hr⟩
      · simp at h
      · obtain ⟨z1, z2⟩ := z
        rcases hz with ⟨h1, -⟩ | ⟨b, hb, h2⟩
        · exact absurd h1 (by simp [ahuOfDFA])
        · simp only [List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          simp only [ahuOfDFA, Set.mem_singleton_iff] at hb
          subst hb
          exact (ih _ _).1 hr
    · intro h
      refine Relation.ReflTransGen.head (b := (M.step s a, w)) ?_ ((ih _ _).2 h)
      right; exact ⟨a, by simp [ahuOfDFA], rfl⟩

theorem solution {I : Type} [Fintype I] (L : Language I) (hL : AHU.Automata.IsRegular L) :
    ∃ (S : Type) (_ : Fintype S) (M : NDFA I S), M.IsDFA ∧ M.language = L := by
  obtain ⟨R, rfl⟩ := hL
  obtain ⟨σ, hσ, M, hM⟩ :=
    Language.IsRegular.of_finite_range_leftQuotient (AHU93Aux.fin_regex R)
  refine ⟨σ, hσ, ahuOfDFA M, ⟨fun s => rfl, fun s a => by simp [ahuOfDFA]⟩, ?_⟩
  rw [← hM]
  ext w
  simp only [NDFA.language, Set.mem_setOf_eq, DFA.mem_accepts]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [(ahu_reaches M w _ s).1 h] at hs; exact hs
  · intro h
    exact ⟨_, h, (ahu_reaches M w _ _).2 rfl⟩
