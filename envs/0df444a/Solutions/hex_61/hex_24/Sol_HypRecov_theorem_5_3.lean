-- Prove2me | solution 1 for HypRecov.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:15.832563+00:00
-- url     : https://prove2.me/submissions/891692ce-0aef-4f62-8491-add94a7583f3

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection
import Definitions.hex_ba.hex_f1.Def_HypRecov_Safe
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_96.hex_5e.Def_HypRecov_heavyCore
import Definitions.hex_f2.hex_50.Def_HypRecov_ProcStep
import Theorems.hex_ed.hex_56.Thm_HypRecov_lemma_5_1
import Theorems.hex_de.hex_6a.Thm_HypRecov_lemma_5_2

open HypRecov

namespace HypRecov.FF

/-- Number of distinct labels of a labelling of `Fin n`. -/
def nlab {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) : ℕ := (Finset.univ.image f).card

lemma nlab_le {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) : nlab f ≤ n := by
  unfold nlab
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f)

lemma one_le_nlab {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) (hn : 1 ≤ n) :
    1 ≤ nlab f := by
  unfold nlab
  apply Finset.card_pos.2
  exact ⟨f ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- A coarser labelling has at most as many labels, and strictly fewer if two labels are fused. -/
lemma nlab_factor {n : ℕ} {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : Fin n → β) (g : Fin n → γ) (h : ∀ u v, f u = f v → g u = g v) :
    nlab g ≤ nlab f ∧ ((∃ a b, f a ≠ f b ∧ g a = g b) → nlab g < nlab f) := by
  rcases isEmpty_or_nonempty (Fin n) with hE | hN
  · refine ⟨?_, fun ⟨a, _⟩ => isEmptyElim a⟩
    simp [nlab, Finset.univ_eq_empty]
  · let φ : β → γ := fun y => g (Function.invFun f y)
    have hφ : ∀ u, φ (f u) = g u := fun u => h _ _ (Function.invFun_eq ⟨u, rfl⟩)
    have himg : Finset.univ.image g = (Finset.univ.image f).image φ := by
      rw [Finset.image_image]; congr 1; funext u; exact (hφ u).symm
    refine ⟨?_, ?_⟩
    · unfold nlab; rw [himg]; exact Finset.card_image_le
    · rintro ⟨a, b, hab, hg⟩
      unfold nlab; rw [himg]
      apply lt_of_le_of_ne Finset.card_image_le
      intro heq
      rw [Finset.card_image_iff] at heq
      exact hab (heq (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
        (by simp only [hφ]; exact hg))

lemma numBlocks_eq {n : ℕ} (P : Fin n → Fin n) : numBlocks P = nlab P := rfl

/-- Number of components of the two-section of a layer. -/
noncomputable def ncomp {n : ℕ} (L : Finset (Finset (Fin n))) : ℕ := by
  classical exact nlab (twoSection L).connectedComponentMk

lemma ncomp_le {n : ℕ} (L : Finset (Finset (Fin n))) : ncomp L ≤ n := by
  classical
  unfold ncomp; convert nlab_le (twoSection L).connectedComponentMk

lemma one_le_ncomp {n : ℕ} (L : Finset (Finset (Fin n))) (hn : 1 ≤ n) : 1 ≤ ncomp L := by
  classical
  unfold ncomp; convert one_le_nlab (twoSection L).connectedComponentMk hn

lemma twoSection_mono {n : ℕ} {L L' : Finset (Finset (Fin n))} (h : L ⊆ L') :
    twoSection L ≤ twoSection L' := by
  intro u v huv
  obtain ⟨hne, e, he, hu, hv⟩ := huv
  exact ⟨hne, e, h he, hu, hv⟩

/-- Inserting an edge whose vertices meet two components strictly reduces the component count. -/
lemma ncomp_insert_lt {n : ℕ} (L : Finset (Finset (Fin n))) (e : Finset (Fin n))
    (h : ∃ u ∈ e, ∃ v ∈ e, ¬ (twoSection L).Reachable u v) :
    ncomp (insert e L) < ncomp L := by
  classical
  unfold ncomp
  have := (nlab_factor (twoSection L).connectedComponentMk
    (twoSection (insert e L)).connectedComponentMk (by
      intro u v huv
      rw [SimpleGraph.ConnectedComponent.eq] at huv ⊢
      exact huv.mono (twoSection_mono (Finset.subset_insert _ _)))).2
  convert this ?_
  obtain ⟨u, hu, v, hv, hnr⟩ := h
  refine ⟨u, v, ?_, ?_⟩
  · rw [Ne, SimpleGraph.ConnectedComponent.eq]; exact hnr
  · rw [SimpleGraph.ConnectedComponent.eq]
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨huv, e, Finset.mem_insert_self _ _, hu, hv⟩

/-- If every one of `k` pairwise disjoint layers of original edges connects `a ∈ S` to `b ∉ S`,
then `S` has cut value at least `k`. -/
lemma cut_ge_of_layers {n k : ℕ} (E : Finset (Finset (Fin n)))
    (layers : Fin k → Finset (Finset (Fin n))) (hsub : ∀ i, layers i ⊆ E)
    (hdisj : ∀ i j, i ≠ j → Disjoint (layers i) (layers j)) (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) (hb : b ∉ S) (hr : ∀ j, (twoSection (layers j)).Reachable a b) :
    k ≤ cut E S := by
  have hex : ∀ j, ∃ f ∈ layers j, f ∈ bdry E S := by
    intro j
    obtain ⟨p⟩ := hr j
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set (Fin n)) ha hb
    obtain ⟨-, f, hf, h1, h2⟩ := d.adj
    refine ⟨f, hf, ?_⟩
    unfold bdry
    rw [Finset.mem_filter]
    exact ⟨hsub j hf, ⟨d.fst, Finset.mem_inter.2 ⟨h1, hd1⟩⟩,
      ⟨d.snd, Finset.mem_sdiff.2 ⟨h2, hd2⟩⟩⟩
  choose F hF hF' using hex
  unfold cut
  have : (Finset.univ : Finset (Fin k)).card ≤ (bdry E S).card := by
    apply Finset.card_le_card_of_injOn F
    · intro j _; exact hF' j
    · intro i _ j _ hij
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj i j hne) (hF i) (hij ▸ hF j)
  simpa using this

/-- The invariant of the layered process. -/
structure Inv {n k : ℕ} (E : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n) (s : ProcState n k) :
    Prop where
  safe : Safe E k s.P
  coars : Coarsens P₀ s.P
  sub : s.D ⊆ E
  union : s.D = Finset.univ.biUnion s.layers
  acc : s.acc = s.D.card
  disj : ∀ i j, i ≠ j → Disjoint (s.layers i) (s.layers j)
  lay : ∀ i, (s.layers i).card + ncomp (s.layers i) ≤ n
  mrg : s.mrg + numBlocks s.P ≤ numBlocks P₀

lemma inv_init {n k : ℕ} (E : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n)
    (hP₀ : Safe E k P₀) : Inv E P₀ (initState (k := k) P₀) where
  safe := hP₀
  coars := fun _ _ h => h
  sub := Finset.empty_subset _
  union := by ext x; simp [initState]
  acc := rfl
  disj := fun _ _ _ => Finset.disjoint_empty_left _
  lay := fun _ => by simpa [initState] using ncomp_le (∅ : Finset (Finset (Fin n)))
  mrg := by simp [initState]

lemma layer_sub {n k : ℕ} {E : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n}
    {s : ProcState n k} (hs : Inv E P₀ s) (i : Fin k) : s.layers i ⊆ s.D := by
  rw [hs.union]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)

lemma inv_step {n k : ℕ} (E : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n)
    (s t : ProcState n k) (hs : Inv E P₀ s) (hst : ProcStep E k s t) : Inv E P₀ t := by
  cases hst with
  | accept e i heE heD hspan hmeet hprev =>
    have heL : ∀ j, e ∉ s.layers j := fun j h => heD (layer_sub hs j h)
    refine ⟨hs.safe, hs.coars, ?_, ?_, ?_, ?_, ?_, hs.mrg⟩
    · exact Finset.insert_subset heE hs.sub
    · ext x
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rw [hs.union]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨j, hj⟩)
        · exact ⟨i, by simp⟩
        · refine ⟨j, ?_⟩
          by_cases hji : j = i
          · subst hji; simp [hj]
          · rw [Function.update_of_ne hji]; exact hj
      · rintro ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, Finset.mem_insert] at hj
          rcases hj with h | h
          · exact Or.inl h
          · exact Or.inr ⟨j, h⟩
        · rw [Function.update_of_ne hji] at hj; exact Or.inr ⟨j, hj⟩
    · simp only
      rw [Finset.card_insert_of_notMem heD, hs.acc]
    · intro a b hab
      simp only
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
        exact Finset.disjoint_insert_left.2 ⟨heL b, hs.disj a b hab⟩
      · by_cases hb : b = i
        · subst hb
          rw [Function.update_self, Function.update_of_ne ha]
          exact Finset.disjoint_insert_right.2 ⟨heL a, hs.disj a b hab⟩
        · rw [Function.update_of_ne ha, Function.update_of_ne hb]
          exact hs.disj a b hab
    · intro j
      simp only
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self, Finset.card_insert_of_notMem (heL j)]
        have h1 := ncomp_insert_lt (s.layers j) e hmeet
        have h2 := hs.lay j
        omega
      · rw [Function.update_of_ne hji]; exact hs.lay j
  | reject e P' heE heD hspan hall hmerge =>
    refine ⟨?_, ?_, hs.sub, hs.union, hs.acc, hs.disj, hs.lay, ?_⟩
    · intro S hS u v huv
      rcases (hmerge u v).1 huv with h | ⟨⟨a, ha, hau⟩, ⟨b, hb, hbv⟩⟩
      · exact hs.safe S hS u v h
      · have h1 := hs.safe S hS a u hau
        have h2 := hs.safe S hS b v hbv
        have hsub : ∀ j, s.layers j ⊆ E := fun j => (layer_sub hs j).trans hs.sub
        have hab : a ∈ S ↔ b ∈ S := by
          constructor
          · intro haS
            by_contra hbS
            have := cut_ge_of_layers E s.layers hsub hs.disj S a b haS hbS
              (fun j => hall j a ha b hb)
            omega
          · intro hbS
            by_contra haS
            have := cut_ge_of_layers E s.layers hsub hs.disj S b a hbS haS
              (fun j => hall j b hb a ha)
            omega
        rw [← h1, ← h2]; exact hab
    · intro u v huv
      exact (hmerge u v).2 (Or.inl (hs.coars u v huv))
    · simp only
      have hlt := (nlab_factor s.P P' (fun u v h => (hmerge u v).2 (Or.inl h))).2 (by
        obtain ⟨u, hu, v, hv, huv⟩ := hspan
        exact ⟨u, v, huv, (hmerge u v).2 (Or.inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩)⟩)
      have := hs.mrg
      simp only [numBlocks_eq] at this ⊢
      omega
  | merge P' hc hsafe =>
    refine ⟨hsafe, fun u v h => hc u v (hs.coars u v h), hs.sub, hs.union, hs.acc, hs.disj,
      hs.lay, ?_⟩
    simp only
    have hle := (nlab_factor s.P P' hc).1
    have := hs.mrg
    by_cases h : numBlocks P' < numBlocks s.P
    · rw [if_pos h]; simp only [numBlocks_eq] at this h ⊢; omega
    · rw [if_neg h]; simp only [numBlocks_eq] at this h ⊢; omega

lemma inv_reach {n k : ℕ} (E : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n)
    (hP₀ : Safe E k P₀) (s : ProcState n k)
    (h : Relation.ReflTransGen (ProcStep E k) (initState P₀) s) : Inv E P₀ s := by
  induction h with
  | refl => exact inv_init E P₀ hP₀
  | tail _ hst ih => exact inv_step E P₀ _ _ ih hst

/-- Part (i) of Theorem 5.3 (no hypotheses on `r`, `k` needed). -/
theorem part1 {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ)
    (P₀ : Fin n → Fin n) (hP₀ : Safe E k P₀) :
    ∀ s : ProcState n k, Relation.ReflTransGen (ProcStep E k) (initState P₀) s →
      Safe E k s.P ∧ Coarsens P₀ s.P ∧ s.D ⊆ E ∧ s.D = Finset.univ.biUnion s.layers ∧
        s.acc = s.D.card ∧ s.acc ≤ k * (n - 1) ∧ s.mrg ≤ n - 1 := by
  intro s hreach
  have hs := inv_reach E P₀ hP₀ s hreach
  refine ⟨hs.safe, hs.coars, hs.sub, hs.union, hs.acc, ?_, ?_⟩
  · have hcard : ∀ i, (s.layers i).card ≤ n - 1 := by
      intro i
      have h1 := hs.lay i
      rcases Nat.eq_zero_or_pos n with hn | hn
      · omega
      · have := one_le_ncomp (s.layers i) hn; omega
    rw [hs.acc, hs.union]
    calc (Finset.univ.biUnion s.layers).card ≤ ∑ i, (s.layers i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, (n - 1) := Finset.sum_le_sum (fun i _ => hcard i)
      _ = k * (n - 1) := by simp
  · have h1 := hs.mrg
    have h2 : numBlocks P₀ ≤ n := nlab_le P₀
    rcases Nat.eq_zero_or_pos n with hn | hn
    · omega
    · have := one_le_nlab s.P hn
      rw [numBlocks_eq] at h1
      omega

/-- Part (ii) of Theorem 5.3, from Lemmas 5.1 and 5.2. -/
theorem part2 {n : ℕ} (E : Finset (Finset (Fin n))) (r k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (P₀ : Fin n → Fin n) (hP₀ : Safe E k P₀) :
    ∀ (D : Finset (Finset (Fin n))) (P : Fin n → Fin n), D ⊆ E → Coarsens P₀ P → Safe E k P →
      CompletionTerminal r (E \ D) P₀ P (Mpow k) →
      ∀ S : Finset (Fin n), cut E S < k → (bdry (E \ D) S).Nonempty →
        ∃ A : Finset (Fin n), (A = S ∨ A = Sᶜ) ∧
          frontier (E \ D) S A = heavyCore (E \ D) S (Mpow k) ∩ A ∧
          1 ≤ (frontier (E \ D) S A).card ∧ (frontier (E \ D) S A).card < r ∧
          (twoSection (E \ D)).IsClique (frontier (E \ D) S A : Set (Fin n)) := by
  intro D P hD _hcoars hsafe hterm S hS hF
  obtain ⟨_, hZ1, hZ2, hcl, hmem, _⟩ := lemma_5_1 E D r k hr hk hE hD P₀ hP₀ S hS
  have hZlt : (heavyCore (E \ D) S (Mpow k)).card < 2 * r := by
    have : ((heavyCore (E \ D) S (Mpow k)).card : ℝ) < 2 * r := lt_of_le_of_lt hZ1 hZ2
    exact_mod_cast this
  have hsplit : (heavyCore (E \ D) S (Mpow k) ∩ S).card +
      (heavyCore (E \ D) S (Mpow k) ∩ Sᶜ).card = (heavyCore (E \ D) S (Mpow k)).card := by
    rw [← Finset.sdiff_eq_inter_compl]; exact Finset.card_inter_add_card_sdiff _ _
  have hMpos : 1 ≤ Mpow k := Nat.one_le_two_pow
  -- the generic argument for a shore with small core part
  have key : ∀ A : Finset (Fin n), (A = S ∨ A = Sᶜ) →
      (heavyCore (E \ D) S (Mpow k) ∩ A).card < r →
      frontier (E \ D) S A = heavyCore (E \ D) S (Mpow k) ∩ A ∧
          1 ≤ (frontier (E \ D) S A).card ∧ (frontier (E \ D) S A).card < r ∧
          (twoSection (E \ D)).IsClique (frontier (E \ D) S A : Set (Fin n)) := by
    intro A hA hZA
    have hin : ∀ e ∈ bdry (E \ D) S, ∀ x ∈ e, x ∈ A → x ∈ heavyCore (E \ D) S (Mpow k) := by
      intro e he x hx hxA
      by_contra hxZ
      apply hterm e
      have hT := (lemma_5_2 E D r k hr hk hE hD P₀ hP₀ S hS A hA hZA e he ⟨x, hx, hxA, hxZ⟩).1
      have hav := (hmem e he A hA x hx hxZ hxA).1
      have heJ : e ∈ E \ D := (Finset.mem_filter.1 he).1
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (Finset.mem_filter.1 he).2
      rw [Finset.mem_inter] at hu
      rw [Finset.mem_sdiff] at hv
      refine ⟨heJ, hav, hT, u, hu.1, v, hv.1, ?_⟩
      intro hPuv
      exact hv.2 ((hsafe S hS u v hPuv).1 hu.2)
    have hfr : frontier (E \ D) S A = heavyCore (E \ D) S (Mpow k) ∩ A := by
      ext v
      unfold frontier
      rw [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hvA, e, he, hve⟩
        exact ⟨hin e he v hve hvA, hvA⟩
      · rintro ⟨hvZ, hvA⟩
        refine ⟨hvA, ?_⟩
        unfold heavyCore at hvZ
        rw [Finset.mem_filter] at hvZ
        have hpos : 0 < ((bdry (E \ D) S).filter (fun e => v ∈ e)).card := by
          have := hvZ.2; omega
        obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
        rw [Finset.mem_filter] at he
        exact ⟨e, he.1, he.2⟩
    refine ⟨hfr, ?_, ?_, ?_⟩
    · obtain ⟨e, he⟩ := hF
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (Finset.mem_filter.1 he).2
      rw [Finset.mem_inter] at hu
      rw [Finset.mem_sdiff] at hv
      apply Finset.card_pos.2
      rcases hA with rfl | rfl
      · exact ⟨u, by unfold frontier; rw [Finset.mem_filter]; exact ⟨hu.2, e, he, hu.1⟩⟩
      · exact ⟨v, by
          unfold frontier; rw [Finset.mem_filter, Finset.mem_compl]; exact ⟨hv.2, e, he, hv.1⟩⟩
    · rw [hfr]; exact hZA
    · rw [hfr]
      exact hcl.subset (by
        intro x hx
        exact (Finset.mem_inter.1 (Finset.mem_coe.1 hx)).1)
  by_cases hSsmall : (heavyCore (E \ D) S (Mpow k) ∩ S).card < r
  · exact ⟨S, Or.inl rfl, key S (Or.inl rfl) hSsmall⟩
  · exact ⟨Sᶜ, Or.inr rfl, key Sᶜ (Or.inr rfl) (by omega)⟩

end HypRecov.FF

theorem solution {n : ℕ} (E : Finset (Finset (Fin n))) (r k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (P₀ : Fin n → Fin n) (hP₀ : Safe E k P₀) :
    (∀ s : ProcState n k, Relation.ReflTransGen (ProcStep E k) (initState P₀) s →
      Safe E k s.P ∧ Coarsens P₀ s.P ∧ s.D ⊆ E ∧ s.D = Finset.univ.biUnion s.layers ∧
        s.acc = s.D.card ∧ s.acc ≤ k * (n - 1) ∧ s.mrg ≤ n - 1) ∧
    ∀ (D : Finset (Finset (Fin n))) (P : Fin n → Fin n), D ⊆ E → Coarsens P₀ P → Safe E k P →
      CompletionTerminal r (E \ D) P₀ P (Mpow k) →
      ∀ S : Finset (Fin n), cut E S < k → (bdry (E \ D) S).Nonempty →
        ∃ A : Finset (Fin n), (A = S ∨ A = Sᶜ) ∧
          frontier (E \ D) S A = heavyCore (E \ D) S (Mpow k) ∩ A ∧
          1 ≤ (frontier (E \ D) S A).card ∧ (frontier (E \ D) S A).card < r ∧
          (twoSection (E \ D)).IsClique (frontier (E \ D) S A : Set (Fin n)) :=
  ⟨HypRecov.FF.part1 E k P₀ hP₀, HypRecov.FF.part2 E r k hr hk hE P₀ hP₀⟩
