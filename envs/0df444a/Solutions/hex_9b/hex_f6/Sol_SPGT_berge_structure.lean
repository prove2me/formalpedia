-- Prove2me | solution 1 for SPGT.berge_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:54:17.628125+00:00
-- url     : https://prove2.me/submissions/f71fef3e-1a2b-4eb8-87ad-8214e5469902

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_f8.hex_a9.Def_StrongPerfectGraph_EvenPrism_Prism
import Theorems.hex_2b.hex_85.Thm_StrongPerfectGraph_EvenPrism_prism_paths_same_parity
import Theorems.hex_76.hex_e1.Thm_SPGT_crst_5_1
import Theorems.hex_01.hex_6c.Thm_SPGT_crst_5_2
import Theorems.hex_6b.hex_b9.Thm_SPGT_crst_9_6
import Theorems.hex_d7.hex_0c.Thm_SPGT_crst_10_6
import Theorems.hex_10.hex_6f.Thm_SPGT_crst_13_4
import Theorems.hex_2a.hex_ea.Thm_SPGT_crst_14_3
import Theorems.hex_55.hex_6c.Thm_SPGT_crst_16_3

open StrongPerfectGraph.Main SPGT

theorem gl_head_last_ne {V : Type*} {p : List V} (hp : p.Nodup) {u v : V}
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hodd : Odd (p.length - 1)) : u ≠ v := by
  rintro rfl
  match p, hp, hu, hv, hodd with
  | [], _, hu, _, _ => simp at hu
  | [a], _, _, _, hodd => simp at hodd
  | a :: b :: t, hp, hu, hv, _ =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.getLast?_cons_cons] at hv
    have hmem : a ∈ b :: t := List.mem_of_getLast? hv
    exact (List.nodup_cons.mp hp).1 hmem

theorem gl_bsp_compl {V : Type*} {G : SimpleGraph V} (h : AdmitsBalancedSkewPartition Gᶜ) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨A, B, ⟨hd, hu, hA, hB⟩, h1, h2⟩ := h
  rw [compl_compl] at hB
  refine ⟨B, A, ⟨hd.symm, by rw [Set.union_comm]; exact hu, hB, hA⟩, ?_, ?_⟩
  · intro p u v hp hodd hh hl huA hvA hnadj hint
    refine h2 p u v (by rw [compl_compl]; exact hp) hodd hh hl huA hvA ?_ hint
    rw [SimpleGraph.compl_adj]
    exact ⟨gl_head_last_ne hp.2.1 hh hl hodd, hnadj⟩
  · intro p u v hp hodd hh hl huB hvB hadj hint
    refine h1 p u v hp hodd hh hl huB hvB ?_ hint
    rw [SimpleGraph.compl_adj]
    exact fun h => h.2 hadj

theorem gl_mjoin_compl {V : Type*} {G : SimpleGraph V} (h : IsMJoin Gᶜ) : IsMJoin G := by
  obtain ⟨A, B, hA, hB, hd, hab, hba, hout, c1, c2, c3, c4⟩ := h
  have nab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb e => Set.disjoint_left.mp hd ha (e ▸ hb)
  have key : ∀ (X : Set V) v, v ∉ X →
      (IsCompleteTo Gᶜ v X ↔ IsAnticompleteTo G v X) ∧
      (IsAnticompleteTo Gᶜ v X ↔ IsCompleteTo G v X) := by
    intro X v hv
    constructor
    · constructor
      · intro hc x hx; exact ((SimpleGraph.compl_adj _ _ _).mp (hc x hx)).2
      · intro hc x hx; rw [SimpleGraph.compl_adj]
        exact ⟨fun e => hv (e ▸ hx), hc x hx⟩
    · constructor
      · intro hc x hx; by_contra hn
        exact hc x hx ((SimpleGraph.compl_adj _ _ _).mpr ⟨fun e => hv (e ▸ hx), hn⟩)
      · intro hc x hx hh; exact ((SimpleGraph.compl_adj _ _ _).mp hh).2 (hc x hx)
  refine ⟨A, B, hA, hB, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨b, hb, h1⟩, ⟨b', hb', h2⟩⟩ := hab a ha
    refine ⟨⟨b', hb', ?_⟩, ⟨b, hb, ?_⟩⟩
    · by_contra hn; exact h2 ((SimpleGraph.compl_adj _ _ _).mpr ⟨nab a ha b' hb', hn⟩)
    · exact ((SimpleGraph.compl_adj _ _ _).mp h1).2
  · intro b hb
    obtain ⟨⟨a, ha, h1⟩, ⟨a', ha', h2⟩⟩ := hba b hb
    refine ⟨⟨a', ha', ?_⟩, ⟨a, ha, ?_⟩⟩
    · by_contra hn; exact h2 ((SimpleGraph.compl_adj _ _ _).mpr ⟨(nab a' ha' b hb).symm, hn⟩)
    · exact ((SimpleGraph.compl_adj _ _ _).mp h1).2
  · intro v hvA hvB
    obtain ⟨o1, o2⟩ := hout v hvA hvB
    rw [(key A v hvA).1, (key A v hvA).2] at o1
    rw [(key B v hvB).1, (key B v hvB).2] at o2
    exact ⟨o1.symm, o2.symm⟩
  · obtain ⟨v, hvA, hvB, x, y⟩ := c4
    exact ⟨v, hvA, hvB, (key A v hvA).2.mp x, (key B v hvB).2.mp y⟩
  · obtain ⟨v, hvA, hvB, x, y⟩ := c3
    exact ⟨v, hvA, hvB, (key A v hvA).2.mp x, (key B v hvB).1.mp y⟩
  · obtain ⟨v, hvA, hvB, x, y⟩ := c2
    exact ⟨v, hvA, hvB, (key A v hvA).1.mp x, (key B v hvB).2.mp y⟩
  · obtain ⟨v, hvA, hvB, x, y⟩ := c1
    exact ⟨v, hvA, hvB, (key A v hvA).1.mp x, (key B v hvB).1.mp y⟩

theorem gl_lgb_of_iso {V W : Type*} [Fintype W] {G : SimpleGraph V} (H : SimpleGraph W)
    (hH : H.IsBipartite) (e : G ≃g H.lineGraph) : IsLineGraphOfBipartite G := by
  let eq := Fintype.equivFin W
  let φ : H ≃g H.map eq.toEmbedding := SimpleGraph.Iso.map eq H
  refine ⟨Fintype.card W, H.map eq.toEmbedding, ?_, ⟨e.trans φ.lineGraph⟩⟩
  obtain ⟨c⟩ := hH
  exact ⟨c.comp φ.symm.toHom⟩

def glR (a b : Fin 8) : Prop :=
  (a.val = 0 ∧ 2 ≤ b.val ∧ b.val ≤ 4) ∨ (a.val = 1 ∧ 5 ≤ b.val) ∨
    (2 ≤ a.val ∧ a.val ≤ 4 ∧ b.val = a.val + 3)

instance : DecidableRel glR := fun a b => by unfold glR; infer_instance

def glH : SimpleGraph (Fin 8) where
  Adj a b := glR a b ∨ glR b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by unfold glR at h; omega⟩

instance : DecidableRel glH.Adj := fun a b => by unfold glH; dsimp only; infer_instance

def glg1 (p : Fin 3 × Fin 3) : Fin 8 :=
  if p.2.val = 0 then 0 else if p.2.val = 1 then ⟨2 + p.1.val, by omega⟩ else ⟨5 + p.1.val, by omega⟩

def glg2 (p : Fin 3 × Fin 3) : Fin 8 :=
  if p.2.val = 0 then ⟨2 + p.1.val, by omega⟩ else if p.2.val = 1 then ⟨5 + p.1.val, by omega⟩ else 1

def glMb (p q : Fin 3 × Fin 3) : Prop :=
  p ≠ q ∧ ((p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.1 ≠ q.1 ∧ ((p.2.val = 0 ∧ q.2.val = 0) ∨ (p.2.val = 2 ∧ q.2.val = 2))))

instance : DecidableRel glMb := fun p q => by unfold glMb; infer_instance

theorem gl_adj12 : ∀ p : Fin 3 × Fin 3, glH.Adj (glg1 p) (glg2 p) := by decide

theorem gl_inj : ∀ p q : Fin 3 × Fin 3,
    (glg1 p = glg1 q ∧ glg2 p = glg2 q) ∨ (glg1 p = glg2 q ∧ glg2 p = glg1 q) → p = q := by
  decide

theorem gl_surj : ∀ a b : Fin 8, glH.Adj a b →
    ∃ p, (glg1 p = a ∧ glg2 p = b) ∨ (glg1 p = b ∧ glg2 p = a) := by decide

theorem gl_ladj : ∀ p q : Fin 3 × Fin 3,
    (p ≠ q ∧ ∃ v : Fin 8, (v = glg1 p ∨ v = glg2 p) ∧ (v = glg1 q ∨ v = glg2 q)) ↔ glMb p q := by
  decide

theorem gl_bip : glH.IsBipartite := by
  have key : ∀ a b : Fin 8, glH.Adj a b →
      (if a.val = 0 ∨ 5 ≤ a.val then (0 : Fin 2) else 1) ≠
        (if b.val = 0 ∨ 5 ≤ b.val then (0 : Fin 2) else 1) := by decide
  exact ⟨SimpleGraph.Coloring.mk (fun a => if a.val = 0 ∨ 5 ≤ a.val then (0 : Fin 2) else 1)
    (fun {a b} h => key a b h)⟩

def glk (p : Fin 3 × Fin 3) : glH.edgeSet := ⟨s(glg1 p, glg2 p), gl_adj12 p⟩

theorem glk_bij : Function.Bijective glk := by
  constructor
  · intro p q h
    have h' : s(glg1 p, glg2 p) = s(glg1 q, glg2 q) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    exact gl_inj p q h'
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
    obtain ⟨p, hp⟩ := gl_surj a b he
    refine ⟨p, Subtype.ext ?_⟩
    simp only [glk]
    rw [Sym2.eq_iff]; exact hp

theorem glk_adj (p q : Fin 3 × Fin 3) : glH.lineGraph.Adj (glk p) (glk q) ↔ glMb p q := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, ← gl_ladj]
  simp only [glk, ne_eq, Subtype.mk.injEq, Sym2.mem_iff]
  constructor
  · rintro ⟨h1, v, h2, h3⟩
    exact ⟨fun h => h1 (by rw [h]), v, h2, h3⟩
  · rintro ⟨h1, v, h2, h3⟩
    exact ⟨fun h => h1 (gl_inj p q (Sym2.eq_iff.mp (congrArg Subtype.val h))), v, h2, h3⟩

theorem gl_nine {V : Type*} [Fintype V] {G : SimpleGraph V} (h : IsNineVertexEvenPrism G) :
    IsLineGraphOfBipartite G := by
  obtain ⟨hcard, P, ⟨⟨hpath, hdisj, hadj⟩, heven⟩, hcov⟩ := h
  have hlen3 : ∀ i, 3 ≤ (P i).length := by
    intro i
    have h2 := (hpath i).2
    obtain ⟨k, hk⟩ := heven i
    omega
  let f : Fin 3 × Fin 3 → V := fun p => (P p.1)[p.2.val]'(by have := hlen3 p.1; omega)
  have fmem : ∀ p, f p ∈ P p.1 := fun p => List.getElem_mem _
  have finj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hst
    by_cases hij : i = j
    · subst hij
      have := (List.Nodup.getElem_inj_iff (hpath i).1.2.1).mp hst
      simp only [Prod.mk.injEq, true_and]; exact Fin.ext this
    · exact absurd (by rw [hst]; exact fmem (j, t)) (hdisj i j hij _ (fmem (i, s)))
  have fbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨finj, by simp [hcard]⟩
  have hlen : ∀ i, (P i).length = 3 := by
    intro i
    by_contra hne
    have h4 : 3 < (P i).length := by have := hlen3 i; omega
    obtain ⟨⟨j, t⟩, hjt⟩ := fbij.2 ((P i)[3])
    have hj : j = i := by
      by_contra hji
      exact hdisj j i hji _ (fmem (j, t)) (by rw [hjt]; exact List.getElem_mem _)
    subst hj
    have := (List.Nodup.getElem_inj_iff (hpath j).1.2.1).mp hjt
    omega
  have hhead : ∀ i (s : Fin 3) x, x = f (i, s) → ((P i).head? = some x ↔ s.val = 0) := by
    intro i s x hx
    subst hx
    rw [List.head?_eq_getElem?]
    simp only [f]
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega), Option.some.injEq]
    rw [List.Nodup.getElem_inj_iff (hpath i).1.2.1]; omega
  have hlast : ∀ i (s : Fin 3) x, x = f (i, s) → ((P i).getLast? = some x ↔ s.val = 2) := by
    intro i s x hx
    subst hx
    rw [List.getLast?_eq_getElem?]
    simp only [f]
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega), Option.some.injEq]
    rw [List.Nodup.getElem_inj_iff (hpath i).1.2.1, hlen]; omega
  have fadj : ∀ p q, G.Adj (f p) (f q) ↔ glMb p q := by
    rintro ⟨i, s⟩ ⟨j, t⟩
    unfold glMb
    by_cases hij : i = j
    · subst hij
      have h := (hpath i).1.2.2 ⟨s.val, by rw [hlen]; exact s.2⟩ ⟨t.val, by rw [hlen]; exact t.2⟩
      simp only [List.get_eq_getElem] at h
      change G.Adj (f (i, s)) (f (i, t)) ↔ _ at h
      rw [h]
      simp only [ne_eq, Prod.mk.injEq, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · intro h'; refine ⟨fun e => ?_, h'⟩; subst e; omega
      · exact fun h' => h'.2
    · rw [hadj i j hij _ (fmem (i, s)) _ (fmem (j, t)), hhead i s _ rfl, hhead j t _ rfl,
        hlast i s _ rfl, hlast j t _ rfl]
      simp only [ne_eq, Prod.mk.injEq, hij, false_and, not_false_eq_true, true_and, false_or]
  let F : Fin 3 × Fin 3 ≃ V := Equiv.ofBijective f fbij
  let K : Fin 3 × Fin 3 ≃ glH.edgeSet := Equiv.ofBijective glk glk_bij
  refine gl_lgb_of_iso glH gl_bip ⟨F.symm.trans K, ?_⟩
  intro a b
  obtain ⟨p, rfl⟩ := F.surjective a
  obtain ⟨q, rfl⟩ := F.surjective b
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change glH.lineGraph.Adj (glk p) (glk q) ↔ G.Adj (f p) (f q)
  rw [glk_adj, fadj]

theorem gl_berge_compl {V : Type*} {G : SimpleGraph V} (h : IsBerge G) : IsBerge Gᶜ := by
  refine ⟨h.2, ?_⟩
  rw [compl_compl]; exact h.1

theorem gl_lk33 {V : Type*} {G : SimpleGraph V} (h : IsLK33 G) : IsLineGraphOfBipartite G := by
  obtain ⟨e⟩ := h
  refine gl_lgb_of_iso K33 ?_ e
  refine ⟨SimpleGraph.Coloring.mk (fun x => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) x) ?_⟩
  rintro (a | a) (b | b) hab <;> simp_all [K33]

theorem gl_long_split {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsBerge G) {P : Fin 3 → List V} (hP : IsLongPrism G P) :
    ContainsEvenPrism G ∨ ContainsLongOddPrism G := by
  obtain ⟨⟨hpath, hdisj, hadj⟩, hlong⟩ := hP
  have hne : ∀ i, 0 < (P i).length := fun i => by have := (hpath i).2; omega
  let a : Fin 3 → V := fun i => (P i)[0]'(hne i)
  let b : Fin 3 → V := fun i => (P i)[(P i).length - 1]'(by have := hne i; omega)
  have ha : ∀ i, (P i).head? = some (a i) := fun i => by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hne i)]
  have hb : ∀ i, (P i).getLast? = some (b i) := fun i => by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by have := hne i; omega)]
  have hR : StrongPerfectGraph.EvenPrism.IsPrism G a b P := by
    refine ⟨fun i => ⟨(hpath i).1, (hpath i).2, ha i, hb i⟩, hdisj, ?_⟩
    intro i j hij u hu v hv
    rw [hadj i j hij u hu v hv, ha i, ha j, hb i, hb j]
    simp only [Option.some.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
  have par := StrongPerfectGraph.EvenPrism.prism_paths_same_parity G hG a b P hR
  by_cases h0 : Even ((P 0).length - 1)
  · left
    exact ⟨P, ⟨hpath, hdisj, hadj⟩, fun i => (par 0 i).mp h0⟩
  · right
    refine ⟨P, ⟨⟨hpath, hdisj, hadj⟩, hlong⟩, fun i => ?_⟩
    rw [← Nat.not_even_iff_odd]
    exact fun h => h0 ((par 0 i).mpr h)

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) :
    IsBasic G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ IsMJoin G ∨
      AdmitsBalancedSkewPartition G ∨ (F7 G ∧ F7 Gᶜ) := by
  by_contra hcon
  have hGc := gl_berge_compl hG
  have nB : ¬ IsBasic G := fun h => hcon (Or.inl h)
  have n2 : ¬ IsProperTwoJoin G := fun h => hcon (Or.inr (Or.inl h))
  have n2c : ¬ IsProperTwoJoin Gᶜ := fun h => hcon (Or.inr (Or.inr (Or.inl h)))
  have n2cc : ¬ IsProperTwoJoin Gᶜᶜ := by rw [compl_compl]; exact n2
  have nM : ¬ IsMJoin G := fun h => hcon (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have nMc : ¬ IsMJoin Gᶜ := fun h => nM (gl_mjoin_compl h)
  have nS : ¬ AdmitsBalancedSkewPartition G :=
    fun h => hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have nSc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h => nS (gl_bsp_compl h)
  have nLG : ¬ IsLineGraphOfBipartite G := fun h => nB (Or.inr (Or.inr (Or.inl h)))
  have nLGc : ¬ IsLineGraphOfBipartite Gᶜ := fun h => nB (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have s1 : ¬ AppearsK4Nondegenerate G := fun h => by
    rcases crst_5_1 G hG h with h | h | h
    exacts [nLG h, n2 h, nS h]
  have s1c : ¬ AppearsK4Nondegenerate Gᶜ := fun h => by
    rcases crst_5_1 Gᶜ hGc h with h | h | h
    exacts [nLGc h, n2c h, nSc h]
  have s2 : ¬ ContainsLK33 G := fun h => by
    rcases crst_5_2 G hG h with h | h | h | h
    exacts [nLG (gl_lk33 h), s1 h, s1c h, nS h]
  have s3 : ¬ AppearsK4 G ∧ ¬ AppearsK4 Gᶜ := by
    rcases crst_9_6 G hG s1 s1c s2 with h | h | h | h | h
    exacts [absurd (Or.inr (Or.inr (Or.inr (Or.inr h)))) nB, absurd h nS, absurd h n2,
      absurd h n2c, h]
  have s4 : ¬ ContainsEvenPrism G := fun h => by
    rcases crst_10_6 G hG s1 h with h | h | h
    exacts [nLG (gl_nine h), n2 h, nS h]
  have s4c : ¬ ContainsEvenPrism Gᶜ := fun h => by
    rcases crst_10_6 Gᶜ hGc s1c h with h | h | h
    exacts [nLGc (gl_nine h), n2c h, nSc h]
  have s3c : ¬ AppearsK4 Gᶜᶜ := by rw [compl_compl]; exact s3.1
  have hF3 : F3 G := ⟨hG, s3.1, s3.2⟩
  have hF3c : F3 Gᶜ := ⟨hGc, s3.2, s3c⟩
  have s5 : ¬ ContainsLongPrism G := by
    rintro ⟨P, hP⟩
    rcases gl_long_split hG hP with h | h
    · exact s4 h
    · rcases crst_13_4 G hG s3.1 s3.2 h with h | h | h | h
      exacts [n2 h, n2c h, nS h, nM h]
  have s5c : ¬ ContainsLongPrism Gᶜ := by
    rintro ⟨P, hP⟩
    rcases gl_long_split hGc hP with h | h
    · exact s4c h
    · rcases crst_13_4 Gᶜ hGc s3.2 s3c h with h | h | h | h
      exacts [n2c h, n2cc h, nSc h, nMc h]
  have hF5 : F5 G := ⟨hF3, s5, s5c⟩
  have hF5c : F5 Gᶜ := ⟨hF3c, s5c, by rw [compl_compl]; exact s5⟩
  have s6 : ¬ ContainsDoubleDiamond G := fun h => by
    rcases crst_14_3 G hF5 h with h | h | h
    exacts [n2 h, n2c h, nS h]
  have s6c : ¬ ContainsDoubleDiamond Gᶜ := fun h => by
    rcases crst_14_3 Gᶜ hF5c h with h | h | h
    exacts [n2c h, n2cc h, nSc h]
  have hF6 : F6 G := ⟨hF5, s6⟩
  have hF6c : F6 Gᶜ := ⟨hF5c, s6c⟩
  have s7 : ¬ ContainsOddWheel G := fun h => nS (crst_16_3 G hF6 h)
  have s7c : ¬ ContainsOddWheel Gᶜ := fun h => nSc (crst_16_3 Gᶜ hF6c h)
  exact hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨⟨hF6, s7, s7c⟩, ⟨hF6c, s7c, by rw [compl_compl]; exact s7⟩⟩)))))
