-- Prove2me | solution 1 for IdentifyControl.theorem_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:25:35.816948+00:00
-- url     : https://prove2.me/submissions/b8c28837-09a3-46e5-8fda-e467fb8db2a9

import Theorems.hex_5c.hex_a4.Thm_IdentifyControl_theorem_C_2_mem
import Theorems.hex_4f.hex_72.Thm_IdentifyControl_theorem_C_2_hard
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding

set_option autoImplicit false

-- ===== tools/c2_imports.lean =====
section

end

-- ===== Solutions/ICEnc.lean =====
section

set_option autoImplicit false

open IdentifyControl

namespace ICEnc

lemma split_two : ∀ {L1 L2 x y : List Sym}, (2 : Sym) ∉ L1 → (2 : Sym) ∉ L2 →
    L1 ++ (2 : Sym) :: x = L2 ++ (2 : Sym) :: y → L1 = L2 ∧ x = y
  | [], [], x, y, _, _, h => by simpa using h
  | [], b :: L2, x, y, _, h2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h2
  | a :: L1, [], x, y, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h1
  | a :: L1, b :: L2, x, y, h1, h2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := split_two (fun hm => h1 (List.mem_cons_of_mem _ hm))
        (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [this.1], this.2⟩

lemma two_not_mem_bits (n : ℕ) : (2 : Sym) ∉ (Nat.bits n).map bitSym := by
  simp only [List.mem_map, not_exists, not_and]
  intro b _ h
  cases b <;> simp [bitSym] at h

lemma bitSym_injective : Function.Injective bitSym := by
  intro a b h; cases a <;> cases b <;> simp_all [bitSym]

lemma bits_injective : Function.Injective Nat.bits := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

lemma encNat_prefix {a b : ℕ} {x y : List Sym} (h : encNat a ++ x = encNat b ++ y) :
    a = b ∧ x = y := by
  simp only [encNat, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := split_two (two_not_mem_bits a) (two_not_mem_bits b) h
  exact ⟨bits_injective ((List.map_injective_iff.2 bitSym_injective) h1), h2⟩

lemma flatMap_prefix {α : Type} (g : α → List Sym)
    (hg : ∀ p q (x y : List Sym), g p ++ x = g q ++ y → p = q ∧ x = y) :
    ∀ {l1 l2 : List α} {x y : List Sym}, l1.length = l2.length →
      l1.flatMap g ++ x = l2.flatMap g ++ y → l1 = l2 ∧ x = y
  | [], [], x, y, _, h => by simpa using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | p :: l1, q :: l2, x, y, hl, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h⟩ := hg _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := flatMap_prefix g hg (by simpa using hl) (List.append_cancel_left h)
      exact ⟨rfl, rfl⟩

theorem budgetInst_enc_injective : Function.Injective BudgetInst.enc := by
  rintro ⟨⟨n, arcs⟩, s, t, k⟩ ⟨⟨n', arcs'⟩, s', t', k'⟩ h
  simp only [BudgetInst.enc, DigraphInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := encNat_prefix h
  obtain ⟨hm, h⟩ := encNat_prefix h
  have hg : ∀ (p q : Fin n × Fin n) (x y : List Sym),
      (encNat p.1.val ++ encNat p.2.val) ++ x = (encNat q.1.val ++ encNat q.2.val) ++ y →
        p = q ∧ x = y := by
    intro p q x y hpq
    simp only [List.append_assoc] at hpq
    obtain ⟨e1, hpq⟩ := encNat_prefix hpq
    obtain ⟨e2, hpq⟩ := encNat_prefix hpq
    exact ⟨Prod.ext (Fin.ext e1) (Fin.ext e2), hpq⟩
  rw [← List.append_assoc, ← List.append_assoc] at h
  have h' : arcs.flatMap (fun p => encNat p.1.val ++ encNat p.2.val) ++
      (encNat s.val ++ encNat t.val ++ encNat k) =
      arcs'.flatMap (fun p => encNat p.1.val ++ encNat p.2.val) ++
      (encNat s'.val ++ encNat t'.val ++ encNat k') := by
    simpa only [List.append_assoc] using h
  obtain ⟨rfl, h⟩ := flatMap_prefix _ hg hm h'
  simp only [List.append_assoc] at h
  obtain ⟨es, h⟩ := encNat_prefix h
  obtain ⟨et, h⟩ := encNat_prefix h
  obtain ⟨ek, -⟩ := encNat_prefix (x := []) (y := []) (by simpa using h)
  have es' : s = s' := Fin.ext es
  have et' : t = t' := Fin.ext et
  subst es' et' ek
  rfl

end ICEnc

end

-- ===== Solutions/ICFPE.lean =====
section

set_option autoImplicit false

open IdentifyControl

namespace ICFE

open ICEnc

lemma pair_step {n : ℕ} : ∀ (p q : Fin n × Fin n) (x y : List Sym),
    (IdentifyControl.encNat p.1.val ++ IdentifyControl.encNat p.2.val) ++ x =
      (IdentifyControl.encNat q.1.val ++ IdentifyControl.encNat q.2.val) ++ y → p = q ∧ x = y := by
  intro p q x y hpq
  simp only [List.append_assoc] at hpq
  obtain ⟨e1, hpq⟩ := encNat_prefix hpq
  obtain ⟨e2, hpq⟩ := encNat_prefix hpq
  exact ⟨Prod.ext (Fin.ext e1) (Fin.ext e2), hpq⟩

theorem fpInst_enc_injective : Function.Injective FPInst.enc := by
  rintro ⟨⟨n, arcs⟩, s, t, F, hF, k⟩ ⟨⟨n', arcs'⟩, s', t', F', hF', k'⟩ h
  simp only [FPInst.enc, DigraphInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := encNat_prefix h
  obtain ⟨hm, h⟩ := encNat_prefix h
  obtain ⟨rfl, h⟩ := flatMap_prefix _ pair_step hm h
  obtain ⟨es, h⟩ := encNat_prefix h
  obtain ⟨et, h⟩ := encNat_prefix h
  obtain ⟨hf, h⟩ := encNat_prefix h
  obtain ⟨rfl, h⟩ := flatMap_prefix _ pair_step hf h
  obtain ⟨ek, -⟩ := encNat_prefix (x := []) (y := []) (by simpa using h)
  have es' : s = s' := Fin.ext es
  have et' : t = t' := Fin.ext et
  subst es' et' ek
  rfl

lemma two_not_mem_map' (l : List Bool) : (2 : Sym) ∉ l.map bitSym := by
  simp only [List.mem_map, not_exists, not_and]
  intro b _ h
  cases b <;> simp [bitSym] at h

lemma encBits_prefix' {a b : List Bool} {x y : List Sym}
    (h : IdentifyControl.encBits a ++ x = IdentifyControl.encBits b ++ y) : a = b ∧ x = y := by
  simp only [IdentifyControl.encBits, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := split_two (two_not_mem_map' a) (two_not_mem_map' b) h
  exact ⟨(List.map_injective_iff.2 bitSym_injective) h1, h2⟩

theorem fpIdInst_enc_injective : Function.Injective FPIdInst.enc := by
  rintro ⟨⟨n, arcs⟩, s, t, F, hF, Eb, k⟩ ⟨⟨n', arcs'⟩, s', t', F', hF', Eb', k'⟩ h
  simp only [FPIdInst.enc, DigraphInst.enc, encSet, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := encNat_prefix h
  obtain ⟨hm, h⟩ := encNat_prefix h
  obtain ⟨rfl, h⟩ := flatMap_prefix _ pair_step hm h
  obtain ⟨es, h⟩ := encNat_prefix h
  obtain ⟨et, h⟩ := encNat_prefix h
  obtain ⟨hf, h⟩ := encNat_prefix h
  obtain ⟨rfl, h⟩ := flatMap_prefix _ pair_step hf h
  obtain ⟨eE, h⟩ := encBits_prefix' h
  obtain ⟨ek, -⟩ := encNat_prefix (x := []) (y := []) (by simpa using h)
  have es' : s = s' := Fin.ext es
  have et' : t = t' := Fin.ext et
  have eE' : Eb = Eb' := by
    ext i
    have := congrFun (List.ofFn_injective eE) i
    simpa using this
  subst es' et' ek eE'
  rfl

end ICFE

end


open IdentifyControl

theorem solution :
    BudgetCoreExchange.Sigma2Complete
        (yesLang FPIdInst.enc (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            IsIdentifying (I.G.toDigraph.XvalidPath I.s I.t I.pairs) (S ∪ I.Ebar))) ∧
      Sigma2HardOn FPIdInst.enc
        (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
          (∀ e, ∃ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P ∧ e ∈ P) ∧
          ∀ f ∈ I.pairs, (f ∩ I.Ebar).Nonempty)
        (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            IsIdentifying (I.G.toDigraph.XvalidPath I.s I.t I.pairs) (S ∪ I.Ebar)) := by
  refine ⟨⟨theorem_C_2_mem, ?_⟩, theorem_C_2_hard⟩
  intro Sym' _ _ L hL
  obtain ⟨f, hf, hs⟩ := theorem_C_2_hard Sym' L hL
  refine ⟨fun x => (f x).enc, hf, fun x => ?_⟩
  rw [(hs x).2]
  constructor
  · intro hy
    exact ⟨f x, hy, rfl⟩
  · rintro ⟨I, hI, he⟩
    rwa [ICFE.fpIdInst_enc_injective he]
