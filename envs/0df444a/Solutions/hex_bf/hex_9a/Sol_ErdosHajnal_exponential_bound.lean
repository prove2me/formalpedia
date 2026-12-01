-- Prove2me | solution 1 for ErdosHajnal.exponential_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-01T03:38:54.884607+00:00
-- url     : https://prove2.me/submissions/93eb2dd6-2001-4309-8330-6b0c6676e20e

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

open SimpleGraph


section -- EHGreedy


open Finset SimpleGraph
open scoped BigOperators
noncomputable section

namespace EHQuant

def neighborsMatching {V : Type} (G : SimpleGraph V) (A : Finset V) (v : V) (p : Prop) :
    Finset V := by
  classical
  exact A.filter (fun w => G.Adj v w ↔ p)

theorem mem_neighborsMatching {V : Type} (G : SimpleGraph V) (A : Finset V)
    (v w : V) (p : Prop) :
    w ∈ neighborsMatching G A v p ↔ w ∈ A ∧ (G.Adj v w ↔ p) := by
  classical
  simp [neighborsMatching]

theorem greedy {V : Type} (G : SimpleGraph V) (d q : ℕ) (hd : 1 ≤ d) (hq : 0 < q)
    (t : ℕ) (H : SimpleGraph (Fin t)) (U : Fin t → Finset V)
    (hdis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcard : ∀ i, t * q * d^t ≤ (U i).card) :
    (∃ f : Fin t → V, (∀ i, f i ∈ U i) ∧ (∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j)) ∨
      (∃ (i j : Fin t) (A B : Finset V) (p : Prop), A ⊆ U i ∧ B ⊆ U j ∧
        Disjoint A B ∧ q ≤ A.card ∧ q ≤ B.card ∧
        (∀ x ∈ A, d * (neighborsMatching G B x p).card ≤ B.card)) := by
  classical
  induction t with
  | zero =>
    exact Or.inl ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    let L := fun x (j : Fin t) => neighborsMatching G (U j.succ) x (H.Adj 0 j.succ)
    have hmin (i : Fin (t+1)) : q ≤ (U i).card := by
      calc
        q = 1*q*1 := by simp
        _ ≤ (t+1)*q*d^(t+1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
          (Nat.one_le_pow _ _ hd)
        _ ≤ (U i).card := hcard i
    by_cases hgood : ∃ x ∈ U 0, ∀ j : Fin t, (U j.succ).card ≤ d * (L x j).card
    · obtain ⟨x,hx,hxgood⟩ := hgood
      have hsub (j : Fin t) : L x j ⊆ U j.succ :=
        fun y hy => ((mem_neighborsMatching _ _ _ _ _).mp hy).1
      have hl (j : Fin t) : t*q*d^t ≤ (L x j).card := by
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < d)
        calc
          d*(t*q*d^t) = t*q*d^(t+1) := by rw [pow_succ]; ring
          _ ≤ (t+1)*q*d^(t+1) := by gcongr; omega
          _ ≤ (U j.succ).card := hcard _
          _ ≤ d*(L x j).card := hxgood j
      have hp : Pairwise (fun i j => Disjoint (L x i) (L x j)) :=
        fun i j hij => (hdis (Fin.succ_injective t |>.ne hij)).mono (hsub i) (hsub j)
      rcases ih (H.comap Fin.succ) (L x) hp hl with ⟨f,hf,ha⟩ | hpair
      · refine Or.inl ⟨Fin.cons x f, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hx
          · simpa using hsub j (hf j)
        · intro i j
          refine Fin.cases ?_ (fun i => ?_) i
          · refine Fin.cases (by simp) (fun j => ?_) j
            simpa using ((mem_neighborsMatching G _ x (f j) _).mp (hf j)).2
          · refine Fin.cases ?_ (fun j => ?_) j
            · simpa only [Fin.cons_succ,Fin.cons_zero,G.adj_comm (f i) x,H.adj_comm i.succ 0] using
                ((mem_neighborsMatching G _ x (f i) _).mp (hf i)).2
            · simpa using ha i j
      · obtain ⟨i,j,A,B,p,ha,hb,hab,hA,hB,hs⟩ := hpair
        exact Or.inr ⟨i.succ,j.succ,A,B,p,ha.trans (hsub i),hb.trans (hsub j),hab,hA,hB,hs⟩
    · push Not at hgood
      have hbad (x : {x // x ∈ U 0}) : ∃ j : Fin t, d * (L x j).card < (U j.succ).card :=
        hgood x x.2
      let jmap : V → Fin (t+1) := fun x =>
        if hx : x ∈ U 0 then (Classical.choose (hbad ⟨x,hx⟩)).succ else 0
      have hj (x : V) (hx : x ∈ U 0) :
          ∃ j : Fin t, jmap x = j.succ ∧ d * (L x j).card < (U j.succ).card := by
        exact ⟨_,dif_pos hx,Classical.choose_spec (hbad ⟨x,hx⟩)⟩
      have sum_eq : (U 0).card = ∑ i : Fin (t+1), ((U 0).filter (fun x => jmap x = i)).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      have htq : (t+1)*q ≤ (U 0).card := by
        calc
          (t+1)*q = (t+1)*q*1 := by simp
          _ ≤ (t+1)*q*d^(t+1) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hd)
          _ ≤ (U 0).card := hcard _
      have hs : ∑ _i : Fin (t+1), q ≤
          ∑ i : Fin (t+1), ((U 0).filter (fun x => jmap x = i)).card := by simpa [← sum_eq] using htq
      obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le (by simp : (univ : Finset (Fin (t+1))).Nonempty) hs
      let A := (U 0).filter (fun x => jmap x = i)
      have hA : q ≤ A.card := hi
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (hq.trans_le hA)
      obtain ⟨j,hjval,_⟩ := hj x (mem_filter.mp hx).1
      have hji : i = j.succ := (mem_filter.mp hx).2.symm.trans hjval
      have h0j : (0 : Fin (t+1)) ≠ j.succ := by
        intro h
        have hv := congrArg Fin.val h
        change 0 = j.val+1 at hv
        omega
      refine Or.inr ⟨0,j.succ,A,U j.succ,H.Adj 0 j.succ,filter_subset _ _,Subset.rfl,
        (hdis h0j).mono (filter_subset _ _) Subset.rfl,hA,hmin _,?_⟩
      intro a ha
      obtain ⟨k,hk,hsk⟩ := hj a (mem_filter.mp ha).1
      have hk' : k = j := Fin.succ_injective _ (hk.symm.trans ((mem_filter.mp ha).2.trans hji))
      subst k
      exact hsk.le

end EHQuant

end

section -- EHCombinatorial


open Finset SimpleGraph
open scoped BigOperators
noncomputable section

namespace EHQuant

def Certificate {V : Type} (G : SimpleGraph V) (S : Finset V) (N : ℕ) : Prop :=
  ∃ C I : Finset V, C ⊆ S ∧ I ⊆ S ∧ G.IsClique C ∧ Gᶜ.IsClique I ∧ N ≤ C.card * I.card

theorem parts {V : Type} (S : Finset V) (t b : ℕ) (h : t*b ≤ S.card) :
    ∃ U : Fin t → Finset V, (∀ i, U i ⊆ S) ∧ (∀ i, (U i).card=b) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  let into : Fin (t*b) ↪ ↥S := (Fin.castLEEmb h).trans S.equivFin.symm.toEmbedding
  let head : Fin t × Fin b ↪ V := finProdFinEquiv.toEmbedding.trans
    (into.trans ⟨Subtype.val, Subtype.val_injective⟩)
  let point (i : Fin t) : Fin b ↪ V := ⟨fun j => head (i,j), fun _ _ h => (Prod.mk.inj (head.injective h)).2⟩
  let U (i : Fin t) := univ.map (point i)
  have sub (i : Fin t) : U i ⊆ S := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (into (finProdFinEquiv (i,j))).2
  have counts (i : Fin t) : (U i).card = b := by simp [U]
  have dis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r,_,hr⟩ := mem_map.mp hx
    obtain ⟨s,_,hs⟩ := mem_map.mp hy
    exact hij (Prod.mk.inj (head.injective (hr.trans hs.symm))).1
  exact ⟨U,sub,counts,dis⟩

theorem noCopy_gives_sparse {W V : Type} [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) (hfree : ¬ H ⊴ G) (S : Finset V)
    (d q : ℕ) (hd : 1 ≤ d) (hq : 0 < q)
    (h : (Fintype.card W) * ((Fintype.card W) * q * d^(Fintype.card W)) ≤ S.card) :
    ∃ (A B : Finset V) (p : Prop), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      q ≤ A.card ∧ q ≤ B.card ∧ (∀ x ∈ A, d * (neighborsMatching G B x p).card ≤ B.card) := by
  let t := Fintype.card W
  let e := Fintype.equivFin W
  obtain ⟨U,hS,hsize,hdis⟩ := parts S t (t*q*d^t) h
  rcases greedy G d q hd hq t (H.comap e.symm) U hdis (fun i => (hsize i).ge) with
    ⟨f,hf,hmatch⟩ | ⟨i,j,A,B,p,hA,hB,hab,ha,hb,hs⟩
  · exfalso
    apply hfree
    have inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hne) (hf i) (hij ▸ hf j)
    refine ⟨{ toFun := fun w => f (e w), inj' := inj.comp e.injective, map_rel_iff' := ?_ }⟩
    intro a b
    simpa [e] using hmatch (e a) (e b)
  · exact ⟨A,B,p,hA.trans (hS i),hB.trans (hS j),hab,ha,hb,hs⟩

theorem union_clique {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (ha : G.IsClique A) (hb : G.IsClique B) (hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    G.IsClique (A ∪ B : Finset V) := by
  intro a ha' b hb' hab
  rcases mem_union.mp ha' with hla | hra <;> rcases mem_union.mp hb' with hlb | hrb
  · exact ha hla hlb hab
  · exact hcross a hla b hrb
  · exact (hcross b hlb a hra).symm
  · exact hb hra hrb hab

theorem complete_combine {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S A B : Finset V) (hA : A ⊆ S) (hB : B ⊆ S) (hdis : Disjoint A B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (m n : ℕ)
    (hm : Certificate G A m) (hn : Certificate G B n) : Certificate G S (m+n) := by
  obtain ⟨C,I,hCA,hIA,hC,hI,hCI⟩ := hm
  obtain ⟨C',I',hCB,hIB,hC',hI',hCI'⟩ := hn
  have hcl := union_clique G C C' hC hC' (fun a ha b hb => hcross a (hCA ha) b (hCB hb))
  have hcard : (C ∪ C').card = C.card+C'.card := card_union_of_disjoint (hdis.mono hCA hCB)
  have hsub : C ∪ C' ⊆ S := union_subset (hCA.trans hA) (hCB.trans hB)
  by_cases hle : I.card ≤ I'.card
  · exact ⟨C ∪ C',I',hsub,hIB.trans hB,hcl,hI',
      (Nat.add_le_add (hCI.trans (Nat.mul_le_mul_left _ hle)) hCI').trans_eq (by rw [hcard,add_mul])⟩
  · exact ⟨C ∪ C',I,hsub,hIA.trans hA,hcl,hI,
      (Nat.add_le_add hCI (hCI'.trans (Nat.mul_le_mul_left _ (le_of_not_ge hle)))).trans_eq
        (by rw [hcard,add_mul])⟩

theorem certificate_compl {V : Type} (G : SimpleGraph V) (S : Finset V) (m : ℕ) :
    Certificate Gᶜ S m ↔ Certificate G S m := by
  unfold Certificate
  simp only [compl_compl]
  constructor <;> rintro ⟨C,I,hC,hI,hg,hgc,hm⟩ <;>
    exact ⟨I,C,hI,hC,hgc,hg,by simpa only [mul_comm] using hm⟩

theorem restrict_sparse {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B X : Finset V) (p : Prop)
    (hX : X ⊆ A) (n m : ℕ) (hn : 0 < n)
    (hXsize : X.card ≤ n) (hBsize : 2*m ≤ B.card)
    (hs : ∀ x ∈ A, (2*n) * (neighborsMatching G B x p).card ≤ B.card) :
    ∃ Y : Finset V, Y ⊆ B ∧ m ≤ Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ↔ ¬p := by
  let bad := X.biUnion (fun x => neighborsMatching G B x p)
  have hbad : bad ⊆ B := by
    intro y hy
    obtain ⟨x,_,hxy⟩ := mem_biUnion.mp hy
    exact ((mem_neighborsMatching G B x y p).mp hxy).1
  have htotal : (2*n)*bad.card ≤ n*B.card := by
    calc
      (2*n)*bad.card ≤ (2*n)*∑ x ∈ X, (neighborsMatching G B x p).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ n*B.card := by
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ _x ∈ X, B.card := Finset.sum_le_sum (fun x hx => hs x (hX hx))
          _ = X.card*B.card := by simp
          _ ≤ n*B.card := Nat.mul_le_mul_right _ hXsize
  have hhalf : 2*bad.card ≤ B.card := by
    apply Nat.le_of_mul_le_mul_left _ hn
    convert htotal using 1; ring
  refine ⟨B \ bad,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset hbad]
    omega
  · intro x hx y hy
    have hne : ¬ (G.Adj x y ↔ p) := fun hp =>
      (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,(mem_neighborsMatching G B x y p).mpr ⟨(mem_sdiff.mp hy).1,hp⟩⟩)
    tauto

theorem scale_room (t k : ℕ) :
    t * (t * (2 * 2^((5*t+3)*k^2)) * (2 * 2^(k+1))^t) ≤ 2^((5*t+3)*(k+1)^2) := by
  have ht : t ≤ 2^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      have hpos : 0 < (2:ℕ)^t := by positivity
      omega
  calc
    _ ≤ (2:ℕ)^t * ((2:ℕ)^t * (2 * 2^((5*t+3)*k^2)) * (2 * 2^(k+1))^t) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))
    _ = 2^(t+t+1+(5*t+3)*k^2+(1+(k+1))*t) := by
      rw [show (2:ℕ)*2^(k+1) = 2^(1+(k+1)) by simp [pow_add], ← pow_mul]
      simp only [pow_add, pow_one]; ring
    _ ≤ 2^((5*t+3)*(k+1)^2) := by
      apply Nat.pow_le_pow_right (by decide)
      have hkt : 0 ≤ t*k := Nat.zero_le _
      nlinarith only [hkt]

theorem discrete_bound {W V : Type} [Fintype W] (H : SimpleGraph W) (G : SimpleGraph V)
    (hfree : ¬ H ⊴ G) (S : Finset V) (k : ℕ)
    (hsize : (2:ℕ)^((5*Fintype.card W+3)*k^2) ≤ S.card) :
    Certificate G S (2^k) := by
  classical
  let t := Fintype.card W
  let b := 5*t+3
  induction k generalizing S with
  | zero =>
    have hs : 0 < S.card := by
      have hs1 : 1 ≤ S.card := by simpa using hsize
      exact hs1
    obtain ⟨x,hx⟩ := card_pos.mp hs
    have hc (J : SimpleGraph V) : J.IsClique ({x} : Finset V) := by
      simpa only [coe_singleton] using (isClique_singleton (G := J) x)
    exact ⟨{x},{x},singleton_subset_iff.mpr hx,singleton_subset_iff.mpr hx,hc G,hc Gᶜ,by simp⟩
  | succ k ih =>
    let m := (2:ℕ)^(b*k^2)
    let n := (2:ℕ)^(k+1)
    by_contra hnone
    have hd : 0 < 2*n := by dsimp [n]; positivity
    obtain ⟨A,B,p,hA,hB,hdis,ha,hb,hs⟩ :=
      noCopy_gives_sparse H G hfree S (2*n) (2*m) hd
        (by dsimp [m]; positivity) ((scale_room t k).trans hsize)
    obtain ⟨C,I,hCA,hIA,hC,hI,hCI⟩ := ih A (show m ≤ A.card by omega)
    let X := C ∪ I
    have hX : X ⊆ A := union_subset hCA hIA
    have hprod : C.card*I.card < n := by
      by_contra! h
      exact hnone ⟨C,I,hCA.trans hA,hIA.trans hA,hC,hI,h⟩
    have hpos : 0 < C.card*I.card := (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le hCI
    have hC0 : C.card ≠ 0 := (Nat.pos_of_mul_pos_right hpos).ne'
    have hI0 : I.card ≠ 0 := (Nat.pos_of_mul_pos_left hpos).ne'
    have hsum : C.card+I.card ≤ C.card*I.card+1 := by
      obtain ⟨a,ha'⟩ := Nat.exists_eq_succ_of_ne_zero hC0
      obtain ⟨b,hb'⟩ := Nat.exists_eq_succ_of_ne_zero hI0
      rw [ha',hb']
      nlinarith only [Nat.zero_le (a*b)]
    have hXsize : X.card ≤ n := (card_union_le C I).trans (hsum.trans (by omega))
    obtain ⟨Y,hY,hYsize,hYcross⟩ := restrict_sparse G A B X p hX n m (by dsimp [n]; positivity)
      hXsize hb hs
    have hXC : Certificate G X (2^k) :=
      ⟨C,I,subset_union_left,subset_union_right,hC,hI,hCI⟩
    have hYC : Certificate G Y (2^k) := ih Y hYsize
    have hXY : Disjoint X Y := hdis.mono hX hY
    have hXS : X ⊆ S := hX.trans hA
    have hYS : Y ⊆ S := hY.trans hB
    apply hnone
    rw [pow_succ, mul_two]
    by_cases hp : p
    · apply (certificate_compl G S _).mp
      refine complete_combine Gᶜ S X Y hXS hYS hXY ?_ _ _
        ((certificate_compl G X _).mpr hXC) ((certificate_compl G Y _).mpr hYC)
      intro x hx y hy
      exact (G.compl_adj x y).mpr ⟨fun h => Finset.disjoint_left.mp hXY hx (h ▸ hy),
        fun hadj => ((hYcross x hx y hy).mp hadj) hp⟩
    · exact complete_combine G S X Y hXS hYS hXY
        (fun x hx y hy => (hYcross x hx y hy).mpr hp) _ _ hXC hYC

end EHQuant

end

section -- EHReal


open SimpleGraph
noncomputable section

namespace EHQuant

theorem real_of_discrete {V : Type} [Fintype V] (G : SimpleGraph V) (hV : 0 < Fintype.card V)
    (B : ℕ) (hB : 0 < B)
    (hcert : ∀ k : ℕ, (2:ℕ)^(B*k^2) ≤ Fintype.card V →
      ∃ C I : Finset V, G.IsClique C ∧ Gᶜ.IsClique I ∧ 2^k ≤ C.card*I.card) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (2:ℝ) ^ ((1/(4*Real.sqrt (B:ℝ))) *
        Real.sqrt (Real.logb 2 (Fintype.card V : ℝ))) := by
  classical
  have hV1 : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hV0 : 0 < (Fintype.card V : ℝ) := by positivity
  have hB0 : 0 < (B:ℝ) := by exact_mod_cast hB
  have hsB := Real.sqrt_pos_of_pos hB0
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hV1
  let r := Real.sqrt (Real.logb 2 (Fintype.card V : ℝ)) / Real.sqrt (B:ℝ)
  let k := ⌊r⌋₊
  have hr : 0 ≤ r := by unfold r; positivity
  have hk : (k:ℝ) ≤ r := Nat.floor_le hr
  have hrk : r < (k:ℝ)+1 := Nat.lt_floor_add_one r
  have hrewrite : (1/(4*Real.sqrt (B:ℝ))) *
      Real.sqrt (Real.logb 2 (Fintype.card V : ℝ)) = r/4 := by
    dsimp [r]
    ring
  rw [hrewrite]
  by_cases hk0 : k = 0
  · have hr1 : r < 1 := by simpa [hk0] using hrk
    by_cases hv1 : Fintype.card V = 1
    · have : Nonempty V := Fintype.card_pos_iff.mp hV
      obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨{v},Or.inl (by simpa only [Finset.coe_singleton] using (SimpleGraph.isClique_singleton (G := G) v)), ?_⟩
      simp [r,hv1]
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨a,b,hab⟩ := exists_pair_ne V
      refine ⟨{a,b}, ?_, ?_⟩
      · simp only [Finset.coe_insert,Finset.coe_singleton]
        by_cases h : G.Adj a b
        · exact Or.inl (isClique_pair.mpr fun _ => h)
        · exact Or.inr (isClique_pair.mpr fun _ => (G.compl_adj a b).mpr ⟨hab,h⟩)
      · have hle : (2:ℝ) ^ (r/4) ≤ (2:ℝ) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        simpa [hab,Finset.card_pair] using hle
  · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0)
    have hlog : (B:ℝ)*(k:ℝ)^2 ≤ Real.logb 2 (Fintype.card V : ℝ) := by
      have hklog : (k:ℝ)*Real.sqrt (B:ℝ) ≤ Real.sqrt (Real.logb 2 (Fintype.card V : ℝ)) :=
        (le_div_iff₀ hsB).mp hk
      have hsquare : ((k:ℝ)*Real.sqrt (B:ℝ))^2 ≤
          (Real.sqrt (Real.logb 2 (Fintype.card V : ℝ)))^2 :=
        pow_le_pow_left₀ (by positivity) hklog 2
      rw [mul_pow, Real.sq_sqrt hB0.le, Real.sq_sqrt hl, mul_comm] at hsquare
      exact hsquare
    have hsize : (2:ℕ)^(B*k^2) ≤ Fintype.card V := by
      have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hV0).mp hlog
      exact_mod_cast (show (2:ℝ) ^ ((B*k^2 : ℕ):ℝ) ≤ (Fintype.card V : ℝ) by
        push_cast; exact h)
    obtain ⟨C,I,hC,hI,hp⟩ := hcert k hsize
    have hpow : (2:ℝ)^(k:ℝ) ≤ (C.card : ℝ)*(I.card : ℝ) := by exact_mod_cast hp
    have hhalf : (2:ℝ) ^ (r/4) ≤ (2:ℝ) ^ ((k:ℝ)/2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hz : 0 < (2:ℝ)^((k:ℝ)/2) := Real.rpow_pos_of_pos (by norm_num) _
    by_cases hCsize : (2:ℝ)^((k:ℝ)/2) ≤ C.card
    · exact ⟨C,Or.inl hC,hhalf.trans hCsize⟩
    · refine ⟨I,Or.inr hI,hhalf.trans ?_⟩
      by_contra! hsmall
      have hprod := mul_lt_mul_of_nonneg_of_pos (lt_of_not_ge hCsize) hsmall.le
        (by positivity : 0 ≤ (C.card:ℝ)) hz
      have hdouble : (2:ℝ)^((k:ℝ)/2) * (2:ℝ)^((k:ℝ)/2) = (2:ℝ)^(k:ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      exact (not_lt_of_ge hpow) (hprod.trans_eq hdouble)

end EHQuant

end

section -- EHMain


set_option autoImplicit false

open SimpleGraph
namespace EHQuant

theorem exponential_checked {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        0 < Fintype.card V → ¬ H ⊴ G →
          ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
            (s.card : ℝ) ≥ (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (Fintype.card V : ℝ))) := by
  let B : ℕ := 5*Fintype.card W+3
  have hB : 0 < B := by dsimp [B]; omega
  refine ⟨1/(4*Real.sqrt (B:ℝ)),by positivity,?_⟩
  intro V inst G hV hfree
  apply real_of_discrete G hV B hB
  intro k hk
  obtain ⟨C,I,_,_,hC,hI,hprod⟩ := discrete_bound H G hfree (Finset.univ : Finset V) k
    (by simpa [B] using hk)
  exact ⟨C,I,hC,hI,hprod⟩

end EHQuant

end

namespace ErdosHajnal

theorem _root_.solution {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        0 < Fintype.card V → ¬ H ⊴ G →
          ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
            (s.card : ℝ) ≥ (2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (Fintype.card V : ℝ))) := EHQuant.exponential_checked H

end ErdosHajnal

