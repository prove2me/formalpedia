-- Prove2me | solution 1 for SNPTreedepth.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:42:24.209685+00:00
-- url     : https://prove2.me/submissions/61cc03d9-1604-4f4e-a068-1dabb597ce10

import Mathlib
import Definitions.hex_31.hex_ce.Def_SNPTreedepth_Structure
import Definitions.hex_fc.hex_5a.Def_SNPTreedepth_Sentence
import Definitions.hex_01.hex_30.Def_SNPTreedepth_treedepth
import Definitions.hex_23.hex_cc.Def_SNPTreedepth_ptype

set_option autoImplicit false

open SNPTreedepth

namespace L19

theorem primrec_pow : Primrec₂ (fun b n : ℕ => b ^ n) := by
  have h : Primrec (fun a : ℕ × ℕ =>
      (Nat.rec (1 : ℕ) (fun (n : ℕ) (IH : ℕ) => IH * a.1) a.2 : ℕ)) :=
    Primrec.nat_rec' (f := fun a : ℕ × ℕ => a.2) (g := fun _ : ℕ × ℕ => (1 : ℕ))
      (h := fun (a : ℕ × ℕ) (q : ℕ × ℕ) => q.2 * a.1)
      Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  refine h.of_eq ?_
  rintro ⟨b, n⟩
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ] at ih ⊢; rw [← ih]

/-- size bound of the atom universe -/
def NN (h L : ℕ) : ℕ := L * ((L + 1) * (h + 1) ^ L) + h * h

def cb (N p : ℕ) (k : ℕ) : ℕ :=
  Nat.rec (2 ^ N) (fun _ c => 2 ^ N * 2 ^ (c * (p + 1))) k

def g (h p L : ℕ) : ℕ := cb (NN h L) p h

theorem g_computable : Computable (fun x : ℕ × ℕ × ℕ => g x.1 x.2.1 x.2.2) := by
  apply Primrec.to_comp
  have hN : Primrec (fun x : ℕ × ℕ × ℕ => NN x.1 x.2.2) := by
    unfold NN
    have hL : Primrec (fun x : ℕ × ℕ × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
    have hh : Primrec (fun x : ℕ × ℕ × ℕ => x.1) := Primrec.fst
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp hL (Primrec.nat_mul.comp (Primrec.succ.comp hL)
        (primrec_pow.comp (Primrec.succ.comp hh) hL)))
      (Primrec.nat_mul.comp hh hh)
  have hbase : Primrec (fun x : ℕ × ℕ × ℕ => 2 ^ NN x.1 x.2.2) :=
    primrec_pow.comp (Primrec.const 2) hN
  have hp : Primrec (fun x : ℕ × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstep : Primrec₂ (fun (x : ℕ × ℕ × ℕ) (q : ℕ × ℕ) =>
      2 ^ NN x.1 x.2.2 * 2 ^ (q.2 * (x.2.1 + 1))) := by
    refine Primrec.to₂ (f := fun y : (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
      2 ^ NN y.1.1 y.1.2.2 * 2 ^ (y.2.2 * (y.1.2.1 + 1))) ?_
    exact Primrec.nat_mul.comp (hbase.comp Primrec.fst)
      (primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.succ.comp (hp.comp Primrec.fst))))
  exact Primrec.nat_rec' (f := fun x : ℕ × ℕ × ℕ => x.1) Primrec.fst hbase hstep

open Classical in
noncomputable def LL (h L : ℕ) : Finset (List ℕ) :=
  (Finset.range (L + 1)).biUnion fun a =>
    (Finset.univ : Finset (Fin a → Fin h)).image (fun f => List.ofFn fun j => (f j).val)

open Classical in
noncomputable def AT (h L : ℕ) : Finset AtomF :=
  ((Finset.range L ×ˢ LL h L).image Sum.inl) ∪
    ((Finset.range h ×ˢ Finset.range h).image Sum.inr)

theorem LL_card (h L : ℕ) : (LL h L).card ≤ (L + 1) * (h + 1) ^ L := by
  classical
  unfold LL
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ a ∈ Finset.range (L + 1),
        ((Finset.univ : Finset (Fin a → Fin h)).image (fun f => List.ofFn fun j => (f j).val)).card
      ≤ ∑ a ∈ Finset.range (L + 1), (h + 1) ^ L := by
        apply Finset.sum_le_sum
        intro a ha
        refine Finset.card_image_le.trans ?_
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have ha' : a ≤ L := by simpa [Nat.lt_succ_iff] using ha
        exact (Nat.pow_le_pow_left (Nat.le_succ h) a).trans
          (Nat.pow_le_pow_right (Nat.succ_pos h) ha')
    _ = (L + 1) * (h + 1) ^ L := by simp

theorem AT_card (h L : ℕ) : (AT h L).card ≤ NN h L := by
  classical
  unfold AT NN
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_)
  · rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ (LL_card h L)
  · simp

theorem atp_subset {σ : Signature} {V : Type} (R : Structure σ V) (v : List V) (h L : ℕ)
    (hv : v.length ≤ h) (hb : σ.b ≤ L) (har : ∀ i, σ.ar i ≤ L) :
    atp R v ⊆ AT h L := by
  classical
  intro x hx
  unfold atp atpRaw at hx
  unfold AT
  rw [Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · left
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨a, -, rfl⟩ := hx
    refine ⟨(a.1.val, List.ofFn (fun j => (a.2 j).val)), ?_, rfl⟩
    rw [Finset.mem_product]
    refine ⟨Finset.mem_range.2 (lt_of_lt_of_le a.1.2 hb), ?_⟩
    unfold LL
    rw [Finset.mem_biUnion]
    refine ⟨σ.ar a.1, Finset.mem_range.2 (Nat.lt_succ_of_le (har _)), ?_⟩
    rw [Finset.mem_image]
    exact ⟨fun j => ⟨(a.2 j).val, lt_of_lt_of_le (a.2 j).2 hv⟩, Finset.mem_univ _, rfl⟩
  · right
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨a, -, rfl⟩ := hx
    refine ⟨(a.1.val, a.2.val), ?_, rfl⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_range.2 (lt_of_lt_of_le a.1.2 hv),
      Finset.mem_range.2 (lt_of_lt_of_le a.2.2 hv)⟩

open Classical in
noncomputable def step (h L p : ℕ) (X : Finset ℕ) : Finset ℕ :=
  ((AT h L).powerset ×ˢ (X ×ˢ Finset.range (p + 1)).powerset).image Encodable.encode

noncomputable def SS (h L p : ℕ) : ℕ → Finset ℕ
  | 0 => step h L p ∅
  | k + 1 => step h L p (SS h L p k)

theorem step_card (h L p : ℕ) (X : Finset ℕ) :
    (step h L p X).card ≤ 2 ^ NN h L * 2 ^ (X.card * (p + 1)) := by
  classical
  unfold step
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, Finset.card_product,
    Finset.card_range]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (AT_card h L))

theorem SS_card (h L p : ℕ) : ∀ k, (SS h L p k).card ≤ cb (NN h L) p k := by
  intro k
  induction k with
  | zero =>
    have := step_card h L p ∅
    simpa [SS, cb] using this
  | succ k ih =>
    refine (step_card h L p (SS h L p k)).trans ?_
    show _ ≤ 2 ^ NN h L * 2 ^ (cb (NN h L) p k * (p + 1))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ ih))

theorem rootPathAux_length {V : Type} (T : RootedForest V) :
    ∀ (n : ℕ) (v : V), (T.rootPathAux n v).length ≤ n + 1 := by
  intro n
  induction n with
  | zero => intro v; simp [RootedForest.rootPathAux]
  | succ n ih =>
    intro v
    unfold RootedForest.rootPathAux
    cases hpar : T.parent v with
    | none => simp
    | some w =>
      simp only [List.length_append, List.length_singleton]
      have := ih w
      omega

theorem depth_pos {V : Type} (T : RootedForest V) (v : V) : 1 ≤ T.depth v := by
  cases hpar : T.parent v with
  | none => rw [T.depth_root v hpar]
  | some w => rw [T.depth_parent v w hpar]; omega

theorem rootPath_length {V : Type} (T : RootedForest V) (v : V) :
    (T.rootPath v).length ≤ T.depth v := by
  unfold RootedForest.rootPath
  have := rootPathAux_length T (T.depth v - 1) v
  have := depth_pos T v
  omega

theorem main {σ : Signature} {V : Type} [Fintype V] (R : Structure σ V) (T : RootedForest V)
    (p h L : ℕ) (hh : ∀ v, T.depth v ≤ h) (hb : σ.b ≤ L) (har : ∀ i, σ.ar i ≤ L) :
    ∀ (k n : ℕ) (v : V), h ≤ T.depth v + k → ptypeAux R T p n v ∈ SS h L p k := by
  classical
  have hatp : ∀ v, atp R (T.rootPath v) ∈ (AT h L).powerset := fun v =>
    Finset.mem_powerset.2 (atp_subset R _ h L ((rootPath_length T v).trans (hh v)) hb har)
  -- generic membership in a step
  have key : ∀ (X : Finset ℕ) (n : ℕ) (v : V),
      (∀ c ∈ T.children v, ∀ n', ptypeAux R T p n' c ∈ X) →
      ptypeAux R T p n v ∈ step h L p X := by
    intro X n v hc
    unfold step
    rw [Finset.mem_image]
    cases n with
    | zero =>
      refine ⟨(atp R (T.rootPath v), ∅), ?_, rfl⟩
      rw [Finset.mem_product]
      exact ⟨hatp v, Finset.mem_powerset.2 (Finset.empty_subset _)⟩
    | succ n =>
      refine ⟨_, ?_, rfl⟩
      rw [Finset.mem_product]
      refine ⟨hatp v, Finset.mem_powerset.2 ?_⟩
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨c, hcm, rfl⟩ := hy
      rw [Finset.mem_product]
      exact ⟨hc c hcm n, Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_left _ _))⟩
  have hchild : ∀ v c, c ∈ T.children v → T.depth c = T.depth v + 1 := by
    intro v c hc
    unfold RootedForest.children at hc
    rw [Finset.mem_filter] at hc
    exact T.depth_parent c v hc.2
  intro k
  induction k with
  | zero =>
    intro n v hv
    refine key ∅ n v ?_
    intro c hc
    have h1 := hchild v c hc
    have h2 := hh c
    omega
  | succ k ih =>
    intro n v hv
    refine key _ n v ?_
    intro c hc n'
    have h1 := hchild v c hc
    exact ih n' c (by omega)

theorem b_le {σ : Signature} (φ : Sentence σ) (hφ : φ.WellFormed) :
    σ.b ≤ φ.length ∧ ∀ i, σ.ar i ≤ φ.length := by
  classical
  obtain ⟨h1, -, -, h4⟩ := hφ
  have hpos : ∀ a, 1 ≤ φ.atomLength a := by
    intro a
    cases a with
    | inp i args => exact σ.ar_pos i
    | var j args => exact h1 j
    | eq n n' => show 1 ≤ 2; norm_num
  have hlen : φ.ψ.atoms.length ≤ φ.length := by
    unfold Sentence.length
    have := List.card_nsmul_le_sum (φ.ψ.atoms.map φ.atomLength) 1 (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact hpos a)
    simpa using this
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hlen
    let f : Atom σ φ.r φ.arR φ.k → Option (Fin σ.b) := fun a =>
      match a with
      | .inp i _ => some i
      | _ => none
    have hsub : (Finset.univ : Finset (Fin σ.b)).map ⟨some, Option.some_injective _⟩ ⊆
        φ.ψ.atoms.toFinset.image f := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨args, ha⟩ := h4 i
      rw [Finset.mem_image]
      exact ⟨_, List.mem_toFinset.2 ha, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    exact this.trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  · intro i
    obtain ⟨args, ha⟩ := h4 i
    unfold Sentence.length
    exact List.single_le_sum (by intro x _; exact Nat.zero_le x) _
      (List.mem_map.2 ⟨_, ha, rfl⟩)

end L19

theorem solution :
    ∃ g : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => g x.1 x.2.1 x.2.2) ∧
      ∀ (σ : Signature) (φ : Sentence σ), φ.WellFormed →
      ∀ (V : Type) [Fintype V] [Nonempty V] (R : Structure σ V) (T : RootedForest V),
        IsTDDecomp R T → ∀ p : ℕ, 1 ≤ p →
          (Finset.univ.image (ptype R T p)).card ≤ g T.height p φ.length := by
  refine ⟨L19.g, L19.g_computable, ?_⟩
  intro σ φ hφ V _ _ R T _ p _
  obtain ⟨hb, har⟩ := L19.b_le φ hφ
  have hh : ∀ v, T.depth v ≤ T.height := fun v => Finset.le_sup (f := T.depth) (Finset.mem_univ v)
  have hsub : Finset.univ.image (ptype R T p) ⊆ L19.SS T.height φ.length p T.height := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact L19.main R T p T.height φ.length hh hb har T.height _ v (Nat.le_add_left _ _)
  exact (Finset.card_le_card hsub).trans (L19.SS_card _ _ _ _)
