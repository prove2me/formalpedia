-- Prove2me | solution 1 for Ning2026AFK.thm4_iii_i
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T13:02:16.150373+00:00
-- url     : https://prove2.me/submissions/b42430d2-ee97-419d-8f3d-be4bb5556a40

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

set_option maxHeartbeats 25600000

open Ning2026AFK

namespace Ning2026AFK

theorem exists_zeroSumFree_length (k r : Nat) (hk : 2 <= k) (hr : 1 <= r) :
    ∃ s : Fin (r * (k - 1)) -> (Fin r -> ZMod k), ZeroSumFree s := by
  have hk1 : 0 < k - 1 := by omega
  have hlt : ∀ i : Fin (r * (k - 1)), i.val / (k - 1) < r :=
    fun i => (Nat.div_lt_iff_lt_mul hk1).mpr i.isLt
  refine ⟨fun i => Pi.single ⟨i.val / (k - 1), hlt i⟩ (1 : ZMod k), ?_⟩
  intro T hT hsum
  obtain ⟨i0, hi0⟩ := hT
  set j0 : Fin r := ⟨i0.val / (k - 1), hlt i0⟩ with hj0
  set F : Finset (Fin (r * (k - 1))) :=
    T.filter (fun i => i.val / (k - 1) = i0.val / (k - 1)) with hF
  set c : Nat := F.card with hc
  have hcoord0 :
      (∑ i ∈ T,
        (Pi.single ⟨i.val / (k - 1), hlt i⟩ (1 : ZMod k) : Fin r -> ZMod k)) j0 = 0 := by
    have h := congrFun hsum j0
    simpa using h
  have hpoint : ∀ i : Fin (r * (k - 1)),
      (Pi.single ⟨i.val / (k - 1), hlt i⟩ (1 : ZMod k) : Fin r -> ZMod k) j0 =
        if i.val / (k - 1) = i0.val / (k - 1) then (1 : ZMod k) else 0 := by
    intro i
    rw [Pi.single_apply]
    by_cases h : i.val / (k - 1) = i0.val / (k - 1)
    · rw [if_pos h, if_pos]
      · exact Fin.ext h.symm
    · rw [if_neg h, if_neg]
      intro hcontra
      apply h
      exact (Fin.ext_iff.mp hcontra).symm
  have hsumcoord :
      (∑ i ∈ T,
        (Pi.single ⟨i.val / (k - 1), hlt i⟩ (1 : ZMod k) : Fin r -> ZMod k)) j0 =
        (c : ZMod k) := by
    rw [Finset.sum_apply]
    calc (∑ i ∈ T,
          (Pi.single ⟨i.val / (k - 1), hlt i⟩ (1 : ZMod k) : Fin r -> ZMod k) j0)
        = ∑ i ∈ T, if i.val / (k - 1) = i0.val / (k - 1) then (1 : ZMod k) else 0 :=
          Finset.sum_congr rfl (fun i _ => hpoint i)
      _ = ∑ _i ∈ F, (1 : ZMod k) := (Finset.sum_filter _ _).symm
      _ = (c : ZMod k) := by simp [hc]
  have hczero : (c : ZMod k) = 0 := by rw [← hsumcoord]; exact hcoord0
  have hi0F : i0 ∈ F := Finset.mem_filter.mpr ⟨hi0, rfl⟩
  have hcpos : 0 < c := Finset.card_pos.mpr ⟨i0, hi0F⟩
  have hcle : c ≤ k - 1 := by
    have hle : F.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := by
      apply Finset.card_le_card_of_injOn
        (fun i : Fin (r * (k - 1)) => ⟨i.val % (k - 1), Nat.mod_lt _ hk1⟩)
      · intro i _hi
        simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, hF, Finset.mem_filter] at ha hb
        have hmod : a.val % (k - 1) = b.val % (k - 1) := congrArg Fin.val hab
        have hdiv : a.val / (k - 1) = b.val / (k - 1) := by rw [ha.2, hb.2]
        apply Fin.ext
        have haeq := Nat.div_add_mod a.val (k - 1)
        have hbeq := Nat.div_add_mod b.val (k - 1)
        rw [hdiv, hmod] at haeq
        exact haeq.symm.trans hbeq
    simpa using hle
  have hdvd : k ∣ c := (ZMod.natCast_eq_zero_iff c k).mp hczero
  have hkle : k ≤ c := Nat.le_of_dvd hcpos hdvd
  omega

theorem exists_zeroSumFree_length_of_le (k r m : Nat) (hk : 2 <= k) (hr : 1 <= r)
    (hm : m <= r * (k - 1)) :
    ∃ s : Fin m -> (Fin r -> ZMod k), ZeroSumFree s := by
  obtain ⟨s, hs⟩ := exists_zeroSumFree_length k r hk hr
  refine ⟨fun i => s (Fin.castLE hm i), ?_⟩
  intro T hT hsum
  have hinj : Set.InjOn (Fin.castLE hm) (T : Set (Fin m)) := by
    intro a _ b _ hab
    have hval : (Fin.castLE hm a).val = (Fin.castLE hm b).val := congrArg Fin.val hab
    exact Fin.ext hval
  have hne : (T.image (Fin.castLE hm)).Nonempty := Finset.image_nonempty.mpr hT
  have hzero := hs (T.image (Fin.castLE hm)) hne
  apply hzero
  rw [Finset.sum_image hinj]
  exact hsum

set_option autoImplicit false


private lemma eq_all_of_mem_of_degk_gen {V α : Type*} [DecidableEq V]
    [DecidableEq α] [Fintype α] (k : ℕ) (hk : 1 ≤ k)
    (ends : α → Sym2 V) (x : V)
    (hx : (Finset.univ.filter fun e => x ∈ ends e).card = k)
    (F : Finset α) (hFdiv : ∀ v, k ∣ (F.filter fun e => v ∈ ends e).card)
    (e : α) (heF : e ∈ F) (hex : x ∈ ends e) :
    Finset.univ.filter (fun e => x ∈ ends e) ⊆ F := by
  have hsub : F.filter (fun e => x ∈ ends e) ⊆
      Finset.univ.filter (fun e => x ∈ ends e) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
  have hle : (F.filter fun e => x ∈ ends e).card ≤ k := by
    have h := Finset.card_le_card hsub
    rwa [hx] at h
  have hpos : 1 ≤ (F.filter fun e => x ∈ ends e).card :=
    Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hex⟩⟩
  obtain ⟨t, ht⟩ := hFdiv x
  have hcard : (F.filter fun e => x ∈ ends e).card = k := by
    rcases t with _ | t'
    · simp only [mul_zero] at ht
      omega
    · rw [Nat.mul_succ] at ht
      omega
  have heq : F.filter (fun e => x ∈ ends e) =
      Finset.univ.filter (fun e => x ∈ ends e) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hx, hcard])
  rw [← heq]
  exact Finset.filter_subset _ F

private lemma noDiv_of_gadgets_genk {V α ι : Type*} [DecidableEq V]
    [Fintype V] [DecidableEq α] [Fintype ι] (k : ℕ)
    (ends : α → Sym2 V) (s : ι → (V → ZMod k)) (hs : ZeroSumFree s)
    (E : ι → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hprop : ∀ (F : Finset α) i,
      (∀ v, k ∣ (F.filter fun e => v ∈ ends e).card) →
      E i ⊆ F ∨ Disjoint (E i) F)
    (hres : ∀ i v, (((E i).filter fun e => v ∈ ends e).card : ZMod k) = s i v) :
    ¬ ∃ F : Finset α, F.Nonempty ∧ F ⊆ Finset.univ.biUnion E ∧
      ∀ v, k ∣ (F.filter fun e => v ∈ ends e).card := by
  classical
  rintro ⟨F, hFne, hFsub, hFdiv⟩
  set sel := Finset.univ.filter (fun i => E i ⊆ F) with hsel
  have hFunion : F = sel.biUnion E := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (hFsub he)
      rcases hprop F i hFdiv with hsub | hdis
      · exact Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩, hei⟩
      · exact absurd he (Finset.disjoint_left.mp hdis hei)
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).2 hei
  have hsum0 : ∑ i ∈ sel, s i = 0 := by
    funext v
    have hcast : (((F.filter fun e => v ∈ ends e).card : ℕ) : ZMod k) = 0 :=
      (ZMod.natCast_eq_zero_iff _ k).mpr (hFdiv v)
    have hfilter : F.filter (fun e => v ∈ ends e) =
        sel.biUnion (fun i => (E i).filter fun e => v ∈ ends e) := by
      ext e
      constructor
      · intro he
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        rw [hFunion] at heF
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heF
        exact Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_filter.mpr ⟨hei, (Finset.mem_filter.mp he).2⟩⟩
      · intro he
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_filter.mpr ⟨by
          rw [hFunion]
          exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hei).1⟩,
          (Finset.mem_filter.mp hei).2⟩
    have hcard : (F.filter fun e => v ∈ ends e).card =
        ∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card := by
      rw [hfilter, Finset.card_biUnion]
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsumv : (∑ i ∈ sel, s i) v = 0 := by
      rw [Finset.sum_apply]
      have h1 : (∑ i ∈ sel, s i v) =
          ((∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card : ℕ) : ZMod k) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => (hres i v).symm)
      rw [h1, ← hcard]
      exact hcast
    exact hsumv
  by_cases hselne : sel.Nonempty
  · exact hs sel hselne hsum0
  · rw [Finset.not_nonempty_iff_eq_empty] at hselne
    rw [hFunion, hselne] at hFne
    simp at hFne

private lemma density_gap (k r : ℕ) (hk : 3 ≤ k) :
    (k - 1) * (r + 1) = (r * (k - 1) + 1) + (k - 2) := by
  have h1 : (k - 1) * (r + 1) = r * (k - 1) + (k - 1) := by ring
  rw [h1]
  omega

private lemma density_gap_not_lt (k r : ℕ) (hk : 3 ≤ k) :
    ¬ (k - 1) * (r + 1) < r * (k - 1) + 1 := by
  have h := density_gap k r hk
  omega

/-- Number of colour-0 internal vertices per element gadget. -/
private def tcLx (a r' : ℕ) : ℕ := (r' + 1) * (a + 2) + 1

private lemma tcLx_pos (a r' : ℕ) : 0 < tcLx a r' := by
  simp only [tcLx]
  omega

private lemma tcLx_eq (a r' : ℕ) :
    tcLx a r' = (r' + 1) * (a + 1) + (r' + 2) := by
  simp only [tcLx]
  ring

/-- Internal vertices of one element gadget, with `k = a + 3` and
`u = r' + 1` centres:
leaves `(Fin (r'+1) × Fin (a+1))`, end leaves `Fin 2`, connectors `Fin r'`,
centres `Fin (r'+1)`. -/
private abbrev tcIV (a r' : ℕ) : Type :=
  (Fin (r' + 1) × Fin (a + 1)) ⊕ Fin 2 ⊕ Fin r' ⊕ Fin (r' + 1)

/-- Position of a colour-0 internal vertex among `Fin (tcLx a r')`,
leaves first, then end leaves, then connectors; junk value `0` on centres. -/
private def tcXpos {a r' : ℕ} : tcIV a r' → ℕ
  | Sum.inl (i, j) => i.val * (a + 1) + j.val
  | Sum.inr (Sum.inl e) => (r' + 1) * (a + 1) + e.val
  | Sum.inr (Sum.inr (Sum.inl i)) => (r' + 1) * (a + 1) + 2 + i.val
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- Inverse of `tcXpos` on colour-0 vertices. -/
private def tcXOfPos {a r' : ℕ} (p : Fin (tcLx a r')) : tcIV a r' :=
  if h1 : p.val < (r' + 1) * (a + 1) then
    Sum.inl (⟨p.val / (a + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩,
      ⟨p.val % (a + 1), Nat.mod_lt _ (by omega)⟩)
  else if h2 : p.val < (r' + 1) * (a + 1) + 2 then
    Sum.inr (Sum.inl ⟨p.val - (r' + 1) * (a + 1), by omega⟩)
  else
    Sum.inr (Sum.inr (Sum.inl ⟨p.val - ((r' + 1) * (a + 1) + 2), by
      have hp := p.isLt
      have hring := tcLx_eq a r'
      omega⟩))

private lemma tcXpos_leaf {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    tcXpos (Sum.inl (i, j) : tcIV a r') = i.val * (a + 1) + j.val := rfl

private lemma tcXpos_endLeaf {a r' : ℕ} (e : Fin 2) :
    tcXpos (Sum.inr (Sum.inl e) : tcIV a r') = (r' + 1) * (a + 1) + e.val := rfl

private lemma tcXpos_conn {a r' : ℕ} (i : Fin r') :
    tcXpos (Sum.inr (Sum.inr (Sum.inl i)) : tcIV a r') =
      (r' + 1) * (a + 1) + 2 + i.val := rfl

private lemma tcXpos_leaf_lt {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    i.val * (a + 1) + j.val < (r' + 1) * (a + 1) := by
  have hi := i.isLt
  have hj := j.isLt
  calc i.val * (a + 1) + j.val < i.val * (a + 1) + (a + 1) :=
        Nat.add_lt_add_left hj _
    _ = (i.val + 1) * (a + 1) := by ring
    _ ≤ (r' + 1) * (a + 1) := Nat.mul_le_mul_right _ (by omega)

private lemma tcXpos_leaf_lt_tcLx {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    i.val * (a + 1) + j.val < tcLx a r' := by
  have h1 := tcXpos_leaf_lt i j
  have h2 := tcLx_eq a r'
  omega

private lemma tcXpos_endLeaf_lt_tcLx {a r' : ℕ} (e : Fin 2) :
    (r' + 1) * (a + 1) + e.val < tcLx a r' := by
  have he := e.isLt
  have h2 := tcLx_eq a r'
  omega

private lemma tcXpos_conn_lt_tcLx {a r' : ℕ} (i : Fin r') :
    (r' + 1) * (a + 1) + 2 + i.val < tcLx a r' := by
  have hi := i.isLt
  have h2 := tcLx_eq a r'
  omega

private lemma tcXpos_tcXOfPos {a r' : ℕ} (p : Fin (tcLx a r')) :
    tcXpos (tcXOfPos p) = p.val := by
  unfold tcXOfPos
  split_ifs with h1 h2
  · show p.val / (a + 1) * (a + 1) + p.val % (a + 1) = p.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  · show (r' + 1) * (a + 1) + (p.val - (r' + 1) * (a + 1)) = p.val
    omega
  · show (r' + 1) * (a + 1) + 2 + (p.val - ((r' + 1) * (a + 1) + 2)) = p.val
    omega

private lemma tcXOfPos_of_leaf {a r' : ℕ} (p : Fin (tcLx a r'))
    (i : Fin (r' + 1)) (j : Fin (a + 1))
    (hp : p.val = i.val * (a + 1) + j.val) :
    tcXOfPos p = Sum.inl (i, j) := by
  have hlt := tcXpos_leaf_lt i j
  have hj := j.isLt
  have hdiv : (i.val * (a + 1) + j.val) / (a + 1) = i.val := by
    have h0 : j.val / (a + 1) = 0 :=
      Nat.div_eq_of_lt_le (by simp)
        (by simp only [zero_add, one_mul]; exact hj)
    rw [Nat.mul_comm i.val (a + 1), Nat.mul_add_div (show 0 < a + 1 by omega), h0,
      Nat.add_zero]
  have hmod : (i.val * (a + 1) + j.val) % (a + 1) = j.val :=
    Nat.mul_add_mod_of_lt hj
  unfold tcXOfPos
  rw [dif_pos (show p.val < (r' + 1) * (a + 1) by omega)]
  refine congrArg Sum.inl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · show p.val / (a + 1) = i.val
    rw [hp]
    exact hdiv
  · show p.val % (a + 1) = j.val
    rw [hp]
    exact hmod

private lemma tcXOfPos_of_endLeaf {a r' : ℕ} (p : Fin (tcLx a r')) (e : Fin 2)
    (hp : p.val = (r' + 1) * (a + 1) + e.val) :
    tcXOfPos p = Sum.inr (Sum.inl e) := by
  have he := e.isLt
  unfold tcXOfPos
  rw [dif_neg (show ¬ p.val < (r' + 1) * (a + 1) by omega),
    dif_pos (show p.val < (r' + 1) * (a + 1) + 2 by omega)]
  refine congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext ?_)
  show p.val - (r' + 1) * (a + 1) = e.val
  omega

private lemma tcXOfPos_of_conn {a r' : ℕ} (p : Fin (tcLx a r')) (i : Fin r')
    (hp : p.val = (r' + 1) * (a + 1) + 2 + i.val) :
    tcXOfPos p = Sum.inr (Sum.inr (Sum.inl i)) := by
  have hi := i.isLt
  unfold tcXOfPos
  rw [dif_neg (show ¬ p.val < (r' + 1) * (a + 1) by omega),
    dif_neg (show ¬ p.val < (r' + 1) * (a + 1) + 2 by omega)]
  refine congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x))) (Fin.ext ?_)
  show p.val - ((r' + 1) * (a + 1) + 2) = i.val
  omega

private lemma tcXOfPos_eq_leaf_iff {a r' : ℕ} (p : Fin (tcLx a r'))
    (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    tcXOfPos p = Sum.inl (i, j) ↔ p.val = i.val * (a + 1) + j.val := by
  constructor
  · intro h
    have := congrArg tcXpos h
    rw [tcXpos_tcXOfPos, tcXpos_leaf] at this
    exact this
  · exact tcXOfPos_of_leaf p i j

private lemma tcXOfPos_eq_endLeaf_iff {a r' : ℕ} (p : Fin (tcLx a r')) (e : Fin 2) :
    tcXOfPos p = Sum.inr (Sum.inl e) ↔
      p.val = (r' + 1) * (a + 1) + e.val := by
  constructor
  · intro h
    have := congrArg tcXpos h
    rw [tcXpos_tcXOfPos, tcXpos_endLeaf] at this
    exact this
  · exact tcXOfPos_of_endLeaf p e

private lemma tcXOfPos_eq_conn_iff {a r' : ℕ} (p : Fin (tcLx a r')) (i : Fin r') :
    tcXOfPos p = Sum.inr (Sum.inr (Sum.inl i)) ↔
      p.val = (r' + 1) * (a + 1) + 2 + i.val := by
  constructor
  · intro h
    have := congrArg tcXpos h
    rw [tcXpos_tcXOfPos, tcXpos_conn] at this
    exact this
  · exact tcXOfPos_of_conn p i

/-- Copies are indexed by (block, element). -/
private abbrev tcCT (a r' : ℕ) : Type :=
  Fin ((a + 2) ^ 2 + 1) × Fin ((r' + 1) * (a + 2) + 1)

/-- Shared terminals: coordinate terminals per block, plus `a + 2` slacks. -/
private abbrev tcTerm (a r' : ℕ) : Type :=
  (Fin ((a + 2) ^ 2 + 1) × Fin (r' + 1)) ⊕ Fin (a + 2)

/-- All vertices: per-copy internal vertices, plus shared terminals. -/
private abbrev tcV (a r' : ℕ) : Type :=
  (tcCT a r' × tcIV a r') ⊕ tcTerm a r'

/-- Core edges of one gadget: leaf edges, end-leaf edges, connector edges. -/
private abbrev tcCoreE (a r' : ℕ) : Type :=
  (Fin (r' + 1) × Fin (a + 1)) ⊕ Fin 2 ⊕ (Fin r' × Fin 2)

/-- Centre reached by an end leaf. -/
private def tcCentreEnd {r' : ℕ} (e : Fin 2) : Fin (r' + 1) :=
  if e.val = 0 then ⟨0, by omega⟩ else ⟨r', by omega⟩

private lemma tcCentreEnd_val {r' : ℕ} (e : Fin 2) :
    (tcCentreEnd (r' := r') e).val = if e.val = 0 then 0 else r' := by
  unfold tcCentreEnd
  split_ifs <;> rfl

/-- Centre reached by one side of a connector edge. -/
private def tcConnCentre {r' : ℕ} (p : Fin r') (s : Fin 2) : Fin (r' + 1) :=
  if s.val = 0 then ⟨p.val, by have := p.isLt; omega⟩
  else ⟨p.val + 1, by have := p.isLt; omega⟩

private lemma tcConnCentre_val {r' : ℕ} (p : Fin r') (s : Fin 2) :
    (tcConnCentre p s).val = if s.val = 0 then p.val else p.val + 1 := by
  unfold tcConnCentre
  split_ifs <;> rfl

/-- Ends of a core edge, as internal vertices of one gadget. -/
private def tcCoreEnds {a r' : ℕ} : tcCoreE a r' → Sym2 (tcIV a r')
  | Sum.inl (i, j) =>
      Sym2.mk (Sum.inr (Sum.inr (Sum.inr i))) (Sum.inl (i, j))
  | Sum.inr (Sum.inl e) =>
      Sym2.mk (Sum.inr (Sum.inr (Sum.inr (tcCentreEnd e)))) (Sum.inr (Sum.inl e))
  | Sum.inr (Sum.inr (p, s)) =>
      Sym2.mk (Sum.inr (Sum.inr (Sum.inl p)))
        (Sum.inr (Sum.inr (Sum.inr (tcConnCentre p s))))

private lemma tcCoreEnds_leaf {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    tcCoreEnds (Sum.inl (i, j) : tcCoreE a r') =
      Sym2.mk (Sum.inr (Sum.inr (Sum.inr i))) (Sum.inl (i, j)) := rfl

private lemma tcCoreEnds_endLeaf {a r' : ℕ} (e : Fin 2) :
    tcCoreEnds (Sum.inr (Sum.inl e) : tcCoreE a r') =
      Sym2.mk (Sum.inr (Sum.inr (Sum.inr (tcCentreEnd e)))) (Sum.inr (Sum.inl e)) :=
  rfl

private lemma tcCoreEnds_conn {a r' : ℕ} (p : Fin r') (s : Fin 2) :
    tcCoreEnds (Sum.inr (Sum.inr (p, s)) : tcCoreE a r') =
      Sym2.mk (Sum.inr (Sum.inr (Sum.inl p)))
        (Sum.inr (Sum.inr (Sum.inr (tcConnCentre p s)))) := rfl

/-- Total terminal slots per element. -/
private def tcT (a r' : ℕ) : ℕ := (r' + 1) * (a + 3) * (a + 1) + (a + 3)

/-- Sum of coordinate values of one element. -/
private def tcWt {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) : ℕ :=
  ∑ j, (s i j).val

/-- Padding amount for one element. -/
private def tcDv {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) : ℕ :=
  tcT a r' - tcWt s i

/-- Terminal counts: coordinate values, then greedy slack distribution. -/
private def tcCnt {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (τ : Fin (r' + 1 + (a + 2))) : ℕ :=
  if h : τ.val < r' + 1 then (s i ⟨τ.val, h⟩).val
  else min (tcLx a r') (tcDv s i - (τ.val - (r' + 1)) * tcLx a r')

/-- Prefix sums of terminal counts (slot token offsets). -/
private def tcPrefix {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (τ : Fin (r' + 1 + (a + 2))) : ℕ :=
  ∑ τ' ∈ Finset.univ.filter (· < τ), tcCnt s i τ'

/-- Terminal vertex reached by a slot with terminal index `τ`. -/
private def tcSlotTerm {a r' : ℕ} (c : tcCT a r') (τ : Fin (r' + 1 + (a + 2))) :
    tcTerm a r' :=
  if h : τ.val < r' + 1 then Sum.inl (c.1, ⟨τ.val, h⟩)
  else Sum.inr ⟨τ.val - (r' + 1), by have := τ.isLt; omega⟩

/-- Colour-0 internal vertex reached by a terminal slot. -/
private def tcSlotX {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (σ : Σ τ, Fin (tcCnt s c.2 τ)) : tcIV a r' :=
  tcXOfPos ⟨(tcPrefix s c.2 σ.1 + σ.2.val) % tcLx a r',
    Nat.mod_lt _ (tcLx_pos a r')⟩

/-- Edge indices of one gadget copy. -/
private abbrev tcGE {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') : Type :=
  tcCoreE a r' ⊕ (Σ τ, Fin (tcCnt s c.2 τ))

/-- Ends of a global edge index. -/
private def tcEnds {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3)) :
    (Σ c, tcGE s c) → Sym2 (tcV a r')
  | ⟨c, Sum.inl ce⟩ => Sym2.map (fun iv => Sum.inl (c, iv)) (tcCoreEnds ce)
  | ⟨c, Sum.inr σ⟩ =>
      Sym2.mk (Sum.inl (c, tcSlotX s c σ)) (Sum.inr (tcSlotTerm c σ.1))

private lemma tcEnds_core {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (ce : tcCoreE a r') :
    tcEnds s ⟨c, Sum.inl ce⟩ =
      Sym2.map (fun iv => Sum.inl (c, iv)) (tcCoreEnds ce) := rfl

private lemma tcEnds_slot {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (σ : Σ τ, Fin (tcCnt s c.2 τ)) :
    tcEnds s ⟨c, Sum.inr σ⟩ =
      Sym2.mk (Sum.inl (c, tcSlotX s c σ)) (Sum.inr (tcSlotTerm c σ.1)) := rfl

/-- Bipartite colouring: colour-0 internal vertices `0`, centres and
terminals `1`. -/
private def tcColour {a r' : ℕ} : tcV a r' → Fin 2
  | Sum.inl (_, Sum.inr (Sum.inr (Sum.inr _))) => 1
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Greedy slack distribution sums to the padded amount. -/
private lemma tcSlackSum (Lx : ℕ) : ∀ (A D : ℕ), D ≤ A * Lx →
    ∑ a : Fin A, min Lx (D - a.val * Lx) = D := by
  intro A
  induction A with
  | zero =>
    intro D hD
    simp only [zero_mul] at hD
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero hD
    subst hD0
    simp
  | succ A ih =>
    intro D hD
    rw [Fin.sum_univ_succ]
    have hsucc : ∀ x : Fin A,
        min Lx (D - x.succ.val * Lx) = min Lx ((D - Lx) - x.val * Lx) := by
      intro x
      simp only [Fin.val_succ]
      congr 1
      have hmul : (x.val + 1) * Lx = x.val * Lx + Lx := by ring
      omega
    have hsum : (∑ x : Fin A, min Lx (D - x.succ.val * Lx)) =
        ∑ x : Fin A, min Lx ((D - Lx) - x.val * Lx) :=
      Finset.sum_congr rfl (fun x _ => hsucc x)
    rw [hsum]
    have hmul : (A + 1) * Lx = A * Lx + Lx := by ring
    have ih' := ih (D - Lx) (by omega)
    rw [ih']
    simp only [Fin.val_zero, zero_mul, Nat.sub_zero]
    rcases le_total D Lx with h | h
    · rw [min_eq_right h]
      omega
    · rw [min_eq_left h]
      omega

private lemma tcWt_le {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) : tcWt s i ≤ tcT a r' := by
  haveI : NeZero (a + 3) := ⟨by omega⟩
  have hval : ∀ j : Fin (r' + 1), (s i j).val ≤ a + 2 := by
    intro j
    have := ZMod.val_lt (s i j)
    omega
  have h1 : (a + 2) ≤ (a + 3) * (a + 1) := by
    have hexp : (a + 3) * (a + 1) = a * a + 4 * a + 3 := by ring
    omega
  have h2 : (r' + 1) * (a + 2) ≤ (r' + 1) * ((a + 3) * (a + 1)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : (r' + 1) * ((a + 3) * (a + 1)) = (r' + 1) * (a + 3) * (a + 1) := by ring
  calc tcWt s i = ∑ j, (s i j).val := rfl
    _ ≤ ∑ _j : Fin (r' + 1), (a + 2) := Finset.sum_le_sum (fun j _ => hval j)
    _ = (r' + 1) * (a + 2) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ (r' + 1) * (a + 3) * (a + 1) + (a + 3) := by omega
    _ = tcT a r' := rfl

private lemma tcT_le_slackCap {a r' : ℕ} :
    tcT a r' ≤ (a + 2) * tcLx a r' := by
  have h1 : (a + 2) * tcLx a r' = tcT a r' + r' := by
    simp only [tcLx, tcT]
    ring
  omega

private lemma tcCnt_of_val_lt {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (τ : Fin (r' + 1 + (a + 2)))
    (h : τ.val < r' + 1) :
    tcCnt s i τ = (s i ⟨τ.val, h⟩).val := by
  unfold tcCnt
  rw [dif_pos h]

private lemma tcCnt_of_not_lt {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (τ : Fin (r' + 1 + (a + 2)))
    (h : ¬ τ.val < r' + 1) :
    tcCnt s i τ = min (tcLx a r') (tcDv s i - (τ.val - (r' + 1)) * tcLx a r') := by
  unfold tcCnt
  rw [dif_neg h]

private lemma tcCnt_coord {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (j : Fin (r' + 1)) :
    tcCnt s i (Fin.castAdd (a + 2) j) = (s i j).val := by
  have hlt : (Fin.castAdd (a + 2) j).val < r' + 1 := by
    simp only [Fin.val_castAdd]
    exact j.isLt
  rw [tcCnt_of_val_lt s i _ hlt]
  refine congrArg (fun x => (s i x).val) (Fin.ext ?_)
  rfl

private lemma tcCnt_slack {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (x : Fin (a + 2)) :
    tcCnt s i (Fin.natAdd (r' + 1) x) =
      min (tcLx a r') (tcDv s i - x.val * tcLx a r') := by
  have hnot : ¬ (Fin.natAdd (r' + 1) x).val < r' + 1 := by
    simp only [Fin.val_natAdd]
    omega
  rw [tcCnt_of_not_lt s i _ hnot]
  simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]

private lemma tcCnt_le_tcLx {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (τ : Fin (r' + 1 + (a + 2))) :
    tcCnt s i τ ≤ tcLx a r' := by
  haveI : NeZero (a + 3) := ⟨by omega⟩
  unfold tcCnt
  split_ifs with h
  · have hv := ZMod.val_lt (s i ⟨τ.val, h⟩)
    have hle : a + 2 ≤ tcLx a r' := by
      rw [tcLx_eq]
      have h1 : (a + 1) ≤ (r' + 1) * (a + 1) := by
        calc a + 1 = 1 * (a + 1) := by ring
          _ ≤ (r' + 1) * (a + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · exact min_le_left _ _

private lemma tcSum_cnt {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) :
    ∑ τ, tcCnt s i τ = tcT a r' := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin (r' + 1), tcCnt s i (Fin.castAdd (a + 2) j)) =
      ∑ j, (s i j).val :=
    Finset.sum_congr rfl (fun j _ => tcCnt_coord s i j)
  have h2 : (∑ x : Fin (a + 2), tcCnt s i (Fin.natAdd (r' + 1) x)) =
      ∑ x : Fin (a + 2), min (tcLx a r') (tcDv s i - x.val * tcLx a r') :=
    Finset.sum_congr rfl (fun x _ => tcCnt_slack s i x)
  rw [h1, h2]
  have hDle : tcDv s i ≤ (a + 2) * tcLx a r' := by
    unfold tcDv
    exact le_trans (Nat.sub_le _ _) tcT_le_slackCap
  rw [tcSlackSum (tcLx a r') (a + 2) (tcDv s i) hDle]
  have hw : tcWt s i ≤ tcT a r' := tcWt_le s i
  show (∑ j, (s i j).val) + (tcT a r' - ∑ j, (s i j).val) = tcT a r'
  have hw2 : (∑ j, (s i j).val) ≤ tcT a r' := hw
  omega

private lemma tcPrefix_add_le {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) (τ : Fin (r' + 1 + (a + 2))) :
    tcPrefix s i τ + tcCnt s i τ ≤ tcT a r' := by
  have hsum := tcSum_cnt s i
  have hnot : τ ∉ Finset.univ.filter (· < τ) := by simp
  calc tcPrefix s i τ + tcCnt s i τ
      = ∑ τ' ∈ insert τ (Finset.univ.filter (· < τ)), tcCnt s i τ' := by
        rw [Finset.sum_insert hnot]
        unfold tcPrefix
        omega
    _ ≤ ∑ τ', tcCnt s i τ' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
    _ = tcT a r' := hsum

private lemma tcPrefix_sep {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) {τ₁ τ₂ : Fin (r' + 1 + (a + 2))}
    (hτ : τ₁ < τ₂) :
    tcPrefix s i τ₁ + tcCnt s i τ₁ ≤ tcPrefix s i τ₂ := by
  have hsub : insert τ₁ (Finset.univ.filter (· < τ₁)) ⊆
      Finset.univ.filter (· < τ₂) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hx
    · exact hτ
    · exact lt_trans hx hτ
  have hnot : τ₁ ∉ Finset.univ.filter (· < τ₁) := by simp
  calc tcPrefix s i τ₁ + tcCnt s i τ₁
      = ∑ τ' ∈ insert τ₁ (Finset.univ.filter (· < τ₁)), tcCnt s i τ' := by
        rw [Finset.sum_insert hnot]
        unfold tcPrefix
        omega
    _ ≤ ∑ τ' ∈ Finset.univ.filter (· < τ₂), tcCnt s i τ' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = tcPrefix s i τ₂ := rfl

/-- Token position of a slot. -/
private def tcSlotPhi {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) :
    (Σ τ, Fin (tcCnt s i τ)) → Fin (tcT a r') :=
  fun σ => ⟨tcPrefix s i σ.1 + σ.2.val, by
    have h1 := tcPrefix_add_le s i σ.1
    have h2 := σ.2.isLt
    omega⟩

private lemma tcSlotPhi_injective {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) :
    Function.Injective (tcSlotPhi s i) := by
  intro σ₁ σ₂ h
  obtain ⟨τ₁, t₁⟩ := σ₁
  obtain ⟨τ₂, t₂⟩ := σ₂
  have hv : tcPrefix s i τ₁ + t₁.val = tcPrefix s i τ₂ + t₂.val :=
    congrArg Fin.val h
  rcases lt_trichotomy τ₁ τ₂ with hτ | hτ | hτ
  · have hsep := tcPrefix_sep s i hτ
    have ht1 := t₁.isLt
    exact absurd hv (by omega)
  · subst hτ
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht
    rfl
  · have hsep := tcPrefix_sep s i hτ
    have ht2 := t₂.isLt
    exact absurd hv (by omega)

private lemma tcSlotPhi_bijective {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (i : Fin ((r' + 1) * (a + 2) + 1)) :
    Function.Bijective (tcSlotPhi s i) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨tcSlotPhi_injective s i, ?_⟩
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact tcSum_cnt s i

/-- Number of tokens landing on position `p`, by round-robin. -/
private lemma tcCard_mod_eq (a r' : ℕ) (p : ℕ) (hp : p < tcLx a r') :
    (Finset.univ.filter (fun n : Fin (tcT a r') => n.val % tcLx a r' = p)).card =
      if p < (r' + 1) * (a + 1) + 2 then a + 2 else a + 1 := by
  have hT : tcT a r' = (a + 1) * tcLx a r' + ((r' + 1) * (a + 1) + 2) := by
    simp only [tcT, tcLx]
    ring
  have hLx := tcLx_pos a r'
  have hLxeq := tcLx_eq a r'
  have hTle : tcT a r' ≤ (a + 2) * tcLx a r' := by
    have e1 : (a + 2) * tcLx a r' = (a + 1) * tcLx a r' + tcLx a r' := by ring
    omega
  set cap := if p < (r' + 1) * (a + 1) + 2 then a + 2 else a + 1 with hcapdef
  have hbound : ∀ t < cap, p + t * tcLx a r' < tcT a r' := by
    intro t ht
    have e1 : (a + 1) * tcLx a r' = a * tcLx a r' + tcLx a r' := by ring
    by_cases hp2 : p < (r' + 1) * (a + 1) + 2
    · rw [hcapdef, if_pos hp2] at ht
      have h1 : t * tcLx a r' ≤ (a + 1) * tcLx a r' :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [hcapdef, if_neg hp2] at ht
      have h1 : t * tcLx a r' ≤ a * tcLx a r' :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  rw [← Finset.card_range cap]
  refine Finset.card_bij' (fun n _ => n.val / tcLx a r')
    (fun t ht => ⟨p + t * tcLx a r', hbound t (Finset.mem_range.mp ht)⟩) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    rw [Finset.mem_range]
    have hdm : (n.val / tcLx a r') * tcLx a r' + p = n.val := by
      have h := Nat.div_add_mod n.val (tcLx a r')
      rw [hn, Nat.mul_comm (tcLx a r') (n.val / tcLx a r')] at h
      exact h
    by_cases hp2 : p < (r' + 1) * (a + 1) + 2
    · rw [hcapdef, if_pos hp2]
      exact (Nat.div_lt_iff_lt_mul hLx).mpr (lt_of_lt_of_le n.isLt hTle)
    · rw [hcapdef, if_neg hp2]
      by_contra hge
      push_neg at hge
      have hge2 : (a + 1) * tcLx a r' ≤ (n.val / tcLx a r') * tcLx a r' :=
        Nat.mul_le_mul_right _ hge
      have hnT := n.isLt
      omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show (p + t * tcLx a r') % tcLx a r' = p
    rw [Nat.mul_comm t (tcLx a r'), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    apply Fin.ext
    show p + (n.val / tcLx a r') * tcLx a r' = n.val
    have h := Nat.div_add_mod n.val (tcLx a r')
    rw [hn, Nat.mul_comm (tcLx a r') (n.val / tcLx a r')] at h
    omega
  · intro t ht
    show (p + t * tcLx a r') / tcLx a r' = t
    have h0 : p / tcLx a r' = 0 :=
      Nat.div_eq_of_lt_le (by simp)
        (by simp only [zero_add, one_mul]; exact hp)
    rw [Nat.mul_comm t (tcLx a r'), Nat.add_mul_div_left _ _ hLx, h0, Nat.zero_add]

private lemma tcCard_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {p : α ⊕ β → Prop} [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun x => p (Sum.inl x))).card +
      (Finset.univ.filter (fun x => p (Sum.inr x))).card := by
  have hEq : Finset.univ.filter p =
      (Finset.univ.filter (fun x => p (Sum.inl x))).image Sum.inl ∪
      (Finset.univ.filter (fun x => p (Sum.inr x))).image Sum.inr := by
    ext y
    cases y with
    | inl x =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · intro hy
        exact Or.inl ⟨x, hy, rfl⟩
      · rintro (⟨z, hz, hzz⟩ | ⟨z, hz, hzz⟩)
        · have hzx : z = x := Sum.inl.inj hzz
          subst hzx
          exact hz
        · simp at hzz
    | inr x =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · intro hy
        exact Or.inr ⟨x, hy, rfl⟩
      · rintro (⟨z, hz, hzz⟩ | ⟨z, hz, hzz⟩)
        · simp at hzz
        · have hzx : z = x := Sum.inr.inj hzz
          subst hzx
          exact hz
  have hdisj : Disjoint
      ((Finset.univ.filter (fun x => p (Sum.inl x))).image Sum.inl)
      ((Finset.univ.filter (fun x => p (Sum.inr x))).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy1
    obtain ⟨x', _, hx'⟩ := Finset.mem_image.mp hy2
    rw [← hx] at hx'
    simp at hx'
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private lemma tcCard_filter_sigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] {p : (Σ i, β i) → Prop} [DecidablePred p] :
    (Finset.univ.filter p).card =
      ∑ c, (Finset.univ.filter (fun x => p ⟨c, x⟩)).card := by
  have hEq : Finset.univ.filter p =
      Finset.univ.sigma (fun c => Finset.univ.filter (fun x => p ⟨c, x⟩)) := by
    ext ⟨c, x⟩
    simp [Finset.mem_sigma]
  rw [hEq, Finset.card_sigma]

private lemma tcCard_filter_sigma_fiber {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [DecidableEq ι] {p : (Σ i, β i) → Prop}
    [DecidablePred p] (c : ι) :
    (Finset.univ.filter (fun e : Σ i, β i => e.1 = c ∧ p e)).card =
      (Finset.univ.filter (fun x => p ⟨c, x⟩)).card := by
  rw [tcCard_filter_sigma]
  rw [Finset.sum_eq_single c]
  · congr 1
    exact Finset.filter_congr (fun x _ => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)
  · intro c' _ hc'
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hc' hx.1
  · simp

private lemma tcMem_ends_core {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (ce : tcCoreE a r') (iv : tcIV a r') :
    Sum.inl (c, iv) ∈ tcEnds s ⟨c, Sum.inl ce⟩ ↔ iv ∈ tcCoreEnds ce := by
  rw [tcEnds_core]
  constructor
  · intro h
    obtain ⟨b, hb, hbb⟩ := Sym2.mem_map.mp h
    have h2 : (c, b) = (c, iv) := Sum.inl.inj hbb
    have h3 : b = iv := (Prod.ext_iff.mp h2).2
    subst h3
    exact hb
  · intro h
    exact Sym2.mem_map.mpr ⟨iv, h, rfl⟩

private lemma tcMem_ends_slot_left {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (σ : Σ τ, Fin (tcCnt s c.2 τ)) (iv : tcIV a r') :
    Sum.inl (c, iv) ∈ tcEnds s ⟨c, Sum.inr σ⟩ ↔ iv = tcSlotX s c σ := by
  simp [tcEnds_slot, Sym2.mem_iff, Prod.mk.injEq]

private lemma tcMem_ends_slot_right {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (σ : Σ τ, Fin (tcCnt s c.2 τ)) (τ : tcTerm a r') :
    Sum.inr τ ∈ tcEnds s ⟨c, Sum.inr σ⟩ ↔ τ = tcSlotTerm c σ.1 := by
  simp [tcEnds_slot, Sym2.mem_iff]

private lemma tcNotMem_term_core {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (ce : tcCoreE a r') (τ : tcTerm a r') :
    Sum.inr τ ∉ tcEnds s ⟨c, Sum.inl ce⟩ := by
  rw [tcEnds_core]
  intro h
  obtain ⟨b, _, hbb⟩ := Sym2.mem_map.mp h
  simp at hbb

private lemma tcNotMem_ends_of_ne {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    {c' c0 : tcCT a r'} (hc : c' ≠ c0) (iv : tcIV a r') (ge : tcGE s c') :
    Sum.inl (c0, iv) ∉ tcEnds s ⟨c', ge⟩ := by
  rcases ge with ce | σ
  · rw [tcEnds_core]
    intro h
    obtain ⟨b, _, hbb⟩ := Sym2.mem_map.mp h
    have h2 : (c', b) = (c0, iv) := Sum.inl.inj hbb
    exact hc (Prod.ext_iff.mp h2).1
  · rw [tcEnds_slot, Sym2.mem_iff]
    rintro (h | h)
    · have h2 : (c0, iv) = (c', tcSlotX s c' σ) := Sum.inl.inj h
      exact hc ((Prod.ext_iff.mp h2).1.symm)
    · simp at h

private lemma tcXOfPos_ne_centre {a r' : ℕ} (q : Fin (tcLx a r'))
    (i : Fin (r' + 1)) :
    tcXOfPos q ≠ Sum.inr (Sum.inr (Sum.inr i)) := by
  unfold tcXOfPos
  split_ifs <;> simp

private lemma tcCentreEnd_zero {r' : ℕ} :
    tcCentreEnd (r' := r') (0 : Fin 2) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [tcCentreEnd_val]
  simp

private lemma tcCentreEnd_one {r' : ℕ} :
    tcCentreEnd (r' := r') (1 : Fin 2) = ⟨r', by omega⟩ := by
  apply Fin.ext
  rw [tcCentreEnd_val]
  simp

private lemma tcConnCentre_val_zero {r' : ℕ} (p : Fin r') :
    (tcConnCentre p (0 : Fin 2)).val = p.val := by
  rw [tcConnCentre_val]
  simp

private lemma tcConnCentre_val_one {r' : ℕ} (p : Fin r') :
    (tcConnCentre p (1 : Fin 2)).val = p.val + 1 := by
  rw [tcConnCentre_val]
  simp

private lemma tcSlotCard_eq {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c0 : tcCT a r') (iv : tcIV a r')
    (hiv : ∀ q : Fin (tcLx a r'), tcXOfPos q = iv ↔ q.val = tcXpos iv)
    (hpos : tcXpos iv < tcLx a r') :
    (Finset.univ.filter (fun σ : Σ τ, Fin (tcCnt s c0.2 τ) =>
      Sum.inl (c0, iv) ∈ tcEnds s ⟨c0, Sum.inr σ⟩)).card =
      if tcXpos iv < (r' + 1) * (a + 1) + 2 then a + 2 else a + 1 := by
  have hσ : ∀ σ : Σ τ, Fin (tcCnt s c0.2 τ),
      (Sum.inl (c0, iv) ∈ tcEnds s ⟨c0, Sum.inr σ⟩) ↔
        (tcPrefix s c0.2 σ.1 + σ.2.val) % tcLx a r' = tcXpos iv := by
    intro σ
    rw [tcMem_ends_slot_left]
    exact eq_comm.trans (hiv ⟨(tcPrefix s c0.2 σ.1 + σ.2.val) % tcLx a r',
      Nat.mod_lt _ (tcLx_pos a r')⟩)
  rw [Finset.filter_congr (fun σ _ => hσ σ), ← tcCard_mod_eq a r' (tcXpos iv) hpos]
  set e := Equiv.ofBijective (tcSlotPhi s c0.2) (tcSlotPhi_bijective s c0.2) with he
  refine Finset.card_bij' (fun σ _ => tcSlotPhi s c0.2 σ)
    (fun n _ => e.symm n) ?_ ?_ ?_ ?_
  · intro σ hσmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσmem ⊢
    exact hσmem
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    have hφ : tcSlotPhi s c0.2 (e.symm n) = n := Equiv.apply_symm_apply e n
    have hval : (tcSlotPhi s c0.2 (e.symm n)).val % tcLx a r' = tcXpos iv := by
      rw [hφ]
      exact hn
    exact hval
  · intro σ _
    exact Equiv.symm_apply_apply e σ
  · intro n _
    exact Equiv.apply_symm_apply e n

private lemma tcSlotCard_centre {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c0 : tcCT a r') (i : Fin (r' + 1)) :
    (Finset.univ.filter (fun σ : Σ τ, Fin (tcCnt s c0.2 τ) =>
      Sum.inl (c0, Sum.inr (Sum.inr (Sum.inr i))) ∈
        tcEnds s ⟨c0, Sum.inr σ⟩)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [tcMem_ends_slot_left] at hσ
  exact tcXOfPos_ne_centre _ i hσ.symm

private lemma tcCoreCard_leaf_centre {a r' : ℕ} (i : Fin (r' + 1)) :
    (Finset.univ.filter (fun ce : Fin (r' + 1) × Fin (a + 1) =>
      Sum.inr (Sum.inr (Sum.inr i)) ∈ tcCoreEnds (Sum.inl ce))).card = a + 1 := by
  have hEq : Finset.univ.filter (fun ce : Fin (r' + 1) × Fin (a + 1) =>
        Sum.inr (Sum.inr (Sum.inr i)) ∈ tcCoreEnds (Sum.inl ce)) =
      Finset.univ.image (Prod.mk i) := by
    ext ⟨i', j'⟩
    simp [tcCoreEnds_leaf, Sym2.mem_iff, Prod.mk.injEq]
  rw [hEq, Finset.card_image_of_injective _ (fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact h.2), Finset.card_univ, Fintype.card_fin]

private lemma tcCoreCard_leaf_leaf {a r' : ℕ} (i0 : Fin (r' + 1)) (j0 : Fin (a + 1)) :
    (Finset.univ.filter (fun ce : Fin (r' + 1) × Fin (a + 1) =>
      Sum.inl (i0, j0) ∈ tcCoreEnds (Sum.inl ce))).card = 1 := by
  have hEq : Finset.univ.filter (fun ce : Fin (r' + 1) × Fin (a + 1) =>
        Sum.inl (i0, j0) ∈ tcCoreEnds (Sum.inl ce)) = {(i0, j0)} := by
    ext ⟨i', j'⟩
    simp [tcCoreEnds_leaf, Sym2.mem_iff, Prod.mk.injEq, Prod.ext_iff] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  rw [hEq, Finset.card_singleton]

private lemma tcCoreCard_leaf_endLeaf {a r' : ℕ} (e : Fin 2) :
    (Finset.univ.filter (fun ce : Fin (r' + 1) × Fin (a + 1) =>
      Sum.inr (Sum.inl e) ∈ tcCoreEnds (Sum.inl ce))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨i', j'⟩ hce
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tcCoreEnds_leaf,
    Sym2.mem_iff] at hce
  simp at hce

private lemma tcCoreCard_leaf_conn {a r' : ℕ} (p : Fin r') :
    (Finset.univ.filter (fun ce : Fin (r' + 1) × Fin (a + 1) =>
      Sum.inr (Sum.inr (Sum.inl p)) ∈ tcCoreEnds (Sum.inl ce))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨i', j'⟩ hce
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tcCoreEnds_leaf,
    Sym2.mem_iff] at hce
  simp at hce

private lemma tcCoreCard_end_centre {a r' : ℕ} (i : Fin (r' + 1)) :
    (Finset.univ.filter (fun e : Fin 2 =>
      (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inl e)))).card =
      (if i.val = 0 then 1 else 0) + (if i.val = r' then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_two]
  have ht0 : (if (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inl (0 : Fin 2))) then (1 : ℕ) else 0) =
      if i.val = 0 then 1 else 0 := by
    by_cases hi : i.val = 0 <;>
      simp [tcCoreEnds_endLeaf, tcCentreEnd_zero, Sym2.mem_iff, hi, Fin.ext_iff]
  have ht1 : (if (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inl (1 : Fin 2))) then (1 : ℕ) else 0) =
      if i.val = r' then 1 else 0 := by
    by_cases hi : i.val = r' <;>
      simp [tcCoreEnds_endLeaf, tcCentreEnd_one, Sym2.mem_iff, hi, Fin.ext_iff]
  rw [ht0, ht1]

private lemma tcCoreCard_end_endLeaf {a r' : ℕ} (e0 : Fin 2) :
    (Finset.univ.filter (fun e : Fin 2 =>
      (Sum.inr (Sum.inl e0) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inl e)))).card = 1 := by
  have hEq : Finset.univ.filter (fun e : Fin 2 =>
        (Sum.inr (Sum.inl e0) : tcIV a r') ∈
          tcCoreEnds (Sum.inr (Sum.inl e))) = {e0} := by
    ext e'
    simp [tcCoreEnds_endLeaf, Sym2.mem_iff] <;> exact eq_comm
  rw [hEq, Finset.card_singleton]

private lemma tcCoreCard_end_leaf {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    (Finset.univ.filter (fun e : Fin 2 =>
      (Sum.inl (i, j) : tcIV a r') ∈ tcCoreEnds (Sum.inr (Sum.inl e)))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e hce
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tcCoreEnds_endLeaf,
    Sym2.mem_iff] at hce
  simp at hce

private lemma tcCoreCard_end_conn {a r' : ℕ} (p : Fin r') :
    (Finset.univ.filter (fun e : Fin 2 =>
      (Sum.inr (Sum.inr (Sum.inl p)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inl e)))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e hce
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tcCoreEnds_endLeaf,
    Sym2.mem_iff] at hce
  simp at hce

private lemma tcCoreCard_conn_conn {a r' : ℕ} (p0 : Fin r') :
    (Finset.univ.filter (fun ce : Fin r' × Fin 2 =>
      (Sum.inr (Sum.inr (Sum.inl p0)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inr ce)))).card = 2 := by
  have hEq : Finset.univ.filter (fun ce : Fin r' × Fin 2 =>
        (Sum.inr (Sum.inr (Sum.inl p0)) : tcIV a r') ∈
          tcCoreEnds (Sum.inr (Sum.inr ce))) =
      {(p0, (0 : Fin 2)), (p0, (1 : Fin 2))} := by
    ext ⟨p, s⟩
    fin_cases s <;> simp [tcCoreEnds_conn, Sym2.mem_iff, Prod.mk.injEq] <;> exact eq_comm
  rw [hEq, Finset.card_pair (by simp)]

private lemma tcCoreCard_conn_leaf {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    (Finset.univ.filter (fun ce : Fin r' × Fin 2 =>
      (Sum.inl (i, j) : tcIV a r') ∈ tcCoreEnds (Sum.inr (Sum.inr ce)))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨p, s⟩ hce
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tcCoreEnds_conn,
    Sym2.mem_iff] at hce
  simp at hce

private lemma tcCoreCard_conn_endLeaf {a r' : ℕ} (e : Fin 2) :
    (Finset.univ.filter (fun ce : Fin r' × Fin 2 =>
      (Sum.inr (Sum.inl e) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inr ce)))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨p, s⟩ hce
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tcCoreEnds_conn,
    Sym2.mem_iff] at hce
  simp at hce

private lemma tcCoreCard_conn_centre {a r' : ℕ} (i : Fin (r' + 1)) :
    (Finset.univ.filter (fun ce : Fin r' × Fin 2 =>
      (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inr ce)))).card =
      (if i.val < r' then 1 else 0) + (if 0 < i.val then 1 else 0) := by
  have hce : ∀ ce : Fin r' × Fin 2,
      ((Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r') ∈
        tcCoreEnds (Sum.inr (Sum.inr ce)) ↔
        (ce.2.val = 0 ∧ ce.1.val = i.val) ∨
          (ce.2.val ≠ 0 ∧ ce.1.val + 1 = i.val)) := by
    rintro ⟨p, s⟩
    by_cases hs : s.val = 0
    · have hcc : tcConnCentre p s = ⟨p.val, by have := p.isLt; omega⟩ := by
        apply Fin.ext
        rw [tcConnCentre_val]
        simp [hs]
      simp [tcCoreEnds_conn, hcc, Sym2.mem_iff, hs, Fin.ext_iff, eq_comm]
    · have hcc : tcConnCentre p s = ⟨p.val + 1, by have := p.isLt; omega⟩ := by
        apply Fin.ext
        rw [tcConnCentre_val]
        simp [hs]
      simp [tcCoreEnds_conn, hcc, Sym2.mem_iff, hs, Fin.ext_iff, eq_comm]
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hinner : ∀ p : Fin r',
      (∑ s : Fin 2, if (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r') ∈
          tcCoreEnds (Sum.inr (Sum.inr (p, s))) then (1 : ℕ) else 0) =
        (if p.val = i.val then 1 else 0) + (if p.val + 1 = i.val then 1 else 0) := by
    intro p
    rw [Fin.sum_univ_two]
    have h0 := hce (p, (0 : Fin 2))
    have h1 := hce (p, (1 : Fin 2))
    by_cases ha : p.val = i.val <;> by_cases hb : p.val + 1 = i.val <;>
      simp [h0, h1, ha, hb]
  rw [Finset.sum_congr rfl (fun p _ => hinner p), Finset.sum_add_distrib]
  have hsum0 : (∑ p : Fin r', if p.val = i.val then (1 : ℕ) else 0) =
      if i.val < r' then 1 else 0 := by
    by_cases hi : i.val < r'
    · rw [if_pos hi, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin r')]
      · rw [if_pos rfl]
      · intro b _ hb
        exact if_neg (fun hv => hb (Fin.ext hv))
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro p _
      exact if_neg (by have := p.isLt; omega)
  have hsum1 : (∑ p : Fin r', if p.val + 1 = i.val then (1 : ℕ) else 0) =
      if 0 < i.val then 1 else 0 := by
    by_cases hi : 0 < i.val
    · rw [if_pos hi]
      have hi' : i.val - 1 < r' := by have := i.isLt; omega
      rw [Finset.sum_eq_single (⟨i.val - 1, hi'⟩ : Fin r')]
      · rw [if_pos (show (i.val - 1) + 1 = i.val by omega)]
      · intro b _ hb
        exact if_neg (fun hv => hb (Fin.ext (show b.val = i.val - 1 by omega)))
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro p _
      exact if_neg (by omega)
  rw [hsum0, hsum1]

private lemma tcDegree_owncopy {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c0 : tcCT a r') (iv : tcIV a r') :
    (Finset.univ.filter (fun ge => Sum.inl (c0, iv) ∈ tcEnds s ⟨c0, ge⟩)).card =
      a + 3 := by
  have hEq : Finset.univ.filter (fun ce : tcCoreE a r' =>
        Sum.inl (c0, iv) ∈ tcEnds s ⟨c0, Sum.inl ce⟩) =
      Finset.univ.filter (fun ce => iv ∈ tcCoreEnds ce) :=
    Finset.filter_congr (fun ce _ => tcMem_ends_core s c0 ce iv)
  rw [tcCard_filter_sum, hEq, tcCard_filter_sum, tcCard_filter_sum]
  rcases iv with (⟨i, j⟩ | e | p | i)
  · rw [tcCoreCard_leaf_leaf, tcCoreCard_end_leaf, tcCoreCard_conn_leaf,
      tcSlotCard_eq s c0 (Sum.inl (i, j)) (fun q => tcXOfPos_eq_leaf_iff q i j)
        (by rw [tcXpos_leaf]; exact tcXpos_leaf_lt_tcLx i j),
      tcXpos_leaf, if_pos (show i.val * (a + 1) + j.val <
        (r' + 1) * (a + 1) + 2 by have := tcXpos_leaf_lt i j; omega)] <;> omega
  · rw [tcCoreCard_leaf_endLeaf, tcCoreCard_end_endLeaf, tcCoreCard_conn_endLeaf,
      tcSlotCard_eq s c0 (Sum.inr (Sum.inl e)) (fun q => tcXOfPos_eq_endLeaf_iff q e)
        (by rw [tcXpos_endLeaf]; exact tcXpos_endLeaf_lt_tcLx e),
      tcXpos_endLeaf, if_pos (show (r' + 1) * (a + 1) + e.val <
        (r' + 1) * (a + 1) + 2 by have := e.isLt; omega)] <;> omega
  · rw [tcCoreCard_leaf_conn, tcCoreCard_end_conn, tcCoreCard_conn_conn,
      tcSlotCard_eq s c0 (Sum.inr (Sum.inr (Sum.inl p)))
        (fun q => tcXOfPos_eq_conn_iff q p)
        (by rw [tcXpos_conn]; exact tcXpos_conn_lt_tcLx p),
      tcXpos_conn, if_neg (show ¬ (r' + 1) * (a + 1) + 2 + p.val <
        (r' + 1) * (a + 1) + 2 by omega)] <;> omega
  · rw [tcCoreCard_leaf_centre, tcCoreCard_end_centre, tcCoreCard_conn_centre,
      tcSlotCard_centre]
    have hi := i.isLt
    split_ifs <;> omega

private lemma tcDegree_eq {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c0 : tcCT a r') (iv : tcIV a r') :
    (Finset.univ.filter (fun e => Sum.inl (c0, iv) ∈ tcEnds s e)).card = a + 3 := by
  rw [tcCard_filter_sigma, Finset.sum_eq_single c0]
  · exact tcDegree_owncopy s c0 iv
  · intro c _ hc
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ge hge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hge
    exact tcNotMem_ends_of_ne s hc iv ge hge
  · simp

private lemma tcColour_centre {a r' : ℕ} (c : tcCT a r') (i : Fin (r' + 1)) :
    tcColour (Sum.inl (c, Sum.inr (Sum.inr (Sum.inr i))) : tcV a r') = 1 := rfl

private lemma tcColour_leaf {a r' : ℕ} (c : tcCT a r') (i : Fin (r' + 1))
    (j : Fin (a + 1)) :
    tcColour (Sum.inl (c, Sum.inl (i, j)) : tcV a r') = 0 := rfl

private lemma tcColour_endLeaf {a r' : ℕ} (c : tcCT a r') (e : Fin 2) :
    tcColour (Sum.inl (c, Sum.inr (Sum.inl e)) : tcV a r') = 0 := rfl

private lemma tcColour_conn {a r' : ℕ} (c : tcCT a r') (p : Fin r') :
    tcColour (Sum.inl (c, Sum.inr (Sum.inr (Sum.inl p))) : tcV a r') = 0 := rfl

private lemma tcColour_term {a r' : ℕ} (τ : tcTerm a r') :
    tcColour (Sum.inr τ : tcV a r') = 1 := rfl

private lemma tcColour_inl_XOfPos {a r' : ℕ} (c : tcCT a r') (q : Fin (tcLx a r')) :
    tcColour (Sum.inl (c, tcXOfPos q) : tcV a r') = 0 := by
  unfold tcXOfPos
  split_ifs <;> rfl

private lemma tcColour_inl_slotX {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (c : tcCT a r') (σ : Σ τ, Fin (tcCnt s c.2 τ)) :
    tcColour (Sum.inl (c, tcSlotX s c σ) : tcV a r') = 0 := by
  unfold tcSlotX
  exact tcColour_inl_XOfPos c _

private lemma tcEnds_ne_diag {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (e : Σ c, tcGE s c) (x : tcV a r') :
    tcEnds s e ≠ Sym2.mk x x := by
  intro he
  obtain ⟨c, ge⟩ := e
  rcases ge with ce | σ
  · rcases ce with (⟨i, j⟩ | e' | ⟨p, s'⟩)
    · rw [tcEnds_core, tcCoreEnds_leaf, Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1] at h2 <;> simp at h2
    · rw [tcEnds_core, tcCoreEnds_endLeaf, Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1] at h2 <;> simp at h2
    · rw [tcEnds_core, tcCoreEnds_conn, Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1] at h2 <;> simp at h2
  · rw [tcEnds_slot, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1] at h2 <;> simp at h2

private lemma tcColour_proper {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (e : Σ c, tcGE s c) (x y : tcV a r')
    (h : tcEnds s e = Sym2.mk x y) :
    tcColour x ≠ tcColour y := by
  obtain ⟨c, ge⟩ := e
  rcases ge with ce | σ
  · rcases ce with (⟨i, j⟩ | e' | ⟨p, s'⟩)
    · rw [tcEnds_core, tcCoreEnds_leaf, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [tcColour_centre, tcColour_leaf] <;> decide
    · rw [tcEnds_core, tcCoreEnds_endLeaf, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [tcColour_centre, tcColour_endLeaf] <;> decide
    · rw [tcEnds_core, tcCoreEnds_conn, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [tcColour_conn, tcColour_centre] <;> decide
  · rw [tcEnds_slot, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [tcColour_inl_slotX, tcColour_term] <;> decide

/-- The abstract bipartite graph on `tcV a r'`. -/
private def tcGraph {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3)) :
    SimpleGraph (tcV a r') where
  Adj x y := ∃ e, tcEnds s e = Sym2.mk x y
  symm := ⟨fun x y ⟨e, he⟩ => ⟨e, by rw [he, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨e, he⟩ => tcEnds_ne_diag s e x he⟩

private lemma tcGraph_adj {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (x y : tcV a r') :
    (tcGraph s).Adj x y ↔ ∃ e, tcEnds s e = Sym2.mk x y := Iff.rfl

private lemma tcGraph_colorable {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3)) :
    (tcGraph s).Colorable 2 := by
  refine ⟨⟨tcColour, ?_⟩⟩
  intro x y hxy
  have hxy' : ∃ e, tcEnds s e = Sym2.mk x y := hxy
  obtain ⟨e, he⟩ := hxy'
  exact tcColour_proper s e x y he

private lemma tcGraph_edgeSet {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3)) :
    (tcGraph s).edgeSet = Set.range (tcEnds s) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨z, rfl⟩
    subst hxy
    rw [SimpleGraph.mem_edgeSet] at hz
    have hz' : ∃ e, tcEnds s e = Sym2.mk x y := hz
    obtain ⟨e, he⟩ := hz'
    exact ⟨e, he⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨tcEnds s e, rfl⟩
    rw [hxy, SimpleGraph.mem_edgeSet]
    exact (tcGraph_adj s x y).mpr ⟨e, hxy⟩

private lemma tcMod_inj {Lx p t₁ t₂ : ℕ} (h : (p + t₁) % Lx = (p + t₂) % Lx)
    (h₁ : t₁ < Lx) (h₂ : t₂ < Lx) : t₁ = t₂ := by
  have hmodeq : t₁ ≡ t₂ [MOD Lx] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl p) h
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have hdvd : Lx ∣ t₂ - t₁ := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmodeq
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (show t₂ - t₁ < Lx by omega)
    omega
  · exact heq
  · have hdvd : Lx ∣ t₁ - t₂ := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmodeq.symm
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (show t₁ - t₂ < Lx by omega)
    omega

private lemma tcSlotTerm_of_val_lt {a r' : ℕ} (c : tcCT a r')
    (τ : Fin (r' + 1 + (a + 2))) (h : τ.val < r' + 1) :
    tcSlotTerm c τ = Sum.inl (c.1, ⟨τ.val, h⟩) := by
  unfold tcSlotTerm
  rw [dif_pos h]

private lemma tcSlotTerm_of_not_lt {a r' : ℕ} (c : tcCT a r')
    (τ : Fin (r' + 1 + (a + 2))) (h : ¬ τ.val < r' + 1) :
    tcSlotTerm c τ =
      Sum.inr ⟨τ.val - (r' + 1), by have := τ.isLt; omega⟩ := by
  unfold tcSlotTerm
  rw [dif_neg h]

private lemma tcEnds_injective {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3)) :
    Function.Injective (tcEnds s) := by
  intro e₁ e₂ h
  obtain ⟨c₁, ge₁⟩ := e₁
  obtain ⟨c₂, ge₂⟩ := e₂
  rcases ge₁ with ce₁ | σ₁ <;> rcases ge₂ with ce₂ | σ₂
  · rcases ce₁ with (⟨i₁, j₁⟩ | e₁' | ⟨p₁, s₁⟩) <;>
      rcases ce₂ with (⟨i₂, j₂⟩ | e₂' | ⟨p₂, s₂⟩)
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_leaf, tcCoreEnds_leaf, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hc := (Prod.ext_iff.mp (Sum.inl.inj h1)).1
        have hij : (i₁, j₁) = (i₂, j₂) :=
          Sum.inl.inj (Prod.ext_iff.mp (Sum.inl.inj h2)).2
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij
        subst hc
        rfl
      · have hbad := (Prod.ext_iff.mp (Sum.inl.inj h2)).2
        simp at hbad
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_leaf, tcCoreEnds_endLeaf, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_leaf, tcCoreEnds_conn, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_endLeaf, tcCoreEnds_leaf, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_endLeaf, tcCoreEnds_endLeaf, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hc := (Prod.ext_iff.mp (Sum.inl.inj h1)).1
        have he : e₁' = e₂' :=
          Sum.inl.inj (Sum.inr.inj (Prod.ext_iff.mp (Sum.inl.inj h2)).2)
        subst hc; subst he; rfl
      · have hbad := (Prod.ext_iff.mp (Sum.inl.inj h2)).2
        simp at hbad
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_endLeaf, tcCoreEnds_conn, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_conn, tcCoreEnds_leaf, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_conn, tcCoreEnds_endLeaf, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_core, tcCoreEnds_conn, tcCoreEnds_conn, Sym2.map_mk,
        Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hc := (Prod.ext_iff.mp (Sum.inl.inj h1)).1
        have hp : p₁ = p₂ :=
          Sum.inl.inj (Sum.inr.inj (Sum.inr.inj
            (Prod.ext_iff.mp (Sum.inl.inj h1)).2))
        have hcent := (Prod.ext_iff.mp (Sum.inl.inj h2)).2
        subst hc; subst hp
        have hcc : tcConnCentre p₁ s₁ = tcConnCentre p₁ s₂ :=
          Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hcent))
        have hv := congrArg Fin.val hcc
        rw [tcConnCentre_val, tcConnCentre_val] at hv
        have hs1 := s₁.isLt
        have hs2 := s₂.isLt
        have hss : s₁ = s₂ := by
          apply Fin.ext
          split_ifs at hv <;> omega
        subst hss
        rfl
      · have hbad := (Prod.ext_iff.mp (Sum.inl.inj h1)).2
        simp at hbad
  · rcases ce₁ with (⟨i₁, j₁⟩ | e₁' | ⟨p₁, s₁⟩)
    · rw [tcEnds_core, tcEnds_slot, tcCoreEnds_leaf, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_slot, tcCoreEnds_endLeaf, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_core, tcEnds_slot, tcCoreEnds_conn, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  · rcases ce₂ with (⟨i₂, j₂⟩ | e₂' | ⟨p₂, s₂⟩)
    · rw [tcEnds_slot, tcEnds_core, tcCoreEnds_leaf, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_slot, tcEnds_core, tcCoreEnds_endLeaf, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
    · rw [tcEnds_slot, tcEnds_core, tcCoreEnds_conn, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  · obtain ⟨τ₁, t₁⟩ := σ₁
    obtain ⟨τ₂, t₂⟩ := σ₂
    rw [tcEnds_slot, tcEnds_slot, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc := (Prod.ext_iff.mp (Sum.inl.inj h1)).1
      have hX : tcSlotX s c₁ ⟨τ₁, t₁⟩ = tcSlotX s c₂ ⟨τ₂, t₂⟩ :=
        (Prod.ext_iff.mp (Sum.inl.inj h1)).2
      subst hc
      have hτ : τ₁ = τ₂ := by
        by_cases h1' : τ₁.val < r' + 1 <;> by_cases h2' : τ₂.val < r' + 1
        · rw [tcSlotTerm_of_val_lt _ _ h1', tcSlotTerm_of_val_lt _ _ h2'] at h2
          have h2'' : (⟨τ₁.val, h1'⟩ : Fin (r' + 1)) = ⟨τ₂.val, h2'⟩ :=
            (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h2))).2
          have hv : τ₁.val = τ₂.val :=
            congrArg (fun x : Fin (r' + 1) => x.val) h2''
          apply Fin.ext
          exact hv
        · rw [tcSlotTerm_of_val_lt _ _ h1', tcSlotTerm_of_not_lt _ _ h2'] at h2
          simp at h2
        · rw [tcSlotTerm_of_not_lt _ _ h1', tcSlotTerm_of_val_lt _ _ h2'] at h2
          simp at h2
        · rw [tcSlotTerm_of_not_lt _ _ h1', tcSlotTerm_of_not_lt _ _ h2'] at h2
          have hv : τ₁.val - (r' + 1) = τ₂.val - (r' + 1) :=
            congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h2))
          apply Fin.ext
          omega
      subst hτ
      have hposX : ∀ σ : Σ τ, Fin (tcCnt s c₁.2 τ),
          tcXpos (tcSlotX s c₁ σ) =
            (tcPrefix s c₁.2 σ.1 + σ.2.val) % tcLx a r' :=
        fun σ => tcXpos_tcXOfPos _
      have hpos : (tcPrefix s c₁.2 τ₁ + t₁.val) % tcLx a r' =
          (tcPrefix s c₁.2 τ₁ + t₂.val) % tcLx a r' := by
        have hv := congrArg tcXpos hX
        rw [hposX, hposX] at hv
        exact hv
      have ht : t₁ = t₂ := Fin.ext (tcMod_inj hpos
        (lt_of_lt_of_le t₁.isLt (tcCnt_le_tcLx s c₁.2 τ₁))
        (lt_of_lt_of_le t₂.isLt (tcCnt_le_tcLx s c₁.2 τ₁)))
      subst ht
      rfl
    · simp at h1

/-- Adjacency in the core tree of one gadget. -/
private def tcCoreAdj {a r' : ℕ} (iv iv' : tcIV a r') : Prop :=
  ∃ ce : tcCoreE a r', tcCoreEnds ce = Sym2.mk iv iv'

private lemma tcCoreAdj_symm {a r' : ℕ} {iv iv' : tcIV a r'}
    (h : tcCoreAdj iv iv') : tcCoreAdj iv' iv := by
  obtain ⟨ce, hce⟩ := h
  exact ⟨ce, by rw [hce]; exact Sym2.eq_swap⟩

private lemma tcCoreAdj_leaf_centre {a r' : ℕ} (i : Fin (r' + 1)) (j : Fin (a + 1)) :
    tcCoreAdj (Sum.inl (i, j)) (Sum.inr (Sum.inr (Sum.inr i))) :=
  ⟨Sum.inl (i, j), by rw [tcCoreEnds_leaf, Sym2.eq_swap]⟩

private lemma tcCoreAdj_endLeaf_centre {a r' : ℕ} (e : Fin 2) :
    tcCoreAdj (Sum.inr (Sum.inl e) : tcIV a r')
      (Sum.inr (Sum.inr (Sum.inr (tcCentreEnd (r' := r') e))) : tcIV a r') :=
  ⟨Sum.inr (Sum.inl e), by rw [tcCoreEnds_endLeaf, Sym2.eq_swap]⟩

private lemma tcCoreAdj_conn_centre {a r' : ℕ} (p : Fin r') :
    tcCoreAdj (Sum.inr (Sum.inr (Sum.inl p)) : tcIV a r')
      (Sum.inr (Sum.inr (Sum.inr ⟨p.val, by have := p.isLt; omega⟩)) : tcIV a r') := by
  have hcc : tcConnCentre p (0 : Fin 2) = ⟨p.val, by have := p.isLt; omega⟩ :=
    Fin.ext (tcConnCentre_val_zero p)
  exact ⟨Sum.inr (Sum.inr (p, (0 : Fin 2))), by rw [tcCoreEnds_conn, hcc, Sym2.eq_swap]⟩

private lemma tcCoreAdj_centre_conn {a r' : ℕ} (i : Fin (r' + 1)) (hi : 0 < i.val) :
    tcCoreAdj (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r')
      (Sum.inr (Sum.inr (Sum.inl ⟨i.val - 1, by have := i.isLt; omega⟩)) :
        tcIV a r') := by
  have hcc : tcConnCentre ⟨i.val - 1, by have := i.isLt; omega⟩ (1 : Fin 2) = i :=
    Fin.ext (by rw [tcConnCentre_val_one]; show (i.val - 1) + 1 = i.val; omega)
  exact ⟨Sum.inr (Sum.inr (⟨i.val - 1, by have := i.isLt; omega⟩, (1 : Fin 2))),
    by rw [tcCoreEnds_conn, hcc, Sym2.eq_swap]⟩

private lemma tcCoreAdj_centre_down {a r' : ℕ} :
    ∀ (n : ℕ) (i : Fin (r' + 1)), i.val = n →
      Relation.ReflTransGen tcCoreAdj (Sum.inr (Sum.inr (Sum.inr i)) : tcIV a r')
        (Sum.inr (Sum.inr (Sum.inr (⟨0, by omega⟩ : Fin (r' + 1)))) :
          tcIV a r') := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have h0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [h0]
  | succ n ih =>
    intro i hi
    by_cases hi0 : i.val = 0
    · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [h0]
    · have hi0' : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hip : i.val - 1 < r' := by have := i.isLt; omega
      have hval : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (r' + 1)).val = n := by
        show i.val - 1 = n
        omega
      exact Relation.ReflTransGen.head (tcCoreAdj_centre_conn i hi0')
        (Relation.ReflTransGen.head (tcCoreAdj_conn_centre ⟨i.val - 1, hip⟩)
          (ih ⟨i.val - 1, by have := i.isLt; omega⟩ hval))

private lemma tcCoreAdj_reachable_centre_zero {a r' : ℕ} (iv : tcIV a r') :
    Relation.ReflTransGen tcCoreAdj iv
      (Sum.inr (Sum.inr (Sum.inr (⟨0, by omega⟩ : Fin (r' + 1)))) :
        tcIV a r') := by
  rcases iv with (⟨i, j⟩ | e | p | i)
  · exact Relation.ReflTransGen.head (tcCoreAdj_leaf_centre i j)
      (tcCoreAdj_centre_down i.val i rfl)
  · exact Relation.ReflTransGen.head (tcCoreAdj_endLeaf_centre e)
      (tcCoreAdj_centre_down (tcCentreEnd e).val (tcCentreEnd e) rfl)
  · exact Relation.ReflTransGen.head (tcCoreAdj_conn_centre p)
      (tcCoreAdj_centre_down p.val ⟨p.val, by have := p.isLt; omega⟩ rfl)
  · exact tcCoreAdj_centre_down i.val i rfl

private lemma tcCoreAdj_reflTransGen_symm {a r' : ℕ} {x y : tcIV a r'}
    (h : Relation.ReflTransGen tcCoreAdj x y) :
    Relation.ReflTransGen tcCoreAdj y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (tcCoreAdj_symm hab) ih

private lemma tcAllOrNone {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (F : Finset (Σ c, tcGE s c))
    (hFdiv : ∀ v, (a + 3) ∣ (F.filter (fun e => v ∈ tcEnds s e)).card)
    (c0 : tcCT a r') :
    (Finset.univ.filter (fun e => e.1 = c0)) ⊆ F ∨
      Disjoint (Finset.univ.filter (fun e => e.1 = c0)) F := by
  by_cases hne : ((Finset.univ.filter (fun e => e.1 = c0)) ∩ F).Nonempty
  · left
    obtain ⟨⟨c', ge⟩, he0⟩ := hne
    have he0' := Finset.mem_inter.mp he0
    have hc' : c0 = c' := (Finset.mem_filter.mp he0'.1).2.symm
    subst hc'
    obtain ⟨iv₀, e₁, he₁F, he₁mem⟩ : ∃ iv, ∃ e ∈ F,
        Sum.inl (c0, iv) ∈ tcEnds s e ∧ e.1 = c0 := by
      rcases ge with ce | σ
      · rcases ce with (⟨i, j⟩ | e' | ⟨p, sp⟩)
        · refine ⟨Sum.inr (Sum.inr (Sum.inr i)), ⟨c0, Sum.inl (Sum.inl (i, j))⟩,
            he0'.2, ?_, rfl⟩
          rw [tcEnds_core, tcCoreEnds_leaf, Sym2.map_mk]
          simp [Sym2.mem_iff]
        · refine ⟨Sum.inr (Sum.inr (Sum.inr (tcCentreEnd e'))),
            ⟨c0, Sum.inl (Sum.inr (Sum.inl e'))⟩, he0'.2, ?_, rfl⟩
          rw [tcEnds_core, tcCoreEnds_endLeaf, Sym2.map_mk]
          simp [Sym2.mem_iff]
        · refine ⟨Sum.inr (Sum.inr (Sum.inl p)),
            ⟨c0, Sum.inl (Sum.inr (Sum.inr (p, sp)))⟩, he0'.2, ?_, rfl⟩
          rw [tcEnds_core, tcCoreEnds_conn, Sym2.map_mk]
          simp [Sym2.mem_iff]
      · refine ⟨tcSlotX s c0 σ, ⟨c0, Sum.inr σ⟩, he0'.2, ?_, rfl⟩
        rw [tcEnds_slot]
        simp [Sym2.mem_iff]
    have hstep : ∀ {iv iv' : tcIV a r'}, tcCoreAdj iv iv' →
        (∃ e ∈ F, Sum.inl (c0, iv) ∈ tcEnds s e) →
        ∃ e ∈ F, Sum.inl (c0, iv') ∈ tcEnds s e := by
      intro iv iv' hadj hP
      obtain ⟨ce, hce⟩ := hadj
      obtain ⟨e, heF, hem⟩ := hP
      have hall := eq_all_of_mem_of_degk_gen (a + 3) (by omega) (tcEnds s)
        (Sum.inl (c0, iv)) (tcDegree_eq s c0 iv) F hFdiv e heF hem
      refine ⟨⟨c0, Sum.inl ce⟩, hall (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
      · rw [tcEnds_core, hce, Sym2.map_mk]
        simp [Sym2.mem_iff]
      · rw [tcEnds_core, hce, Sym2.map_mk]
        simp [Sym2.mem_iff]
    have hspread : ∀ {x y : tcIV a r'}, Relation.ReflTransGen tcCoreAdj x y →
        (∃ e ∈ F, Sum.inl (c0, x) ∈ tcEnds s e) →
        ∃ e ∈ F, Sum.inl (c0, y) ∈ tcEnds s e := by
      intro x y hxy
      induction hxy with
      | refl => intro hP; exact hP
      | tail _ hab ih => intro hP; exact hstep hab (ih hP)
    have hPall : ∀ iv : tcIV a r', ∃ e ∈ F, Sum.inl (c0, iv) ∈ tcEnds s e := by
      intro iv
      have hreach : Relation.ReflTransGen tcCoreAdj iv₀ iv :=
        (tcCoreAdj_reachable_centre_zero iv₀).trans
          (tcCoreAdj_reflTransGen_symm (tcCoreAdj_reachable_centre_zero iv))
      exact hspread hreach ⟨e₁, he₁F, he₁mem.1⟩
    intro e heE
    obtain ⟨c', ge⟩ := e
    have hc' : c0 = c' := (Finset.mem_filter.mp heE).2.symm
    subst hc'
    rcases ge with ce | σ
    · rcases ce with (⟨i, j⟩ | e' | ⟨p, sp⟩)
      · obtain ⟨e₁', he₁'F, he₁'mem⟩ := hPall (Sum.inr (Sum.inr (Sum.inr i)))
        exact eq_all_of_mem_of_degk_gen (a + 3) (by omega) (tcEnds s)
          (Sum.inl (c0, Sum.inr (Sum.inr (Sum.inr i))))
          (tcDegree_eq s c0 _) F hFdiv e₁' he₁'F he₁'mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [tcEnds_core, tcCoreEnds_leaf, Sym2.map_mk]; simp [Sym2.mem_iff]⟩)
      · obtain ⟨e₁', he₁'F, he₁'mem⟩ :=
          hPall (Sum.inr (Sum.inr (Sum.inr (tcCentreEnd e'))))
        exact eq_all_of_mem_of_degk_gen (a + 3) (by omega) (tcEnds s)
          (Sum.inl (c0, Sum.inr (Sum.inr (Sum.inr (tcCentreEnd e')))))
          (tcDegree_eq s c0 _) F hFdiv e₁' he₁'F he₁'mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [tcEnds_core, tcCoreEnds_endLeaf, Sym2.map_mk]; simp [Sym2.mem_iff]⟩)
      · obtain ⟨e₁', he₁'F, he₁'mem⟩ := hPall (Sum.inr (Sum.inr (Sum.inl p)))
        exact eq_all_of_mem_of_degk_gen (a + 3) (by omega) (tcEnds s)
          (Sum.inl (c0, Sum.inr (Sum.inr (Sum.inl p))))
          (tcDegree_eq s c0 _) F hFdiv e₁' he₁'F he₁'mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [tcEnds_core, tcCoreEnds_conn, Sym2.map_mk]; simp [Sym2.mem_iff]⟩)
    · obtain ⟨e₁', he₁'F, he₁'mem⟩ := hPall (tcSlotX s c0 σ)
      exact eq_all_of_mem_of_degk_gen (a + 3) (by omega) (tcEnds s)
        (Sum.inl (c0, tcSlotX s c0 σ))
        (tcDegree_eq s c0 _) F hFdiv e₁' he₁'F he₁'mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [tcEnds_slot]; simp [Sym2.mem_iff]⟩)
  · right
    rw [Finset.disjoint_left]
    intro e heE heF
    exact hne ⟨e, Finset.mem_inter.mpr ⟨heE, heF⟩⟩

private lemma tcExtract {a r' : ℕ}
    (s : Fin ((r' + 1) * (a + 2) + 1) → Fin (r' + 1) → ZMod (a + 3))
    (F' : Finset (Sym2 (tcV a r')))
    (hF'sub : (↑F' : Set (Sym2 (tcV a r'))) ⊆ Set.range (tcEnds s))
    (hF'ne : F'.Nonempty)
    (hF'div : ∀ v, (a + 3) ∣ (F'.filter (fun e => v ∈ e)).card) :
    ∃ T : Finset (Fin ((r' + 1) * (a + 2) + 1)), T.Nonempty ∧ ∑ i ∈ T, s i = 0 := by
  classical
  set F : Finset (Σ c, tcGE s c) :=
    Finset.univ.filter (fun e => tcEnds s e ∈ F') with hFdef
  have hFne : F.Nonempty := by
    obtain ⟨z, hz⟩ := hF'ne
    obtain ⟨e, he⟩ := hF'sub (show z ∈ (↑F' : Set (Sym2 (tcV a r'))) from hz)
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩
    rw [he]
    exact hz
  have hFdiv : ∀ v, (a + 3) ∣ (F.filter (fun e => v ∈ tcEnds s e)).card := by
    intro v
    have hEq : F'.filter (fun e => v ∈ e) =
        (F.filter (fun e => v ∈ tcEnds s e)).image (tcEnds s) := by
      ext z
      simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hzF', hzv⟩
        obtain ⟨e, he⟩ := hF'sub (show z ∈ (↑F' : Set (Sym2 (tcV a r'))) from hzF')
        exact ⟨e, ⟨by rw [he]; exact hzF', by rw [he]; exact hzv⟩, he⟩
      · rintro ⟨e, ⟨he1, he2⟩, rfl⟩
        exact ⟨he1, he2⟩
    have hv := hF'div v
    rwa [hEq, Finset.card_image_of_injective _ (tcEnds_injective s)] at hv
  set E : tcCT a r' → Finset (Σ c, tcGE s c) :=
    fun c => Finset.univ.filter (fun e => e.1 = c) with hEdef
  have hall := tcAllOrNone s F hFdiv
  set sel : Finset (tcCT a r') :=
    Finset.univ.filter (fun c => E c ⊆ F) with hseldef
  have hFunion : F = sel.biUnion E := by
    ext e
    constructor
    · intro he
      rcases hall e.1 with hsub | hdis
      · refine Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hsub⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · have hmemE : e ∈ E e.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact absurd he (Finset.disjoint_left.mp hdis hmemE)
    · intro he
      obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hc).2 hec
  have hselne : sel.Nonempty := by
    obtain ⟨e0, he0⟩ := hFne
    rw [hFunion] at he0
    obtain ⟨c, hc, -⟩ := Finset.mem_biUnion.mp he0
    exact ⟨c, hc⟩
  obtain ⟨c0, hc0sel⟩ := hselne
  set T : Finset (Fin ((r' + 1) * (a + 2) + 1)) :=
    (sel.filter (fun c => c.1 = c0.1)).image Prod.snd with hTdef
  have hTne : T.Nonempty :=
    ⟨c0.2, Finset.mem_image.mpr ⟨c0, Finset.mem_filter.mpr ⟨hc0sel, rfl⟩, rfl⟩⟩
  refine ⟨T, hTne, ?_⟩
  funext j
  rw [Finset.sum_apply]
  have hdivτ := hFdiv (Sum.inr (Sum.inl (c0.1, j)))
  have hcard : (F.filter (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e)).card =
      ∑ c ∈ sel, ((E c).filter
        (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e)).card := by
    rw [hFunion, Finset.filter_biUnion, Finset.card_biUnion]
    intro x _ y _ hxy
    show Disjoint ((E x).filter (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e))
      ((E y).filter (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e))
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1eq : e.1 = x := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
    have h2eq : e.1 = y := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
    exact hxy (h1eq.symm.trans h2eq)
  have hper : ∀ c : tcCT a r',
      ((E c).filter (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e)).card =
        if c.1 = c0.1 then (s c.2 j).val else 0 := by
    intro c
    have hEq1 : (E c).filter (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e) =
        Finset.univ.filter (fun e : Σ c, tcGE s c => e.1 = c ∧
          Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e) := by
      ext e
      simp only [hEdef, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hEq1, tcCard_filter_sigma_fiber, tcCard_filter_sum]
    have hcore0 : (Finset.univ.filter (fun ce : tcCoreE a r' =>
        Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s ⟨c, Sum.inl ce⟩)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ce hce
      exact tcNotMem_term_core s c ce _ (Finset.mem_filter.mp hce).2
    rw [hcore0, zero_add]
    have hslotEq : Finset.univ.filter (fun σ : Σ τ, Fin (tcCnt s c.2 τ) =>
          Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s ⟨c, Sum.inr σ⟩) =
        Finset.univ.filter (fun σ => tcSlotTerm c σ.1 = Sum.inl (c0.1, j)) :=
      Finset.filter_congr (fun σ _ => by rw [tcMem_ends_slot_right]; exact eq_comm)
    rw [hslotEq]
    by_cases hc : c.1 = c0.1
    · rw [if_pos hc]
      have hσ : ∀ σ : Σ τ, Fin (tcCnt s c.2 τ),
          (tcSlotTerm c σ.1 = Sum.inl (c0.1, j)) ↔
            σ.1 = Fin.castAdd (a + 2) j := by
        intro σ
        by_cases hlt : σ.1.val < r' + 1
        · rw [tcSlotTerm_of_val_lt _ _ hlt]
          constructor
          · intro hh
            have hh2 : (⟨σ.1.val, hlt⟩ : Fin (r' + 1)) = j :=
              (Prod.ext_iff.mp (Sum.inl.inj hh)).2
            have hv : σ.1.val = j.val :=
              congrArg (fun x : Fin (r' + 1) => x.val) hh2
            apply Fin.ext
            exact hv
          · intro hh
            have hv : σ.1.val = j.val :=
              congrArg (fun x : Fin (r' + 1 + (a + 2)) => x.val) hh
            have hfin : (⟨σ.1.val, hlt⟩ : Fin (r' + 1)) = j := Fin.ext hv
            rw [hfin, hc]
        · rw [tcSlotTerm_of_not_lt _ _ hlt]
          constructor
          · intro hh; simp at hh
          · intro hh
            have hv : σ.1.val = j.val :=
              congrArg (fun x : Fin (r' + 1 + (a + 2)) => x.val) hh
            exact absurd hv (by intro hv2; apply hlt; rw [hv2]; exact j.isLt)
      rw [Finset.filter_congr (fun σ _ => hσ σ)]
      have hfib : (Finset.univ.filter (fun σ : Σ τ, Fin (tcCnt s c.2 τ) =>
            σ.1 = Fin.castAdd (a + 2) j)) =
          Finset.univ.image (fun t : Fin (tcCnt s c.2 (Fin.castAdd (a + 2) j)) =>
            (⟨Fin.castAdd (a + 2) j, t⟩ : Σ τ, Fin (tcCnt s c.2 τ))) := by
        ext ⟨τ, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hh
          subst hh
          exact ⟨t, rfl⟩
        · rintro ⟨t', hh'⟩
          exact (Sigma.mk.inj_iff.mp hh').1.symm
      rw [hfib, Finset.card_image_of_injective _ (fun x y h => by
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2), Finset.card_univ, Fintype.card_fin,
        tcCnt_coord]
    · rw [if_neg hc]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨τ, t⟩ hσmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσmem
      by_cases hlt : τ.val < r' + 1
      · rw [tcSlotTerm_of_val_lt _ _ hlt] at hσmem
        have h1 := (Prod.ext_iff.mp (Sum.inl.inj hσmem)).1
        exact hc h1
      · rw [tcSlotTerm_of_not_lt _ _ hlt] at hσmem
        simp at hσmem
  rw [hcard] at hdivτ
  have hsumEq : (∑ c ∈ sel, ((E c).filter
        (fun e => Sum.inr (Sum.inl (c0.1, j)) ∈ tcEnds s e)).card) =
      ∑ i ∈ T, (s i j).val := by
    rw [Finset.sum_congr rfl (fun c _ => hper c), ← Finset.sum_filter, hTdef,
      Finset.sum_image]
    · intro x hx y hy hxy
      have hx1 : x.1 = c0.1 := (Finset.mem_filter.mp hx).2
      have hy1 : y.1 = c0.1 := (Finset.mem_filter.mp hy).2
      exact Prod.ext (hx1.trans hy1.symm) hxy
  rw [hsumEq] at hdivτ
  haveI : NeZero (a + 3) := ⟨by omega⟩
  have hcast : ((∑ i ∈ T, (s i j).val : ℕ) : ZMod (a + 3)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdivτ
  rw [Nat.cast_sum] at hcast
  have heq : ∀ i ∈ T, ((s i j).val : ZMod (a + 3)) = s i j :=
    fun i _ => ZMod.natCast_zmod_val _
  rw [Finset.sum_congr rfl heq] at hcast
  exact hcast

private lemma gadget_system_open (k : ℕ) (hk : 3 ≤ k) (r : ℕ) (hr : 1 ≤ r)
    (s : Fin (r * (k - 1) + 1) → (Fin r → ZMod k)) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), 3 ≤ N ∧ G.Colorable 2 ∧
      (k - 1) * N < G.edgeSet.ncard ∧
      ∀ F : Finset (Sym2 (Fin N)), (↑F : Set (Sym2 (Fin N))) ⊆ G.edgeSet →
        F.Nonempty → (∀ v, k ∣ (F.filter fun e => v ∈ e).card) →
        ∃ T : Finset (Fin (r * (k - 1) + 1)), T.Nonempty ∧
          ∑ i ∈ T, s i = 0 := by
  classical
  obtain ⟨a, hk'⟩ : ∃ a, k = a + 3 := ⟨k - 3, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  subst hk'
  subst hr'
  set e : tcV a r' ≃ Fin (Fintype.card (tcV a r')) :=
    Fintype.equivFin (tcV a r') with hedef
  set Gfin : SimpleGraph (Fin (Fintype.card (tcV a r'))) :=
    { Adj := fun x y => (tcGraph s).Adj (e.symm x) (e.symm y)
      symm := ⟨fun x y h => (tcGraph s).symm.symm _ _ h⟩
      loopless := ⟨fun x h => (tcGraph s).loopless.irrefl _ h⟩ } with hGdef
  have hinjGen : ∀ {α β : Type} (u : α ≃ β),
      Function.Injective (Sym2.map u) := by
    intro α β u z₁ z₂ h
    obtain ⟨x₁, y₁, rfl⟩ : ∃ x y, z₁ = Sym2.mk x y := by
      obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨z₁, rfl⟩
      exact ⟨x, y, hxy⟩
    obtain ⟨x₂, y₂, rfl⟩ : ∃ x y, z₂ = Sym2.mk x y := by
      obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨z₂, rfl⟩
      exact ⟨x, y, hxy⟩
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [EquivLike.injective u h1, EquivLike.injective u h2]
    · rw [EquivLike.injective u h1, EquivLike.injective u h2, Sym2.eq_swap]
  have hinj : Function.Injective (Sym2.map e) := hinjGen e
  have hinjSymm : Function.Injective (Sym2.map e.symm) := hinjGen e.symm
  refine ⟨Fintype.card (tcV a r'), Gfin, ?_, ?_, ?_, ?_⟩
  · have hIV : Fintype.card (tcIV a r') = (r' + 1) * (a + 3) + 1 := by
      simp only [tcIV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    have hCT : Fintype.card (tcCT a r') =
        ((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) := by
      simp only [tcCT, Fintype.card_prod, Fintype.card_fin]
    have hV : Fintype.card (tcV a r') = Fintype.card (tcCT a r' × tcIV a r') +
        Fintype.card (tcTerm a r') := Fintype.card_sum ..
    have hpos1 : 0 < Fintype.card (tcCT a r' × tcIV a r') := by
      rw [Fintype.card_prod, hCT, hIV]
      apply Nat.mul_pos <;> positivity
    have hpos2 : (r' + 1) * (a + 3) + 1 ≥ 4 := by
      have h1 : 1 * 3 ≤ (r' + 1) * (a + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hCTge : 1 ≤ ((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [hV, Fintype.card_prod, hCT, hIV]
    nlinarith [hpos2, hCTge]
  · refine ⟨⟨fun x => tcColour (e.symm x), ?_⟩⟩
    intro x y hxy
    have hxy' : (tcGraph s).Adj (e.symm x) (e.symm y) := hxy
    obtain ⟨e₁, he₁⟩ := (tcGraph_adj s _ _).mp hxy'
    exact tcColour_proper s e₁ _ _ he₁
  · have hedge : Gfin.edgeSet.ncard = Fintype.card (Σ c, tcGE s c) := by
      have h1 : Gfin.edgeSet = Sym2.map e '' (tcGraph s).edgeSet := by
        ext z
        constructor
        · intro hz
          obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨z, rfl⟩
          subst hxy
          rw [SimpleGraph.mem_edgeSet] at hz
          have hz' : (tcGraph s).Adj (e.symm x) (e.symm y) := hz
          refine ⟨Sym2.mk (e.symm x) (e.symm y),
            (SimpleGraph.mem_edgeSet _).mpr hz', ?_⟩
          rw [Sym2.map_mk]
          simp
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨x, y, rfl⟩ : ∃ x y, w = Sym2.mk x y := by
            obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨w, rfl⟩
            exact ⟨x, y, hxy⟩
          rw [SimpleGraph.mem_edgeSet] at hw
          rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
          exact (show (tcGraph s).Adj (e.symm (e x)) (e.symm (e y)) from by
            simpa using hw)
      rw [h1, tcGraph_edgeSet, Set.ncard_image_of_injective _ hinj,
        Set.ncard_range_of_injective (tcEnds_injective s), Nat.card_eq_fintype_card]
    have hcardα : Fintype.card (Σ c, tcGE s c) =
        ((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) *
          ((r' + 1) * (a + 3) + ((r' + 1) * (a + 3) * (a + 1) + (a + 3))) := by
      rw [Fintype.card_sigma]
      have h1 : ∀ c : tcCT a r', Fintype.card (tcGE s c) =
          (r' + 1) * (a + 3) + ((r' + 1) * (a + 3) * (a + 1) + (a + 3)) := by
        intro c
        have hcore : Fintype.card (tcCoreE a r') = (r' + 1) * (a + 3) := by
          simp only [tcCoreE, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
          ring
        have hslot : Fintype.card (Σ τ, Fin (tcCnt s c.2 τ)) = tcT a r' := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_fin]
          exact tcSum_cnt s c.2
        rw [Fintype.card_sum, hcore, hslot]
        rfl
      rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    have hcardV : Fintype.card (tcV a r') =
        ((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) * ((r' + 1) * (a + 3) + 1) +
          (((a + 2) ^ 2 + 1) * (r' + 1) + (a + 2)) := by
      have hIV : Fintype.card (tcIV a r') = (r' + 1) * (a + 3) + 1 := by
        simp only [tcIV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        ring
      have hCT : Fintype.card (tcCT a r') =
          ((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) := by
        simp only [tcCT, Fintype.card_prod, Fintype.card_fin]
      have hTerm : Fintype.card (tcTerm a r') =
          ((a + 2) ^ 2 + 1) * (r' + 1) + (a + 2) := by
        simp only [tcTerm, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rw [Fintype.card_sum, Fintype.card_prod, hCT, hIV, hTerm]
    rw [hedge, hcardα, hcardV]
    have hident : ((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) *
          ((r' + 1) * (a + 3) + ((r' + 1) * (a + 3) * (a + 1) + (a + 3))) =
        (a + 2) * (((a + 2) ^ 2 + 1) * ((r' + 1) * (a + 2) + 1) *
            ((r' + 1) * (a + 3) + 1) +
          (((a + 2) ^ 2 + 1) * (r' + 1) + (a + 2))) + 1 := by ring
    rw [show (a + 3 - 1) = a + 2 from rfl]
    omega
  · intro F hFsub hFne hFdiv
    have hF' : (↑(F.image (Sym2.map e.symm)) : Set (Sym2 (tcV a r'))) ⊆
        Set.range (tcEnds s) := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨w, hwF, rfl⟩ := hz
      obtain ⟨x, y, rfl⟩ : ∃ x y, w = Sym2.mk x y := by
        obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨w, rfl⟩
        exact ⟨x, y, hxy⟩
      have hw : Sym2.mk x y ∈ Gfin.edgeSet := hFsub (Finset.mem_coe.mpr hwF)
      rw [SimpleGraph.mem_edgeSet] at hw
      have hw' : (tcGraph s).Adj (e.symm x) (e.symm y) := hw
      obtain ⟨e₁, he₁⟩ := (tcGraph_adj s _ _).mp hw'
      refine ⟨e₁, ?_⟩
      rw [he₁, Sym2.map_mk]
    have hF'ne : (F.image (Sym2.map e.symm)).Nonempty := hFne.image _
    have hF'div : ∀ v, (a + 3) ∣
        ((F.image (Sym2.map e.symm)).filter (fun e' => v ∈ e')).card := by
      intro v
      have hEq : (F.image (Sym2.map e.symm)).filter (fun e' => v ∈ e') =
          (F.filter (fun e' => e v ∈ e')).image (Sym2.map e.symm) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hwF, rfl⟩, hvz⟩
          refine ⟨w, ⟨hwF, ?_⟩, rfl⟩
          obtain ⟨x, y, rfl⟩ : ∃ x y, w = Sym2.mk x y := by
            obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨w, rfl⟩
            exact ⟨x, y, hxy⟩
          rw [Sym2.map_mk, Sym2.mem_iff] at hvz
          rw [Sym2.mem_iff]
          rcases hvz with h | h
          · exact Or.inl (by rw [h]; exact Equiv.apply_symm_apply e x)
          · exact Or.inr (by rw [h]; exact Equiv.apply_symm_apply e y)
        · rintro ⟨w, ⟨hwF, hv⟩, rfl⟩
          refine ⟨⟨w, hwF, rfl⟩, ?_⟩
          obtain ⟨x, y, rfl⟩ : ∃ x y, w = Sym2.mk x y := by
            obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨w, rfl⟩
            exact ⟨x, y, hxy⟩
          rw [Sym2.mem_iff] at hv
          rw [Sym2.map_mk, Sym2.mem_iff]
          rcases hv with h | h
          · exact Or.inl ((Equiv.eq_symm_apply e).mpr h)
          · exact Or.inr ((Equiv.eq_symm_apply e).mpr h)
      have hv := hFdiv (e v)
      rw [hEq, Finset.card_image_of_injective _ hinjSymm]
      exact hv
    exact tcExtract s _ hF' hF'ne hF'div

theorem not_zeroSumFree_of_length (k : Nat) (hk : 3 <= k)
    (h : AFKBip k) (r : Nat) (hr : 1 <= r)
    (s : Fin (r * (k - 1) + 1) -> (Fin r -> ZMod k)) :
    ¬ ZeroSumFree s := by
  intro hs
  obtain ⟨N, G, hN3, hcol, hdens, hextract⟩ :=
    gadget_system_open k hk r hr s
  obtain ⟨F, hFsub, hFne, hFdiv⟩ := h N hN3 G hcol hdens
  obtain ⟨T, hTne, hTsum⟩ := hextract F hFsub hFne hFdiv
  exact hs T hTne hTsum

private theorem zeroSumFree_comp_castLE {k r m N : ℕ} (hmN : m ≤ N)
    {s : Fin N → (Fin r → ZMod k)} (hs : ZeroSumFree s) :
    ZeroSumFree (s ∘ Fin.castLE hmN) := by
  intro T hTne hzero
  set T' : Finset (Fin N) :=
    T.map ⟨Fin.castLE hmN, Fin.castLE_injective hmN⟩ with hT'
  have hT'ne : T'.Nonempty := by
    obtain ⟨x, hx⟩ := hTne
    exact ⟨Fin.castLE hmN x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hsum : ∑ i ∈ T', s i = 0 := by
    rw [hT', Finset.sum_map]
    exact hzero
  exact hs T' hT'ne hsum

theorem davenport_eq_of_bounds (k r : ℕ)
    (hex : ∃ s : Fin (r * (k - 1)) → (Fin r → ZMod k), ZeroSumFree s)
    (hub : ∀ s : Fin (r * (k - 1) + 1) → (Fin r → ZMod k), ¬ ZeroSumFree s) :
    davenport k r = r * (k - 1) + 1 := by
  classical
  have hne : {m : ℕ | ∀ s : Fin m → (Fin r → ZMod k), ¬ ZeroSumFree s}.Nonempty :=
    ⟨r * (k - 1) + 1, hub⟩
  have hlower : ∀ m ∈ {m : ℕ | ∀ s : Fin m → (Fin r → ZMod k), ¬ ZeroSumFree s},
      r * (k - 1) + 1 ≤ m := by
    intro m hm
    by_contra hlt
    have hmle : m ≤ r * (k - 1) := by omega
    obtain ⟨s0, hs0⟩ := hex
    have hs' : ZeroSumFree (s0 ∘ Fin.castLE hmle) :=
      zeroSumFree_comp_castLE hmle hs0
    exact hm (s0 ∘ Fin.castLE hmle) hs'
  have hle_lower : r * (k - 1) + 1 ≤
      sInf {m : ℕ | ∀ s : Fin m → (Fin r → ZMod k), ¬ ZeroSumFree s} :=
    le_csInf hne hlower
  have hle_upper : sInf {m : ℕ | ∀ s : Fin m → (Fin r → ZMod k), ¬ ZeroSumFree s} ≤
      r * (k - 1) + 1 :=
    Nat.sInf_le hub
  exact le_antisymm hle_upper hle_lower

end Ning2026AFK

theorem solution (k : Nat) (hk : 3 ≤ k) (h : AFKBip k) :
    ∀ r, 1 ≤ r → davenport k r = r * (k - 1) + 1 :=
  fun r hr => davenport_eq_of_bounds k r
    (exists_zeroSumFree_length k r (by omega) hr)
    (not_zeroSumFree_of_length k hk h r hr)
