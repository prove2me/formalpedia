-- Prove2me | solution 1 for CutwidthCircuitLB.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:14:13.855321+00:00
-- url     : https://prove2.me/submissions/d23ea1e6-6556-41d7-8ba8-858e1c431d51

import Mathlib
import Definitions.hex_91.hex_b5.Def_CutwidthCircuitLB_B2Circuit
import Definitions.hex_79.hex_7b.Def_CutwidthCircuitLB_B2Circuit_prefixValues
import Definitions.hex_80.hex_64.Def_CutwidthCircuitLB_B2Circuit_eval
import Definitions.hex_7d.hex_ce.Def_CutwidthCircuitLB_B2Circuit_IsRead
import Definitions.hex_ab.hex_2e.Def_CutwidthCircuitLB_B2Circuit_NonDegenerate
import Definitions.hex_63.hex_70.Def_CutwidthCircuitLB_ROBP
import Definitions.hex_1b.hex_e8.Def_CutwidthCircuitLB_ROBP_IsConsistentSegment
import Definitions.hex_32.hex_2e.Def_CutwidthCircuitLB_ROBP_IsAcceptingPath
import Definitions.hex_ba.hex_13.Def_CutwidthCircuitLB_ROBP_Accepts
import Definitions.hex_75.hex_e9.Def_CutwidthCircuitLB_ROBP_Computes
import Definitions.hex_b1.hex_a2.Def_CutwidthCircuitLB_ROBP_Unambiguous
import Definitions.hex_4a.hex_1b.Def_CutwidthCircuitLB_ROBP_width
import Definitions.hex_0c.hex_02.Def_CutwidthCircuitLB_ROBP_numEdges
import Definitions.hex_ee.hex_a6.Def_CombOpt_MatchingPolytope_Graph
import Definitions.hex_f8.hex_4a.Def_CombOpt_MatchingPolytope_Graph_IsLoopless
import Definitions.hex_ad.hex_49.Def_CutwidthCircuitLB_IsSubcubic
import Definitions.hex_e8.hex_24.Def_CutwidthCircuitLB_IsConnected
import Definitions.hex_b0.hex_f5.Def_CutwidthCircuitLB_edgeMultiset
import Definitions.hex_b4.hex_d1.Def_CutwidthCircuitLB_cutSize
import Definitions.hex_b8.hex_2b.Def_CutwidthCircuitLB_CutwidthLE
import Definitions.hex_8a.hex_ee.Def_CutwidthCircuitLB_CubicCutwidthAtMost


namespace CutwidthCircuitLB
namespace Dev51

open Classical in
/-- edges with exactly one end among the vertices of position `< i` -/
noncomputable def cutSet {V E : Type} [Fintype E] (ends : E → Sym2 V) (p : V → ℕ) (i : ℕ) : Finset E :=
  Finset.univ.filter (fun e => Sym2.lift ⟨fun a b => xor (decide (p a < i)) (decide (p b < i)),
    fun _ _ => Bool.xor_comm _ _⟩ (ends e) = true)

section Compile
open Classical

structure Net (n N : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  ends : E → Sym2 V
  loopless : ∀ e, ¬ (ends e).IsDiag
  cons : V → (E → Bool) → Prop
  loc : ∀ v a a', (∀ e, v ∈ ends e → a e = a' e) → (cons v a ↔ cons v a')
  card4 : ∀ v, {a : E → Bool | cons v a ∧ ∀ e, v ∉ ends e → a e = false}.ncard ≤ 4
  vv : Fin n → V
  vv_inj : Function.Injective vv
  ve : Fin n → E
  ve_mem : ∀ j, vv j ∈ ends (ve j)
  pos : V ≃ Fin N

namespace Net
variable {n N : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net n N V E)

noncomputable def F (t : ℕ) : Finset E := cutSet G.ends (fun v => (G.pos v).val) t

theorem xor_dec (A B : Prop) [Decidable A] [Decidable B] :
    (xor (decide A) (decide B) = true) ↔ ((A ∧ ¬B) ∨ (¬A ∧ B)) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem mem_F {e : E} {a b : V} {t : ℕ} (h : G.ends e = s(a, b)) :
    e ∈ G.F t ↔ (((G.pos a).val < t ∧ ¬ (G.pos b).val < t) ∨ (¬ (G.pos a).val < t ∧ (G.pos b).val < t)) := by
  unfold F cutSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, h, Sym2.lift_mk]
  exact xor_dec _ _

theorem ends_rep (e : E) : ∃ a b, G.ends e = s(a, b) := by
  have : ∀ z : Sym2 V, ∃ a b, z = s(a, b) := fun z => z.ind (fun a b => ⟨a, b, rfl⟩)
  exact this _

/-- an edge at vertex `v` (position `t`) is in exactly one of `F t`, `F (t+1)` -/
theorem inc_cut {v : V} {e : E} (hv : v ∈ G.ends e) :
    (e ∈ G.F (G.pos v).val ∧ e ∉ G.F ((G.pos v).val + 1)) ∨
    (e ∉ G.F (G.pos v).val ∧ e ∈ G.F ((G.pos v).val + 1)) := by
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hv
  have hne : u ≠ v := by
    intro h
    apply G.loopless e
    rw [hu, h]; exact Sym2.mk_isDiag_iff.2 rfl
  have hp : (G.pos v).val ≠ (G.pos u).val := by
    intro h; exact hne (G.pos.injective (Fin.ext h)).symm
  rw [mem_F G hu, mem_F G hu]
  omega

theorem F_interval {e : E} {t t' t'' : ℕ} (h1 : e ∈ G.F t) (h2 : e ∈ G.F t') (h3 : t ≤ t'')
    (h4 : t'' ≤ t') : e ∈ G.F t'' := by
  obtain ⟨a, b, h⟩ := G.ends_rep e
  rw [mem_F G h] at h1 h2 ⊢
  omega

theorem F_empty_of_ge {e : E} {t : ℕ} (ht : N ≤ t) : e ∉ G.F t := by
  obtain ⟨a, b, h⟩ := G.ends_rep e
  rw [mem_F G h]
  have := (G.pos a).isLt
  have := (G.pos b).isLt
  omega

noncomputable def St (t : ℕ) : Type := {a : E → Bool // ∀ e, e ∉ G.F t → a e = false}

noncomputable instance (t : ℕ) : Fintype (G.St t) := by unfold St; infer_instance
noncomputable instance (t : ℕ) : DecidableEq (G.St t) := by unfold St; infer_instance

noncomputable def restr (t : ℕ) (a : E → Bool) : G.St t :=
  ⟨fun e => if e ∈ G.F t then a e else false, by intro e he; simp [he]⟩

def Tr (t : Fin N) (σ : G.St t.val) (σ' : G.St (t.val + 1)) : Prop :=
  ∃ a : E → Bool, G.restr t.val a = σ ∧ G.restr (t.val + 1) a = σ' ∧ G.cons (G.pos.symm t) a

noncomputable def lab (t : Fin N) (σ : G.St t.val) (σ' : G.St (t.val + 1)) : Bool :=
  if h : ∃ j, G.vv j = G.pos.symm t then σ.1 (G.ve h.choose) || σ'.1 (G.ve h.choose) else false

noncomputable def tag (t : Fin N) : Option (Fin n) :=
  if h : ∃ j, G.vv j = G.pos.symm t then some h.choose else none

noncomputable def eqv (t : ℕ) : G.St t ≃ Fin (Fintype.card (G.St t)) := Fintype.equivFin _

noncomputable def edgeList (t : Fin N) :
    List (Fin (Fintype.card (G.St t.val)) × Fin (Fintype.card (G.St (t.val + 1))) × Bool) :=
  (Finset.univ.filter (fun pr : G.St t.val × G.St (t.val + 1) => G.Tr t pr.1 pr.2)).toList.map
    (fun pr => (G.eqv t.val pr.1, G.eqv (t.val + 1) pr.2, G.lab t pr.1 pr.2))

theorem F_zero : ∀ e : E, e ∉ G.F 0 := by
  intro e he
  obtain ⟨a, b, h⟩ := G.ends_rep e
  rw [mem_F G h] at he
  omega

theorem tag_spec (t : Fin N) (j : Fin n) : G.tag t = some j ↔ G.vv j = G.pos.symm t := by
  unfold tag
  constructor
  · intro h
    split_ifs at h with hex
    · have := hex.choose_spec
      have hj : hex.choose = j := Option.some.inj h
      rw [← hj]; exact this
  · intro h
    have hex : ∃ j, G.vv j = G.pos.symm t := ⟨j, h⟩
    rw [dif_pos hex]
    have := hex.choose_spec
    have : hex.choose = j := G.vv_inj (this.trans h.symm)
    rw [this]

theorem F_succ_of_not_inc {v : V} {e : E} (hv : v ∉ G.ends e) :
    e ∈ G.F ((G.pos v).val + 1) ↔ e ∈ G.F (G.pos v).val := by
  obtain ⟨a, b, h⟩ := G.ends_rep e
  have ha : a ≠ v := by intro h'; apply hv; rw [h, h']; exact Sym2.mem_mk_left _ _
  have hb : b ≠ v := by intro h'; apply hv; rw [h, h']; exact Sym2.mem_mk_right _ _
  have ha' : (G.pos a).val ≠ (G.pos v).val := fun h' => ha (G.pos.injective (Fin.ext h'))
  have hb' : (G.pos b).val ≠ (G.pos v).val := fun h' => hb (G.pos.injective (Fin.ext h'))
  rw [mem_F G h, mem_F G h]
  omega

theorem outdeg_pair (t : Fin N) (σ : G.St t.val) :
    (Finset.univ.filter (fun σ' : G.St (t.val + 1) => G.Tr t σ σ')).card ≤ 4 := by
  set v := G.pos.symm t with hv
  have hpv : (G.pos v).val = t.val := by simp [hv]
  have key : ∀ σ' : G.St (t.val + 1), G.Tr t σ σ' →
      ∃ a, G.restr t.val a = σ ∧ G.restr (t.val + 1) a = σ' ∧ G.cons v a := fun σ' h => h
  choose! a ha using key
  rw [← Set.ncard_coe_finset]
  refine le_trans (Set.ncard_le_ncard_of_injOn
    (fun σ' : G.St (t.val + 1) => fun e => if v ∈ G.ends e then a σ' e else false) ?_ ?_) (G.card4 v)
  · intro σ' hσ'
    have hσ'' : G.Tr t σ σ' := by simpa using hσ'
    obtain ⟨_, _, h3⟩ := ha σ' hσ''
    refine ⟨?_, ?_⟩
    · exact (G.loc v _ _ (fun e he => by simp [he])).1 h3
    · intro e he; simp [he]
  · intro σ₁ h₁ σ₂ h₂ heq
    have h₁' : G.Tr t σ σ₁ := by simpa using h₁
    have h₂' : G.Tr t σ σ₂ := by simpa using h₂
    obtain ⟨e1, e2, _⟩ := ha σ₁ h₁'
    obtain ⟨f1, f2, _⟩ := ha σ₂ h₂'
    apply Subtype.ext
    funext e
    have hs1 : σ₁.1 e = if e ∈ G.F (t.val + 1) then a σ₁ e else false := by
      conv_lhs => rw [← e2]
      rfl
    have hs2 : σ₂.1 e = if e ∈ G.F (t.val + 1) then a σ₂ e else false := by
      conv_lhs => rw [← f2]
      rfl
    by_cases hF : e ∈ G.F (t.val + 1)
    · by_cases hinc : v ∈ G.ends e
      · have := congrFun heq e
        simp only [hinc, if_true] at this
        rw [hs1, hs2]; simp [hF, this]
      · have hFt : e ∈ G.F t.val := by
          have := G.F_succ_of_not_inc (v := v) hinc
          rw [hpv] at this; exact this.1 hF
        have t1 : σ.1 e = if e ∈ G.F t.val then a σ₁ e else false := by
          conv_lhs => rw [← e1]
          rfl
        have t2 : σ.1 e = if e ∈ G.F t.val then a σ₂ e else false := by
          conv_lhs => rw [← f1]
          rfl
        rw [hs1, hs2]; simp [hF]
        simp only [hFt, if_true] at t1 t2
        rw [← t1, ← t2]
    · rw [hs1, hs2]; simp [hF]

theorem card_St_le (t : ℕ) : Fintype.card (G.St t) ≤ 2 ^ (G.F t).card := by
  have : Fintype.card (G.St t) ≤ Fintype.card ({e // e ∈ G.F t} → Bool) := by
    refine Fintype.card_le_of_injective (fun σ e => σ.1 e.1) ?_
    intro σ₁ σ₂ h
    apply Subtype.ext
    funext e
    by_cases he : e ∈ G.F t
    · exact congrFun h ⟨e, he⟩
    · rw [σ₁.2 e he, σ₂.2 e he]
  simpa using this

theorem countP_toList {α : Type} (S : Finset α) (q : α → Prop) [DecidablePred q] :
    S.toList.countP (fun a => decide (q a)) = (S.filter q).card := by
  have : (S.toList : Multiset α) = S.val := Multiset.coe_toList S.val
  rw [← Multiset.coe_countP, this, Multiset.countP_eq_card_filter]
  rfl

theorem edgeList_outdeg (t : Fin N) (u : Fin (Fintype.card (G.St t.val))) :
    (G.edgeList t).countP (fun e => e.1 = u) ≤ 4 := by
  unfold edgeList
  rw [List.countP_map]
  have h : ((fun e : Fin (Fintype.card (G.St t.val)) × Fin (Fintype.card (G.St (t.val + 1))) × Bool =>
      decide (e.1 = u)) ∘ (fun pr : G.St t.val × G.St (t.val + 1) =>
      (G.eqv t.val pr.1, G.eqv (t.val + 1) pr.2, G.lab t pr.1 pr.2)))
      = fun pr => decide (G.eqv t.val pr.1 = u) := rfl
  rw [h, countP_toList (Finset.univ.filter (fun pr : G.St t.val × G.St (t.val + 1) => G.Tr t pr.1 pr.2))
    (fun pr => G.eqv t.val pr.1 = u)]
  set σ₀ := (G.eqv t.val).symm u
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
    (fun σ' : G.St (t.val + 1) => G.Tr t σ₀ σ')).image (fun σ' => (σ₀, σ'))) ?_)
    (le_trans Finset.card_image_le (G.outdeg_pair t σ₀))
  intro pr hpr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr
  obtain ⟨h1, h2⟩ := hpr
  have : pr.1 = σ₀ := by simp only [σ₀]; rw [← h2]; simp
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨pr.2, ?_, ?_⟩
  · rw [← this]; exact h1
  · rw [← this]

noncomputable def rob : ROBP n where
  len := N
  layerSize i := Fintype.card (G.St i.val)
  start := G.eqv 0 ⟨fun _ => false, fun _ _ => rfl⟩
  accept := G.eqv N ⟨fun _ => false, fun _ _ => rfl⟩
  tag := G.tag
  edges := G.edgeList
  outdeg_le := G.edgeList_outdeg
  tag_unique := by
    intro j
    refine ⟨G.pos (G.vv j), ?_, ?_⟩
    · show G.tag _ = some j
      rw [tag_spec]; simp
    · intro t ht
      rw [tag_spec] at ht
      rw [ht]; simp

theorem glue (seq : ℕ → E → Bool) (x : Fin n → Bool)
    (H0 : ∀ t ≤ N, ∀ e, e ∉ G.F t → seq t e = false)
    (Htr : ∀ t : Fin N, ∃ a : E → Bool, (∀ e, seq t e = if e ∈ G.F t then a e else false) ∧
      (∀ e, seq (t.val + 1) e = if e ∈ G.F (t.val + 1) then a e else false) ∧
      G.cons (G.pos.symm t) a)
    (Hlab : ∀ (t : Fin N) (j : Fin n), G.vv j = G.pos.symm t →
      (seq t (G.ve j) || seq (t.val + 1) (G.ve j)) = x j) :
    ∃ a : E → Bool, (∀ v, G.cons v a) ∧ (∀ j, a (G.ve j) = x j) ∧
      ∀ t ≤ N, ∀ e, seq t e = if e ∈ G.F t then a e else false := by
  have C : ∀ e t t', t ≤ t' → t' ≤ N → e ∈ G.F t → e ∈ G.F t' → seq t e = seq t' e := by
    intro e t t' htt
    induction t', htt using Nat.le_induction with
    | base => intro _ _ _; rfl
    | succ t' htt ih =>
      intro hN h1 h2
      have h3 : e ∈ G.F t' := G.F_interval h1 h2 htt (Nat.le_succ _)
      rw [ih (by omega) h1 h3]
      obtain ⟨a, ha1, ha2, _⟩ := Htr ⟨t', by omega⟩
      rw [ha1, ha2]
      simp [h3, h2]
  let a : E → Bool := fun e => decide (∃ t ≤ N, seq t e = true)
  have D : ∀ t ≤ N, ∀ e, e ∈ G.F t → seq t e = a e := by
    intro t ht e he
    have key : seq t e = true ↔ a e = true := by
      constructor
      · intro h; simp only [a, decide_eq_true_eq]; exact ⟨t, ht, h⟩
      · intro h
        simp only [a, decide_eq_true_eq] at h
        obtain ⟨t', ht', h'⟩ := h
        have hF' : e ∈ G.F t' := by
          by_contra hn; rw [H0 t' ht' e hn] at h'; exact absurd h' (by simp)
        rcases le_total t t' with hle | hle
        · rw [C e t t' hle ht' he hF']; exact h'
        · rw [← C e t' t hle ht hF' he]; exact h'
    cases h1 : seq t e <;> cases h2 : a e <;> simp_all
  have E' : ∀ t ≤ N, ∀ e, seq t e = if e ∈ G.F t then a e else false := by
    intro t ht e
    by_cases he : e ∈ G.F t
    · rw [if_pos he]; exact D t ht e he
    · rw [if_neg he]; exact H0 t ht e he
  refine ⟨a, ?_, ?_, E'⟩
  · intro v
    set t : Fin N := G.pos v with ht
    have hv : G.pos.symm t = v := by simp [ht]
    obtain ⟨b, hb1, hb2, hb3⟩ := Htr t
    rw [hv] at hb3
    rw [← G.loc v b a ?_]
    · exact hb3
    · intro e he
      have hp : (G.pos v).val = t.val := by simp [ht]
      rcases G.inc_cut he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hp] at h1
        have := hb1 e; rw [if_pos h1] at this
        rw [← this]; exact D t.val t.isLt.le e h1
      · rw [hp] at h2
        have := hb2 e; rw [if_pos h2] at this
        rw [← this]; exact D (t.val + 1) (by have := t.isLt; omega) e h2
  · intro j
    set t : Fin N := G.pos (G.vv j) with ht
    have hv : G.vv j = G.pos.symm t := by simp [ht]
    have hl := Hlab t j hv
    have hp : (G.pos (G.vv j)).val = t.val := by simp [ht]
    rcases G.inc_cut (G.ve_mem j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hp] at h1 h2
      rw [D t.val t.isLt.le _ h1, H0 (t.val + 1) (by have := t.isLt; omega) _ h2] at hl
      simpa using hl
    · rw [hp] at h1 h2
      rw [H0 t.val t.isLt.le _ h1, D (t.val + 1) (by have := t.isLt; omega) _ h2] at hl
      simpa using hl

theorem lab_eq (t : Fin N) (j : Fin n) (h : G.vv j = G.pos.symm t) (σ : G.St t.val)
    (σ' : G.St (t.val + 1)) : G.lab t σ σ' = (σ.1 (G.ve j) || σ'.1 (G.ve j)) := by
  have hex : ∃ j, G.vv j = G.pos.symm t := ⟨j, h⟩
  unfold lab
  rw [dif_pos hex]
  have : hex.choose = j := G.vv_inj (hex.choose_spec.trans h.symm)
  rw [this]

theorem mem_edgeList (t : Fin N) (ε : Fin (Fintype.card (G.St t.val)) × Fin (Fintype.card (G.St (t.val + 1))) × Bool) :
    ε ∈ G.edgeList t ↔ ∃ (σ : G.St t.val) (σ' : G.St (t.val + 1)), G.Tr t σ σ' ∧
      ε = (G.eqv t.val σ, G.eqv (t.val + 1) σ', G.lab t σ σ') := by
  unfold edgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨pr, hpr, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter] at hpr
    exact ⟨pr.1, pr.2, hpr.2, rfl⟩
  · rintro ⟨σ, σ', h, rfl⟩
    refine ⟨(σ, σ'), ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h⟩

theorem edgeList_nodup (t : Fin N) : (G.edgeList t).Nodup := by
  unfold edgeList
  refine List.Nodup.map ?_ (Finset.nodup_toList _)
  intro p q h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, _⟩ := h
  exact Prod.ext ((G.eqv _).injective h1) ((G.eqv _).injective h2)

theorem edge_det (t : Fin N) (ε : Fin (Fintype.card (G.St t.val)) × Fin (Fintype.card (G.St (t.val + 1))) × Bool)
    (hε : ε ∈ G.edgeList t) :
    G.Tr t ((G.eqv t.val).symm ε.1) ((G.eqv (t.val + 1)).symm ε.2.1) ∧
    ε.2.2 = G.lab t ((G.eqv t.val).symm ε.1) ((G.eqv (t.val + 1)).symm ε.2.1) := by
  obtain ⟨σ, σ', h, rfl⟩ := (G.mem_edgeList t ε).1 hε
  simp [h]

theorem path_data (x : Fin n → Bool)
    (vs : (i : Fin (G.rob.len + 1)) → Fin (G.rob.layerSize i))
    (es : (t : Fin G.rob.len) → Fin (G.rob.edges t).length)
    (h : G.rob.IsAcceptingPath vs es x) :
    ∃ a : E → Bool, (∀ v, G.cons v a) ∧ (∀ j, a (G.ve j) = x j) ∧
      ∀ t : Fin (N + 1), (G.eqv t.val).symm (vs t) = G.restr t.val a := by
  obtain ⟨_, _, hc⟩ := h
  let S : (t : Fin (N + 1)) → G.St t.val := fun t => (G.eqv t.val).symm (vs t)
  let seq : ℕ → E → Bool := fun t => if h : t < N + 1 then (S ⟨t, h⟩).1 else fun _ => false
  have hseq : ∀ t : Fin (N + 1), seq t.val = (S t).1 := by
    intro t; simp only [seq, dif_pos t.isLt]
  have step : ∀ t : Fin N, G.Tr t (S t.castSucc) (S t.succ) ∧
      ((G.rob.edges t).get (es t)).2.2 = G.lab t (S t.castSucc) (S t.succ) := by
    intro t
    have hm : (G.rob.edges t).get (es t) ∈ G.edgeList t := List.get_mem _ _
    obtain ⟨h1, h2⟩ := G.edge_det t _ hm
    obtain ⟨c1, c2, _⟩ := hc t (Nat.zero_le _) t.isLt
    have e1 : ((G.rob.edges t).get (es t)).1 = vs t.castSucc := c1
    have e2 : ((G.rob.edges t).get (es t)).2.1 = vs t.succ := c2
    rw [e1, e2] at h1 h2
    exact ⟨h1, h2⟩
  have key := G.glue seq x
    (by intro t ht e he; rw [show t = (⟨t, by omega⟩ : Fin (N + 1)).val from rfl, hseq]; exact (S _).2 e he)
    (by
      intro t
      obtain ⟨a, h1, h2, h3⟩ := (step t).1
      refine ⟨a, ?_, ?_, h3⟩
      · intro e
        have := hseq t.castSucc
        simp only [Fin.val_castSucc] at this
        rw [this, ← h1]; rfl
      · intro e
        have := hseq t.succ
        simp only [Fin.val_succ] at this
        rw [this, ← h2]; rfl)
    (by
      intro t j hj
      obtain ⟨c1, c2, c3⟩ := hc t (Nat.zero_le _) t.isLt
      have htag : G.rob.tag t = some j := (G.tag_spec t j).2 hj
      have := c3 j htag
      rw [(step t).2, G.lab_eq t j hj] at this
      have e1 := hseq t.castSucc
      have e2 := hseq t.succ
      simp only [Fin.val_castSucc] at e1
      simp only [Fin.val_succ] at e2
      rw [e1, e2]; exact this)
  obtain ⟨a, h1, h2, h3⟩ := key
  refine ⟨a, h1, h2, ?_⟩
  intro t
  apply Subtype.ext
  funext e
  have := h3 t.val (by have := t.isLt; omega) e
  rw [hseq t] at this
  rw [this]; rfl

theorem lab_restr (t : Fin N) (j : Fin n) (hj : G.vv j = G.pos.symm t) (a : E → Bool) :
    ((G.restr t.val a).1 (G.ve j) || (G.restr (t.val + 1) a).1 (G.ve j)) = a (G.ve j) := by
  have hp : (G.pos (G.vv j)).val = t.val := by simp [hj]
  rcases G.inc_cut (G.ve_mem j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hp] at h1 h2
    simp [restr, h1, h2]
  · rw [hp] at h1 h2
    simp [restr, h1, h2]

theorem restr_zero (a : E → Bool) : G.restr 0 a = ⟨fun _ => false, fun _ _ => rfl⟩ := by
  apply Subtype.ext; funext e; simp [restr, G.F_zero e]

theorem restr_last (a : E → Bool) : G.restr N a = ⟨fun _ => false, fun _ _ => rfl⟩ := by
  apply Subtype.ext; funext e; simp [restr, G.F_empty_of_ge (le_refl N) (e := e)]

theorem mk_path (x : Fin n → Bool) (a : E → Bool) (hs : ∀ v, G.cons v a)
    (hx : ∀ j, a (G.ve j) = x j) :
    ∃ (vs : (i : Fin (G.rob.len + 1)) → Fin (G.rob.layerSize i))
      (es : (t : Fin G.rob.len) → Fin (G.rob.edges t).length), G.rob.IsAcceptingPath vs es x := by
  let ε : (t : Fin N) → Fin (Fintype.card (G.St t.val)) × Fin (Fintype.card (G.St (t.val + 1))) × Bool :=
    fun t => (G.eqv t.val (G.restr t.val a), G.eqv (t.val + 1) (G.restr (t.val + 1) a),
      G.lab t (G.restr t.val a) (G.restr (t.val + 1) a))
  have hmem : ∀ t : Fin N, ε t ∈ G.edgeList t := fun t =>
    (G.mem_edgeList t _).2 ⟨_, _, ⟨a, rfl, rfl, hs _⟩, rfl⟩
  choose es hes using fun t => List.mem_iff_get.1 (hmem t)
  refine ⟨fun t => G.eqv t.val (G.restr t.val a), es, ?_, ?_, ?_⟩
  · show G.eqv 0 (G.restr 0 a) = G.eqv 0 _
    rw [G.restr_zero]
  · show G.eqv N (G.restr N a) = G.eqv N _
    rw [G.restr_last]
  · intro t _ _
    have h := hes t
    have e1 : ((G.edgeList t).get (es t)).1 = G.eqv t.val (G.restr t.val a) := by rw [h]
    have e2 : ((G.edgeList t).get (es t)).2.1 = G.eqv (t.val + 1) (G.restr (t.val + 1) a) := by rw [h]
    have e3 : ((G.edgeList t).get (es t)).2.2 = G.lab t (G.restr t.val a) (G.restr (t.val + 1) a) := by rw [h]
    refine ⟨e1, e2, ?_⟩
    intro j hj
    have hj' := (G.tag_spec t j).1 hj
    have : ((G.rob.edges t).get (es t)).2.2 = _ := e3
    rw [this, G.lab_eq t j hj', G.lab_restr t j hj' a, hx]

theorem rob_computes (f : (Fin n → Bool) → Bool)
    (hex : ∀ x, f x = true ↔ ∃ a : E → Bool, (∀ v, G.cons v a) ∧ ∀ j, a (G.ve j) = x j) :
    G.rob.Computes f := by
  intro x
  constructor
  · rintro ⟨vs, es, h⟩
    obtain ⟨a, h1, h2, _⟩ := G.path_data x vs es h
    exact (hex x).2 ⟨a, h1, h2⟩
  · intro hf
    obtain ⟨a, h1, h2⟩ := (hex x).1 hf
    obtain ⟨vs, es, h⟩ := G.mk_path x a h1 h2
    exact ⟨vs, es, h⟩

theorem entry_eq (x : Fin n → Bool)
    (vs : (i : Fin (G.rob.len + 1)) → Fin (G.rob.layerSize i))
    (es : (t : Fin G.rob.len) → Fin (G.rob.edges t).length)
    (h : G.rob.IsAcceptingPath vs es x) (t : Fin N) :
    (G.edgeList t).get (es t) = (vs t.castSucc, vs t.succ,
      G.lab t ((G.eqv t.val).symm (vs t.castSucc)) ((G.eqv (t.val + 1)).symm (vs t.succ))) := by
  obtain ⟨_, _, hc⟩ := h
  have hm : (G.rob.edges t).get (es t) ∈ G.edgeList t := List.get_mem _ _
  obtain ⟨h1, h2⟩ := G.edge_det t _ hm
  obtain ⟨c1, c2, _⟩ := hc t (Nat.zero_le _) t.isLt
  have e1 : ((G.rob.edges t).get (es t)).1 = vs t.castSucc := c1
  have e2 : ((G.rob.edges t).get (es t)).2.1 = vs t.succ := c2
  have e3 : ((G.edgeList t).get (es t)).2.2 = G.lab t ((G.eqv t.val).symm (vs t.castSucc))
      ((G.eqv (t.val + 1)).symm (vs t.succ)) := by
    have : ((G.rob.edges t).get (es t)).2.2 = _ := h2
    rw [e1, e2] at this; exact this
  exact Prod.ext e1 (Prod.ext e2 e3)

theorem rob_unamb
    (huniq : ∀ a a' : E → Bool, (∀ v, G.cons v a) → (∀ v, G.cons v a') →
      (∀ j, a (G.ve j) = a' (G.ve j)) → a = a') : G.rob.Unambiguous := by
  intro x ⟨vs, es, h⟩
  refine ⟨(vs, es), h, ?_⟩
  rintro ⟨vs', es'⟩ h'
  obtain ⟨a, ha1, ha2, ha3⟩ := G.path_data x vs es h
  obtain ⟨b, hb1, hb2, hb3⟩ := G.path_data x vs' es' h'
  have hab : a = b := huniq a b ha1 hb1 (fun j => by rw [ha2, hb2])
  subst hab
  have hvs : vs' = vs := by
    funext t
    apply (G.eqv t.val).symm.injective
    rw [ha3 t, hb3 t]
  subst hvs
  have hes : es' = es := by
    funext t
    apply (List.nodup_iff_injective_get.1 (G.edgeList_nodup t))
    show (G.edgeList t).get (es' t) = (G.edgeList t).get (es t)
    rw [G.entry_eq x _ es' h' t, G.entry_eq x _ es h t]
  subst hes
  rfl

theorem fiber_le (t : Fin N) (σ : G.St t.val) :
    ((Finset.univ.filter (fun pr : G.St t.val × G.St (t.val + 1) => G.Tr t pr.1 pr.2)).filter
      (fun pr => pr.1 = σ)).card ≤ 4 := by
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
    (fun σ' : G.St (t.val + 1) => G.Tr t σ σ')).image (fun σ' => (σ, σ'))) ?_)
    (le_trans Finset.card_image_le (G.outdeg_pair t σ))
  intro pr hpr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr
  obtain ⟨h1, h2⟩ := hpr
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨pr.2, ?_, ?_⟩
  · rw [← h2]; exact h1
  · rw [← h2]

theorem edgeList_length_le (t : Fin N) : (G.edgeList t).length ≤ 4 * 2 ^ (G.F t.val).card := by
  unfold edgeList
  rw [List.length_map, Finset.length_toList]
  set S := Finset.univ.filter (fun pr : G.St t.val × G.St (t.val + 1) => G.Tr t pr.1 pr.2)
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc ∑ σ : G.St t.val, (S.filter (fun pr => pr.1 = σ)).card
      ≤ ∑ σ : G.St t.val, 4 := Finset.sum_le_sum (fun σ _ => G.fiber_le t σ)
    _ = Fintype.card (G.St t.val) * 4 := by simp
    _ ≤ 2 ^ (G.F t.val).card * 4 := Nat.mul_le_mul_right _ (G.card_St_le _)
    _ = 4 * 2 ^ (G.F t.val).card := by ring

theorem rob_width (w : ℕ) (hw : ∀ i ≤ N, (G.F i).card ≤ w) : G.rob.width ≤ 2 ^ w := by
  unfold ROBP.width
  refine Finset.sup_le (fun i _ => ?_)
  show Fintype.card (G.St i.val) ≤ 2 ^ w
  exact le_trans (G.card_St_le _) (Nat.pow_le_pow_right (by norm_num) (hw _ (by have : i.val < N + 1 := i.isLt; omega)))

theorem rob_numEdges (w : ℕ) (hw : ∀ i ≤ N, (G.F i).card ≤ w) :
    G.rob.numEdges ≤ 4 * N * 2 ^ w := by
  unfold ROBP.numEdges
  calc ∑ t : Fin G.rob.len, (G.rob.edges t).length
      ≤ ∑ t : Fin N, 4 * 2 ^ w := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        exact le_trans (G.edgeList_length_le t)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hw _ t.isLt.le)))
    _ = 4 * N * 2 ^ w := by simp [Finset.sum_const]; ring

end Net

/-- S1: generic compiler from a constraint network with an ordering to a read-once program. -/
theorem compile {n N : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (cons : V → (E → Bool) → Prop)
    (hloc : ∀ v a a', (∀ e, v ∈ ends e → a e = a' e) → (cons v a ↔ cons v a'))
    (hcard : ∀ v, {a : E → Bool | cons v a ∧ ∀ e, v ∉ ends e → a e = false}.ncard ≤ 4)
    (vv : Fin n → V) (hvv : Function.Injective vv) (ve : Fin n → E) (hve : ∀ j, vv j ∈ ends (ve j))
    (pos : V ≃ Fin N) (f : (Fin n → Bool) → Bool)
    (hex : ∀ x, f x = true ↔ ∃ a : E → Bool, (∀ v, cons v a) ∧ ∀ j, a (ve j) = x j)
    (huniq : ∀ a a' : E → Bool, (∀ v, cons v a) → (∀ v, cons v a') →
      (∀ j, a (ve j) = a' (ve j)) → a = a')
    (w : ℕ) (hw : ∀ i ≤ N, (cutSet ends (fun v => (pos v).val) i).card ≤ w) :
    ∃ R : ROBP n, R.Computes f ∧ R.Unambiguous ∧ R.len = N ∧ R.width ≤ 2 ^ w ∧
      R.numEdges ≤ 4 * N * 2 ^ w := by
  classical
  let G : Net n N V E := ⟨ends, hloop, cons, hloc, hcard, vv, hvv, ve, hve, pos⟩
  exact ⟨G.rob, G.rob_computes f hex, G.rob_unamb huniq, rfl, G.rob_width w hw,
    G.rob_numEdges w hw⟩
end Compile

noncomputable section Circ
open Classical

variable {n : ℕ} (C : B2Circuit n)

abbrev Sg : Type := Fin n ⊕ Fin C.size
abbrev Sl : Type := Fin C.size × Fin 2

/-- the signal read by the slot `u = (g, i)` (`i`-th input of gate `g`) -/
noncomputable def srcOf (u : Sl C) : Sg C :=
  Sum.map id (fun k : Fin u.1.val => (⟨k.val, k.isLt.trans u.1.isLt⟩ : Fin C.size))
    (if u.2 = 0 then C.pred₁ u.1 else C.pred₂ u.1)

/-- number of uses of a signal -/
noncomputable def kk (σ : Sg C) : ℕ := Fintype.card {u : Sl C // srcOf C u = σ}

noncomputable def eU (σ : Sg C) : {u : Sl C // srcOf C u = σ} ≃ Fin (kk C σ) := Fintype.equivFin _

abbrev Vt : Type := Σ σ : Sg C, Fin (max 1 (kk C σ))
abbrev Ed : Type := Σ σ : Sg C, (Fin (kk C σ) ⊕ Fin (kk C σ - 1))

noncomputable def useAt (σ : Sg C) (i : Fin (kk C σ)) : Sl C := ((eU C σ).symm i).1

theorem srcOf_useAt (σ : Sg C) (i : Fin (kk C σ)) : srcOf C (useAt C σ i) = σ :=
  ((eU C σ).symm i).2

/-- position `j` (clamped) on the chain of the signal `σ`; position `0` is the signal itself -/
def pv (σ : Sg C) (j : ℕ) : Vt C := ⟨σ, ⟨min j (max 1 (kk C σ) - 1), by omega⟩⟩

def gateV (u : Sl C) : Vt C := pv C (Sum.inr u.1) 0

def ends : Ed C → Sym2 (Vt C)
  | ⟨σ, Sum.inl i⟩ => s(pv C σ (i.val + 1), gateV C (useAt C σ i))
  | ⟨σ, Sum.inr m⟩ => s(pv C σ m.val, pv C σ (m.val + 1))

/-- the wire entering input `i` of gate `g` -/
noncomputable def inE (g : Fin C.size) (i : Fin 2) : Ed C :=
  ⟨srcOf C (g, i), Sum.inl (eU C _ ⟨(g, i), rfl⟩)⟩

noncomputable def consFn : Vt C → (Ed C → Bool) → Prop
  | ⟨σ, j⟩, a =>
    if j.val = 0 then
      (match σ with
        | Sum.inl _ => True
        | Sum.inr g =>
          (∀ e : Ed C, (⟨Sum.inr g, j⟩ : Vt C) ∈ ends C e → e.1 = Sum.inr g →
              a e = C.op g (a (inE C g 0)) (a (inE C g 1))) ∧
          (kk C (Sum.inr g) = 0 → C.op g (a (inE C g 0)) (a (inE C g 1)) = true))
    else ∀ e e' : Ed C, (⟨σ, j⟩ : Vt C) ∈ ends C e → (⟨σ, j⟩ : Vt C) ∈ ends C e' → a e = a e'

def lastG : Fin C.size := ⟨C.size - 1, Nat.sub_lt C.size_pos Nat.one_pos⟩

theorem srcOf_zero (g : Fin C.size) : srcOf C (g, 0) =
    Sum.map id (fun k : Fin g.val => (⟨k.val, k.isLt.trans g.isLt⟩ : Fin C.size)) (C.pred₁ g) := by
  simp [srcOf]

theorem srcOf_one (g : Fin C.size) : srcOf C (g, 1) =
    Sum.map id (fun k : Fin g.val => (⟨k.val, k.isLt.trans g.isLt⟩ : Fin C.size)) (C.pred₂ g) := by
  simp [srcOf]

theorem srcOf_lt {u : Sl C} {h : Fin C.size} (hu : srcOf C u = Sum.inr h) : h.val < u.1.val := by
  obtain ⟨g, i⟩ := u
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [srcOf_zero] at hu
    rcases hp : C.pred₁ g with j | k
    · rw [hp] at hu; simp at hu
    · rw [hp] at hu
      simp only [Sum.map_inr, Sum.inr.injEq] at hu
      rw [← hu]; exact k.isLt
  · rw [srcOf_one] at hu
    rcases hp : C.pred₂ g with j | k
    · rw [hp] at hu; simp at hu
    · rw [hp] at hu
      simp only [Sum.map_inr, Sum.inr.injEq] at hu
      rw [← hu]; exact k.isLt

theorem used_of_isRead {τ : Fin n ⊕ Fin C.size} (h : C.IsRead τ) :
    τ = Sum.inr (lastG C) ∨ ∃ u : Sl C, srcOf C u = τ := by
  induction h with
  | output => left; rfl
  | pred₁ g _ _ => right; exact ⟨(g, 0), srcOf_zero C g⟩
  | pred₂ g _ _ => right; exact ⟨(g, 1), srcOf_one C g⟩

theorem kk_zero_iff (hC : C.NonDegenerate) (σ : Sg C) : kk C σ = 0 ↔ σ = Sum.inr (lastG C) := by
  constructor
  · intro h0
    by_contra hne
    have hex : ∃ u : Sl C, srcOf C u = σ := by
      rcases σ with j | g
      · rcases used_of_isRead C (hC j) with h | h
        · simp at h
        · exact h
      · have hg : g.val + 1 < C.size := by
          have : g ≠ lastG C := fun h => hne (by rw [h])
          have h2 : g.val ≠ C.size - 1 := fun h => this (Fin.ext h)
          have := g.isLt
          omega
        obtain ⟨h, hgh, hh⟩ := C.single_sink g hg
        rcases hh with hh | hh
        · exact ⟨(h, 0), by rw [srcOf_zero, hh]; rfl⟩
        · exact ⟨(h, 1), by rw [srcOf_one, hh]; rfl⟩
    obtain ⟨u, hu⟩ := hex
    have : 0 < kk C σ := Fintype.card_pos_iff.2 ⟨⟨u, hu⟩⟩
    omega
  · intro h
    subst h
    unfold kk
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨u, hu⟩ => ?_⟩
    have := srcOf_lt C hu
    have h2 := u.1.isLt
    simp [lastG] at this
    omega

theorem sum_kk : ∑ σ : Sg C, kk C σ = 2 * C.size := by
  have : Fintype.card (Σ σ : Sg C, {u : Sl C // srcOf C u = σ}) = Fintype.card (Sl C) :=
    Fintype.card_congr (Equiv.sigmaFiberEquiv (srcOf C))
  rw [Fintype.card_sigma] at this
  simp only [kk]
  rw [this]; simp [Sl]; ring

theorem card_zero (hC : C.NonDegenerate) :
    (Finset.univ.filter (fun σ : Sg C => kk C σ = 0)).card = 1 := by
  have : Finset.univ.filter (fun σ : Sg C => kk C σ = 0) = {Sum.inr (lastG C)} := by
    ext σ; simp [kk_zero_iff C hC]
  rw [this]; simp

theorem card_Vt (hC : C.NonDegenerate) : Fintype.card (Vt C) = 2 * C.size + 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∀ σ : Sg C, max 1 (kk C σ) = kk C σ + (if kk C σ = 0 then 1 else 0) := by
    intro σ; split_ifs with h <;> omega
  simp only [h1]
  rw [Finset.sum_add_distrib, sum_kk, ← Finset.card_filter, card_zero C hC]

theorem card_Ed (hC : C.NonDegenerate) : Fintype.card (Ed C) + n = 3 * C.size + 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have h1 : ∀ σ : Sg C, (kk C σ + (kk C σ - 1)) + (if ¬ kk C σ = 0 then 1 else 0) = 2 * kk C σ := by
    intro σ; split_ifs with h <;> omega
  have h2 : ∑ σ : Sg C, ((kk C σ + (kk C σ - 1)) + (if ¬ kk C σ = 0 then 1 else 0)) = 4 * C.size := by
    simp only [h1]; rw [← Finset.mul_sum, sum_kk]; ring
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h2
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Sg C)))
    (fun σ => kk C σ = 0)
  rw [card_zero C hC] at h4
  have h5 : Fintype.card (Sg C) = n + C.size := by simp [Sg]
  simp only [Finset.card_univ] at h4
  have := C.size_pos
  omega

theorem pv_eq_iff (σ : Sg C) (x : ℕ) (σ' : Sg C) (j : Fin (max 1 (kk C σ'))) :
    pv C σ x = ⟨σ', j⟩ ↔ σ = σ' ∧ min x (max 1 (kk C σ') - 1) = j.val := by
  constructor
  · intro h
    have h1 : σ = σ' := congrArg Sigma.fst h
    subst h1
    refine ⟨rfl, ?_⟩
    have := congrArg (fun v : Vt C => (v.2 : ℕ)) h
    simpa [pv] using this
  · rintro ⟨rfl, h⟩
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))

theorem gateV_eq_iff (u : Sl C) (σ' : Sg C) (j : Fin (max 1 (kk C σ'))) :
    gateV C u = ⟨σ', j⟩ ↔ σ' = Sum.inr u.1 ∧ j.val = 0 := by
  unfold gateV
  rw [pv_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by simpa using h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by simp [h2]⟩

theorem mem_ends_tap (σ : Sg C) (i : Fin (kk C σ)) (σ' : Sg C) (j : Fin (max 1 (kk C σ'))) :
    (⟨σ', j⟩ : Vt C) ∈ ends C ⟨σ, Sum.inl i⟩ ↔
      (σ = σ' ∧ min (i.val + 1) (max 1 (kk C σ') - 1) = j.val) ∨
      (σ' = Sum.inr (useAt C σ i).1 ∧ j.val = 0) := by
  simp only [ends, Sym2.mem_iff]
  have e1 : (⟨σ', j⟩ : Vt C) = pv C σ (i.val + 1) ↔ _ := eq_comm.trans (pv_eq_iff C σ _ σ' j)
  have e2 : (⟨σ', j⟩ : Vt C) = gateV C (useAt C σ i) ↔ _ := eq_comm.trans (gateV_eq_iff C _ σ' j)
  rw [e1, e2]

theorem mem_ends_chain (σ : Sg C) (m : Fin (kk C σ - 1)) (σ' : Sg C) (j : Fin (max 1 (kk C σ'))) :
    (⟨σ', j⟩ : Vt C) ∈ ends C ⟨σ, Sum.inr m⟩ ↔
      σ = σ' ∧ (min m.val (max 1 (kk C σ') - 1) = j.val ∨ min (m.val + 1) (max 1 (kk C σ') - 1) = j.val) := by
  simp only [ends, Sym2.mem_iff]
  have e1 : (⟨σ', j⟩ : Vt C) = pv C σ m.val ↔ _ := eq_comm.trans (pv_eq_iff C σ _ σ' j)
  have e2 : (⟨σ', j⟩ : Vt C) = pv C σ (m.val + 1) ↔ _ := eq_comm.trans (pv_eq_iff C σ _ σ' j)
  rw [e1, e2]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨h.1, Or.inr h.2⟩
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

theorem loopless : ∀ e : Ed C, ¬ (ends C e).IsDiag := by
  rintro ⟨σ, r | m⟩
  · simp only [ends, Sym2.mk_isDiag_iff]
    intro h
    have h1 : σ = Sum.inr (useAt C σ r).1 := congrArg Sigma.fst h
    have := srcOf_lt C (u := useAt C σ r) (h := (useAt C σ r).1) (by rw [srcOf_useAt]; exact h1)
    exact lt_irrefl _ this
  · simp only [ends, Sym2.mk_isDiag_iff]
    intro h
    have h2 := congrArg (fun v : Vt C => (v.2 : ℕ)) h
    simp only [pv] at h2
    have := m.isLt
    omega

def val (x : Fin n → Bool) : Sg C → Bool
  | Sum.inl j => x j
  | Sum.inr g => C.prefixValues x C.size le_rfl g

theorem pv_coh (x : Fin n → Bool) (m m' : ℕ) (hm : m ≤ C.size) (hm' : m' ≤ C.size) (h : m ≤ m')
    (i : ℕ) (hi : i < m) :
    C.prefixValues x m hm ⟨i, hi⟩ = C.prefixValues x m' hm' ⟨i, lt_of_lt_of_le hi h⟩ := by
  induction m', h using Nat.le_induction with
  | base => rfl
  | succ m' hmm ih =>
    have h1 := ih (by omega)
    rw [h1]
    have hi' : i < m' := lt_of_lt_of_le hi hmm
    simp [B2Circuit.prefixValues, Fin.snoc, hi']

theorem pv_last (x : Fin n → Bool) (g : Fin C.size) (hk : g.val + 1 ≤ C.size) :
    C.prefixValues x (g.val + 1) hk ⟨g.val, Nat.lt_succ_self _⟩ =
      C.op g (Sum.elim x (C.prefixValues x g.val (Nat.le_of_succ_le hk)) (C.pred₁ g))
             (Sum.elim x (C.prefixValues x g.val (Nat.le_of_succ_le hk)) (C.pred₂ g)) := by
  simp [B2Circuit.prefixValues, Fin.snoc]

theorem val_elim (x : Fin n → Bool) (g : Fin C.size)
    (p : Fin n ⊕ Fin g.val) :
    Sum.elim x (C.prefixValues x g.val (le_of_lt g.isLt)) p =
      val C x (Sum.map id (fun k : Fin g.val => (⟨k.val, k.isLt.trans g.isLt⟩ : Fin C.size)) p) := by
  rcases p with j | k
  · rfl
  · simp only [Sum.elim_inr, Sum.map_inr, val]
    exact pv_coh C x g.val C.size _ le_rfl g.isLt.le k.val k.isLt

theorem val_step (x : Fin n → Bool) (g : Fin C.size) :
    val C x (Sum.inr g) = C.op g (val C x (srcOf C (g, 0))) (val C x (srcOf C (g, 1))) := by
  rw [srcOf_zero, srcOf_one, ← val_elim, ← val_elim]
  simp only [val]
  have := pv_coh C x (g.val + 1) C.size (by have := g.isLt; omega) le_rfl (by have := g.isLt; omega)
    g.val (Nat.lt_succ_self _)
  rw [show C.prefixValues x C.size le_rfl g = C.prefixValues x C.size le_rfl ⟨g.val, g.isLt⟩ from rfl, ← this]
  exact pv_last C x g _

def baseE (σ : Sg C) (h : 1 ≤ kk C σ) : Ed C :=
  if h2 : 2 ≤ kk C σ then ⟨σ, Sum.inr ⟨0, by omega⟩⟩ else ⟨σ, Sum.inl ⟨0, by omega⟩⟩

def v0 (σ : Sg C) : Vt C := ⟨σ, ⟨0, by omega⟩⟩

theorem gateV_eq_v0 (u : Sl C) : gateV C u = v0 C (Sum.inr u.1) :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [v0, gateV, pv])))

theorem baseE_fst (σ : Sg C) (h : 1 ≤ kk C σ) : (baseE C σ h).1 = σ := by
  unfold baseE; split_ifs <;> rfl

theorem baseE_mem (σ : Sg C) (h : 1 ≤ kk C σ) : v0 C σ ∈ ends C (baseE C σ h) := by
  unfold baseE
  split_ifs with h2
  · rw [v0, mem_ends_chain]
    exact ⟨rfl, Or.inl (by simp)⟩
  · rw [v0, mem_ends_tap]
    exact Or.inl ⟨rfl, by simp; omega⟩

theorem consFn_copy {σ : Sg C} {j : Fin (max 1 (kk C σ))} (hj : j.val ≠ 0) (a : Ed C → Bool) :
    consFn C ⟨σ, j⟩ a ↔ ∀ e e' : Ed C, (⟨σ, j⟩ : Vt C) ∈ ends C e → (⟨σ, j⟩ : Vt C) ∈ ends C e' → a e = a e' := by
  simp only [consFn, if_neg hj]

theorem chain_const (a : Ed C → Bool) (hs : ∀ v, consFn C v a) (σ : Sg C) :
    ∀ (m : ℕ) (hm : m < kk C σ - 1) (h0 : 0 < kk C σ - 1),
      a ⟨σ, Sum.inr ⟨m, hm⟩⟩ = a ⟨σ, Sum.inr ⟨0, h0⟩⟩ := by
  intro m
  induction m with
  | zero => intro hm h0; rfl
  | succ m ih =>
    intro hm h0
    have hw : m + 1 < max 1 (kk C σ) := by omega
    have := (consFn_copy C (σ := σ) (j := ⟨m + 1, hw⟩) (by simp) a).1 (hs ⟨σ, ⟨m + 1, hw⟩⟩)
      ⟨σ, Sum.inr ⟨m + 1, hm⟩⟩ ⟨σ, Sum.inr ⟨m, by omega⟩⟩
      (by rw [mem_ends_chain]; exact ⟨rfl, Or.inl (by simp; omega)⟩)
      (by rw [mem_ends_chain]; exact ⟨rfl, Or.inr (by simp; omega)⟩)
    rw [this]; exact ih (by omega) h0

theorem edge_eq_base (a : Ed C → Bool) (hs : ∀ v, consFn C v a) (σ : Sg C) (hk : 1 ≤ kk C σ)
    (e : Ed C) (he : e.1 = σ) : a e = a (baseE C σ hk) := by
  obtain ⟨σ₀, r⟩ := e
  simp only at he
  subst he
  rcases r with i | m
  · by_cases h2 : 2 ≤ kk C σ₀
    · -- tap with at least two uses
      have hb : baseE C σ₀ hk = ⟨σ₀, Sum.inr ⟨0, by omega⟩⟩ := by simp [baseE, h2]
      rw [hb]
      set j := min (i.val + 1) (kk C σ₀ - 1) with hj
      have hw : j < max 1 (kk C σ₀) := by omega
      have := (consFn_copy C (σ := σ₀) (j := ⟨j, hw⟩) (by simp [hj]; omega) a).1
        (hs ⟨σ₀, ⟨j, hw⟩⟩) ⟨σ₀, Sum.inl i⟩ ⟨σ₀, Sum.inr ⟨j - 1, by simp [hj]; omega⟩⟩
        (by rw [mem_ends_tap]; exact Or.inl ⟨rfl, by simp [hj]; omega⟩)
        (by rw [mem_ends_chain]; exact ⟨rfl, Or.inr (by simp [hj]; omega)⟩)
      rw [this]
      exact chain_const C a hs σ₀ (j - 1) (by simp [hj]; omega) (by omega)
    · have hk1 : kk C σ₀ = 1 := by omega
      have hb : baseE C σ₀ hk = ⟨σ₀, Sum.inl ⟨0, by omega⟩⟩ := by simp [baseE, h2]
      rw [hb]
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
      rw [hi]
  · have hb : baseE C σ₀ hk = ⟨σ₀, Sum.inr ⟨0, by have := m.isLt; omega⟩⟩ := by
      have := m.isLt
      unfold baseE
      rw [dif_pos (by omega)]
    rw [hb]
    exact chain_const C a hs σ₀ m.val m.isLt (by have := m.isLt; omega)

theorem inE_fst (g : Fin C.size) (i : Fin 2) : (inE C g i).1 = srcOf C (g, i) := rfl

theorem inE_eq (σ : Sg C) (w : {u : Sl C // srcOf C u = σ}) :
    (⟨σ, Sum.inl (eU C σ w)⟩ : Ed C) = inE C w.1.1 w.1.2 := by
  obtain ⟨u, hu⟩ := w
  subst hu
  rfl

theorem inE_mem (g : Fin C.size) (i : Fin 2) : v0 C (Sum.inr g) ∈ ends C (inE C g i) := by
  unfold inE
  rw [v0, mem_ends_tap]
  right
  refine ⟨?_, rfl⟩
  simp [useAt]

theorem kk_pos_edge (e : Ed C) : 1 ≤ kk C e.1 := by
  obtain ⟨σ, r⟩ := e
  rcases r with i | m
  · have := i.isLt; simp only; omega
  · have := m.isLt; simp only; omega

theorem kk_pos_of_ne (hC : C.NonDegenerate) (σ : Sg C) (h : σ ≠ Sum.inr (lastG C)) : 1 ≤ kk C σ := by
  have := (kk_zero_iff C hC σ).not.2 h
  omega

def veE (hC : C.NonDegenerate) (j : Fin n) : Ed C :=
  baseE C (Sum.inl j) (kk_pos_of_ne C hC _ (by simp))

theorem consFn_gate (g : Fin C.size) (a : Ed C → Bool) :
    consFn C (v0 C (Sum.inr g)) a ↔
      ((∀ e : Ed C, v0 C (Sum.inr g) ∈ ends C e → e.1 = Sum.inr g →
              a e = C.op g (a (inE C g 0)) (a (inE C g 1))) ∧
          (kk C (Sum.inr g) = 0 → C.op g (a (inE C g 0)) (a (inE C g 1)) = true)) := by
  simp [consFn, v0]

theorem consFn_var (j : Fin n) (a : Ed C → Bool) : consFn C (v0 C (Sum.inl j)) a := by
  simp [consFn, v0]

theorem gate_eq (a : Ed C → Bool) (hs : ∀ v, consFn C v a) (g : Fin C.size)
    (hk : 1 ≤ kk C (Sum.inr g)) :
    a (baseE C (Sum.inr g) hk) = C.op g (a (inE C g 0)) (a (inE C g 1)) :=
  ((consFn_gate C g a).1 (hs _)).1 _ (baseE_mem C _ hk) (baseE_fst C _ hk)

theorem key (hC : C.NonDegenerate) (x : Fin n → Bool) (a : Ed C → Bool)
    (hs : ∀ v, consFn C v a) (hx : ∀ j, a (veE C hC j) = x j) :
    ∀ e : Ed C, a e = val C x e.1 := by
  have hvar : ∀ (j : Fin n) (e : Ed C), e.1 = Sum.inl j → a e = x j := by
    intro j e he
    rw [edge_eq_base C a hs (Sum.inl j) (kk_pos_edge C e |> fun h => by rw [he] at h; exact h) e he]
    exact hx j
  have hgate : ∀ N : ℕ, ∀ g : Fin C.size, g.val < N → ∀ e : Ed C, e.1 = Sum.inr g →
      a e = val C x (Sum.inr g) := by
    intro N
    induction N with
    | zero => intro g hg; omega
    | succ N ih =>
      intro g hg e he
      have hk : 1 ≤ kk C (Sum.inr g) := by have := kk_pos_edge C e; rw [he] at this; exact this
      rw [edge_eq_base C a hs _ hk e he, gate_eq C a hs g hk, val_step]
      have hslot : ∀ i : Fin 2, a (inE C g i) = val C x (srcOf C (g, i)) := by
        intro i
        rcases hsrc : srcOf C (g, i) with j | h
        · exact hvar j _ (by rw [inE_fst, hsrc])
        · have hlt : h.val < g.val := srcOf_lt C hsrc
          exact ih h (by omega) _ (by rw [inE_fst, hsrc])
      rw [hslot 0, hslot 1]
  intro e
  rcases hs' : e.1 with j | g
  · rw [hvar j e hs']; rfl
  · exact hgate (g.val + 1) g (Nat.lt_succ_self _) e hs'

theorem fst_of_mem_copy {σ : Sg C} {j : Fin (max 1 (kk C σ))} (hj : j.val ≠ 0) {e : Ed C}
    (he : (⟨σ, j⟩ : Vt C) ∈ ends C e) : e.1 = σ := by
  obtain ⟨σ₀, r⟩ := e
  rcases r with i | m
  · rw [mem_ends_tap] at he
    rcases he with he | he
    · exact he.1
    · exact absurd he.2 hj
  · rw [mem_ends_chain] at he
    exact he.1

theorem v_eq_v0 {σ : Sg C} {j : Fin (max 1 (kk C σ))} (hj : j.val = 0) : (⟨σ, j⟩ : Vt C) = v0 C σ :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [v0, hj])))

theorem loc_dir (v : Vt C) (a a' : Ed C → Bool) (h : ∀ e, v ∈ ends C e → a e = a' e)
    (hv : consFn C v a) : consFn C v a' := by
  obtain ⟨σ, j⟩ := v
  by_cases hj : j.val = 0
  · rw [v_eq_v0 C hj] at hv h ⊢
    rcases σ with j' | g
    · exact consFn_var C j' a'
    · rw [consFn_gate] at hv ⊢
      have h0 := h _ (inE_mem C g 0)
      have h1 := h _ (inE_mem C g 1)
      refine ⟨fun e he hfst => ?_, fun hk => ?_⟩
      · rw [← h e he, ← h0, ← h1]; exact hv.1 e he hfst
      · rw [← h0, ← h1]; exact hv.2 hk
  · rw [consFn_copy C hj] at hv ⊢
    intro e e' he he'
    rw [← h e he, ← h e' he']
    exact hv e e' he he'

theorem loc (v : Vt C) (a a' : Ed C → Bool) (h : ∀ e, v ∈ ends C e → a e = a' e) :
    consFn C v a ↔ consFn C v a' :=
  ⟨loc_dir C v a a' h, loc_dir C v a' a (fun e he => (h e he).symm)⟩

theorem hex_thm (hC : C.NonDegenerate) (x : Fin n → Bool) :
    C.eval x = true ↔ ∃ a : Ed C → Bool, (∀ v, consFn C v a) ∧ ∀ j, a (veE C hC j) = x j := by
  have hev : C.eval x = val C x (Sum.inr (lastG C)) := rfl
  constructor
  · intro hx
    refine ⟨fun e => val C x e.1, ?_, ?_⟩
    · rintro ⟨σ, j⟩
      by_cases hj : j.val = 0
      · rw [v_eq_v0 C hj]
        rcases σ with j' | g
        · exact consFn_var C j' _
        · rw [consFn_gate]
          have hslot : ∀ i : Fin 2, val C x (inE C g i).1 = val C x (srcOf C (g, i)) :=
            fun i => rfl
          refine ⟨fun e _ hfst => ?_, fun hk => ?_⟩
          · show val C x e.1 = _
            rw [hfst, hslot 0, hslot 1, val_step]
          · have hg : g = lastG C := by simpa using (kk_zero_iff C hC _).1 hk
            rw [hslot 0, hslot 1, ← val_step, hg, ← hev]; exact hx
      · rw [consFn_copy C hj]
        intro e e' he he'
        show val C x e.1 = val C x e'.1
        rw [fst_of_mem_copy C hj he, fst_of_mem_copy C hj he']
    · intro j
      show val C x (veE C hC j).1 = x j
      unfold veE; rw [baseE_fst]; rfl
  · rintro ⟨a, hs, hx⟩
    have hk := key C hC x a hs hx
    have h2 := ((consFn_gate C (lastG C) a).1 (hs _)).2 ((kk_zero_iff C hC _).2 rfl)
    have hslot : ∀ i : Fin 2, a (inE C (lastG C) i) = val C x (srcOf C (lastG C, i)) :=
      fun i => hk _
    rw [hslot 0, hslot 1, ← val_step, ← hev] at h2
    exact h2

theorem huniq_thm (hC : C.NonDegenerate) (a a' : Ed C → Bool) (hs : ∀ v, consFn C v a)
    (hs' : ∀ v, consFn C v a') (h : ∀ j, a (veE C hC j) = a' (veE C hC j)) : a = a' := by
  have h1 := key C hC (fun j => a (veE C hC j)) a hs (fun j => rfl)
  have h2 := key C hC (fun j => a (veE C hC j)) a' hs' (fun j => (h j).symm)
  funext e; rw [h1, h2]

theorem ncard_inj {α β : Type} [Finite β] (s : Set α) (f : α → β) (hf : Set.InjOn f s) :
    s.ncard ≤ Nat.card β := by
  have := Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hf (Set.finite_univ)
  rwa [Set.ncard_univ] at this

theorem card4_flag (v : Vt C)
    (hall : ∀ a : Ed C → Bool, consFn C v a → ∀ e e', v ∈ ends C e → v ∈ ends C e' → a e = a e') :
    {a : Ed C → Bool | consFn C v a ∧ ∀ e, v ∉ ends C e → a e = false}.ncard ≤ 4 := by
  have h := ncard_inj {a : Ed C → Bool | consFn C v a ∧ ∀ e, v ∉ ends C e → a e = false}
    (fun a => decide (∃ e, v ∈ ends C e ∧ a e = true)) ?_
  · refine le_trans h ?_
    simp
  · rintro a ⟨ha1, ha2⟩ a' ⟨hb1, hb2⟩ hab
    funext e
    by_cases hv : v ∈ ends C e
    · have ka : a e = true ↔ (∃ e, v ∈ ends C e ∧ a e = true) :=
        ⟨fun h => ⟨e, hv, h⟩, fun ⟨e0, h0, h1⟩ => by rw [hall a ha1 e e0 hv h0]; exact h1⟩
      have kb : a' e = true ↔ (∃ e, v ∈ ends C e ∧ a' e = true) :=
        ⟨fun h => ⟨e, hv, h⟩, fun ⟨e0, h0, h1⟩ => by rw [hall a' hb1 e e0 hv h0]; exact h1⟩
      have hab' : (∃ e, v ∈ ends C e ∧ a e = true) ↔ (∃ e, v ∈ ends C e ∧ a' e = true) := by
        exact decide_eq_decide.1 hab
      exact Bool.eq_iff_iff.2 (ka.trans (hab'.trans kb.symm))
    · rw [ha2 e hv, hb2 e hv]

theorem inc_gate (g : Fin C.size) (e : Ed C) (he : v0 C (Sum.inr g) ∈ ends C e) :
    e.1 = Sum.inr g ∨ ∃ i, e = inE C g i := by
  obtain ⟨σ, r⟩ := e
  rcases r with i | m
  · rw [v0, mem_ends_tap] at he
    rcases he with he | he
    · left; exact he.1
    · right
      have hg : g = (useAt C σ i).1 := Sum.inr.inj he.1
      refine ⟨(useAt C σ i).2, ?_⟩
      have := inE_eq C σ ((eU C σ).symm i)
      rw [Equiv.apply_symm_apply] at this
      rw [this, hg]
      rfl
  · rw [v0, mem_ends_chain] at he
    left; exact he.1

theorem card4_gate (g : Fin C.size) :
    {a : Ed C → Bool | consFn C (v0 C (Sum.inr g)) a ∧
      ∀ e, v0 C (Sum.inr g) ∉ ends C e → a e = false}.ncard ≤ 4 := by
  have h := ncard_inj {a : Ed C → Bool | consFn C (v0 C (Sum.inr g)) a ∧
      ∀ e, v0 C (Sum.inr g) ∉ ends C e → a e = false}
    (fun a => (a (inE C g 0), a (inE C g 1))) ?_
  · refine le_trans h ?_
    simp
  · rintro a ⟨ha1, ha2⟩ a' ⟨hb1, hb2⟩ hab
    simp only [Prod.mk.injEq] at hab
    funext e
    by_cases hv : v0 C (Sum.inr g) ∈ ends C e
    · rcases inc_gate C g e hv with hfst | ⟨i, rfl⟩
      · rw [((consFn_gate C g a).1 ha1).1 e hv hfst, ((consFn_gate C g a').1 hb1).1 e hv hfst,
          hab.1, hab.2]
      · fin_cases i
        · exact hab.1
        · exact hab.2
    · rw [ha2 e hv, hb2 e hv]

theorem inc_var_unique (j : Fin n) (e e' : Ed C) (he : v0 C (Sum.inl j) ∈ ends C e)
    (he' : v0 C (Sum.inl j) ∈ ends C e') : e = e' := by
  obtain ⟨σ, r⟩ := e
  obtain ⟨σ', r'⟩ := e'
  have h1 : σ = Sum.inl j := by
    rcases r with i | m
    · rw [v0, mem_ends_tap] at he
      rcases he with he | he
      · exact he.1
      · exact absurd he.1 (by simp)
    · rw [v0, mem_ends_chain] at he; exact he.1
  have h2 : σ' = Sum.inl j := by
    rcases r' with i | m
    · rw [v0, mem_ends_tap] at he'
      rcases he' with he' | he'
      · exact he'.1
      · exact absurd he'.1 (by simp)
    · rw [v0, mem_ends_chain] at he'; exact he'.1
  subst h1; subst h2
  rcases r with i | m <;> rcases r' with i' | m'
  · rw [v0, mem_ends_tap] at he he'
    have hi := i.isLt; have hi' := i'.isLt
    rcases he with he | he
    swap; exact absurd he.1 (by simp)
    rcases he' with he' | he'
    swap; exact absurd he'.1 (by simp)
    have : i = i' := Fin.ext (by simp at he he'; omega)
    rw [this]
  · rw [v0, mem_ends_tap] at he
    rw [v0, mem_ends_chain] at he'
    have hi := i.isLt; have hm' := m'.isLt
    rcases he with he | he
    · simp at he he'; omega
    · exact absurd he.1 (by simp)
  · rw [v0, mem_ends_chain] at he
    rw [v0, mem_ends_tap] at he'
    have hi := i'.isLt; have hm := m.isLt
    rcases he' with he' | he'
    · simp at he he'; omega
    · exact absurd he'.1 (by simp)
  · rw [v0, mem_ends_chain] at he he'
    have hm := m.isLt; have hm' := m'.isLt
    have : m = m' := Fin.ext (by simp at he he'; omega)
    rw [this]

theorem card4_thm (v : Vt C) :
    {a : Ed C → Bool | consFn C v a ∧ ∀ e, v ∉ ends C e → a e = false}.ncard ≤ 4 := by
  obtain ⟨σ, j⟩ := v
  by_cases hj : j.val = 0
  · rw [v_eq_v0 C hj]
    rcases σ with j' | g
    · refine card4_flag C _ ?_
      intro a _ e e' he he'
      rw [inc_var_unique C j' e e' he he']
    · exact card4_gate C g
  · refine card4_flag C _ ?_
    intro a ha e e' he he'
    exact (consFn_copy C hj a).1 ha e e' he he'

theorem tap_det {σ σ' : Sg C} (i : Fin (kk C σ)) (i' : Fin (kk C σ'))
    (h : useAt C σ i = useAt C σ' i') : (⟨σ, Sum.inl i⟩ : Ed C) = ⟨σ', Sum.inl i'⟩ := by
  have h1 : σ = σ' := by rw [← srcOf_useAt C σ i, ← srcOf_useAt C σ' i', h]
  subst h1
  have : i = i' := (eU C σ).symm.injective (Subtype.ext h)
  rw [this]

def lbl (σ' : Sg C) (j : ℕ) : Ed C → ℕ
  | ⟨σ, Sum.inl i⟩ => if (σ = σ' ∧ min (i.val + 1) (max 1 (kk C σ') - 1) = j) then
      (if i.val + 1 = j then 1 else 2) else (useAt C σ i).2.val
  | ⟨σ, Sum.inr m⟩ => if m.val + 1 = j then 0 else 2

theorem subcubic_thm [DecidableEq (Vt C)] :
    IsSubcubic (⟨ends C⟩ : CombOpt.MatchingPolytope.Graph (Vt C) (Ed C)) := by
  intro v
  obtain ⟨σ', j⟩ := v
  show (Finset.univ.filter (fun e : Ed C => (⟨σ', j⟩ : Vt C) ∈ ends C e)).card ≤ 3
  have key := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun e : Ed C => (⟨σ', j⟩ : Vt C) ∈ ends C e))
    (t := Finset.range 3) (lbl C σ' j.val) ?_ ?_
  · simpa using key
  · rintro ⟨σ, r | m⟩ he
    · simp only [lbl]
      have := (useAt C σ r).2.isLt
      split_ifs <;> simp <;> omega
    · simp only [lbl]
      split_ifs <;> simp
  · -- injectivity
    have tc : ∀ (σ1 : Sg C) (i1 : Fin (kk C σ1)) (σ2 : Sg C) (m2 : Fin (kk C σ2 - 1)),
        (⟨σ', j⟩ : Vt C) ∈ ends C ⟨σ1, Sum.inl i1⟩ → (⟨σ', j⟩ : Vt C) ∈ ends C ⟨σ2, Sum.inr m2⟩ →
        lbl C σ' j.val ⟨σ1, Sum.inl i1⟩ = lbl C σ' j.val ⟨σ2, Sum.inr m2⟩ → False := by
      intro σ1 i1 σ2 m2 he1 he2 hl
      rw [mem_ends_tap] at he1
      rw [mem_ends_chain] at he2
      have hi1 := i1.isLt
      have hm2 := m2.isLt
      have hu := (useAt C σ1 i1).2.isLt
      obtain ⟨h2, he2⟩ := he2
      simp only [lbl] at hl
      by_cases hP : (σ1 = σ' ∧ min (i1.val + 1) (max 1 (kk C σ') - 1) = j.val)
      · rw [if_pos hP] at hl
        obtain ⟨h3, hm⟩ := hP
        subst h2; subst h3
        split_ifs at hl <;> omega
      · rw [if_neg hP] at hl
        rcases he1 with he1 | he1
        · exact hP he1
        · subst h2
          split_ifs at hl <;> omega
    intro e1 he1 e2 he2 hl
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he1 he2
    obtain ⟨σ1, r1⟩ := e1
    obtain ⟨σ2, r2⟩ := e2
    rcases r1 with i1 | m1 <;> rcases r2 with i2 | m2
    · -- tap / tap
      have hi1 := i1.isLt
      have hi2 := i2.isLt
      rw [mem_ends_tap] at he1 he2
      simp only [lbl] at hl
      by_cases hP1 : (σ1 = σ' ∧ min (i1.val + 1) (max 1 (kk C σ') - 1) = j.val) <;>
        by_cases hP2 : (σ2 = σ' ∧ min (i2.val + 1) (max 1 (kk C σ') - 1) = j.val)
      · obtain ⟨rfl, hm1⟩ := hP1
        obtain ⟨rfl, hm2⟩ := hP2
        simp only [true_and, if_true] at hl
        have : i1 = i2 := Fin.ext (by split_ifs at hl <;> omega)
        rw [this]
      · obtain ⟨rfl, hm1⟩ := hP1
        simp only [true_and, if_true, hP2, if_false] at hl
        rcases he2 with he2 | he2
        · exact absurd he2 hP2
        · have := (useAt C σ2 i2).2.isLt
          split_ifs at hl <;> omega
      · obtain ⟨rfl, hm2⟩ := hP2
        simp only [true_and, if_true, hP1, if_false] at hl
        rcases he1 with he1 | he1
        · exact absurd he1 hP1
        · have := (useAt C σ1 i1).2.isLt
          split_ifs at hl <;> omega
      · simp only [hP1, hP2, if_false] at hl
        rcases he1 with he1 | he1
        · exact absurd he1 hP1
        rcases he2 with he2 | he2
        · exact absurd he2 hP2
        apply tap_det
        have h1 : (useAt C σ1 i1).1 = (useAt C σ2 i2).1 := Sum.inr.inj (he1.1.symm.trans he2.1)
        exact Prod.ext h1 (Fin.ext hl)
    · exact (tc σ1 i1 σ2 m2 he1 he2 hl).elim
    · exact (tc σ2 i2 σ1 m1 he2 he1 hl.symm).elim
    · rw [mem_ends_chain] at he1 he2
      obtain ⟨rfl, he1⟩ := he1
      obtain ⟨rfl, he2⟩ := he2
      have := m1.isLt
      have := m2.isLt
      simp only [lbl] at hl
      have : m1 = m2 := Fin.ext (by split_ifs at hl <;> omega)
      rw [this]


theorem pv_zero (σ : Sg C) : pv C σ 0 = v0 C σ :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [v0, pv])))

theorem vertex_eq_pv (σ : Sg C) (j : Fin (max 1 (kk C σ))) : (⟨σ, j⟩ : Vt C) = pv C σ j.val :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (by have := j.isLt; simp [pv]; omega)))

theorem connected_thm (hC : C.NonDegenerate) :
    IsConnected (⟨ends C⟩ : CombOpt.MatchingPolytope.Graph (Vt C) (Ed C)) := by
  unfold IsConnected
  set H := SimpleGraph.fromRel (fun u v : Vt C => ∃ e : Ed C, (⟨ends C⟩ : CombOpt.MatchingPolytope.Graph (Vt C) (Ed C)).ends e = s(u, v)) with hH
  have reach_ends : ∀ (e : Ed C) (a b : Vt C), ends C e = s(a, b) → H.Reachable a b := by
    intro e a b h
    by_cases hab : a = b
    · rw [hab]
    · exact (SimpleGraph.fromRel_adj _ _ _ |>.2 ⟨hab, Or.inl ⟨e, h⟩⟩).reachable
  have R2 : ∀ (σ : Sg C) (j : ℕ), H.Reachable (pv C σ j) (pv C σ 0) := by
    intro σ j
    induction j with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hj : j < kk C σ - 1
      · exact (reach_ends ⟨σ, Sum.inr ⟨j, hj⟩⟩ (pv C σ j) (pv C σ (j + 1)) rfl).symm
      · have : pv C σ (j + 1) = pv C σ j :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [pv]; omega)))
        rw [this]
  have Rv : ∀ (σ : Sg C) (j : Fin (max 1 (kk C σ))), H.Reachable (⟨σ, j⟩ : Vt C) (v0 C σ) := by
    intro σ j
    rw [vertex_eq_pv, ← pv_zero]
    exact R2 σ _
  have R3 : ∀ u : Sl C, H.Reachable (v0 C (srcOf C u)) (v0 C (Sum.inr u.1)) := by
    intro u
    have hu : useAt C (srcOf C u) (eU C (srcOf C u) ⟨u, rfl⟩) = u := by simp [useAt]
    have h1 := reach_ends ⟨srcOf C u, Sum.inl (eU C (srcOf C u) ⟨u, rfl⟩)⟩ _ _ rfl
    simp only [hu] at h1
    rw [← gateV_eq_v0]
    have h2 := R2 (srcOf C u) (eU C (srcOf C u) ⟨u, rfl⟩).val.succ
    rw [pv_zero] at h2
    exact h2.symm.trans h1
  have R4 : ∀ (N : ℕ) (g : Fin C.size), C.size - g.val ≤ N →
      H.Reachable (v0 C (Sum.inr g)) (v0 C (Sum.inr (lastG C))) := by
    intro N
    induction N with
    | zero =>
      intro g hg
      have : g = lastG C := Fin.ext (by have := g.isLt; simp [lastG]; omega)
      rw [this]
    | succ N ih =>
      intro g hg
      by_cases hl : g = lastG C
      · rw [hl]
      · have hg1 : g.val + 1 < C.size := by
          have h2 : g.val ≠ C.size - 1 := fun h => hl (Fin.ext h)
          have := g.isLt
          omega
        obtain ⟨h, hgh, hh⟩ := C.single_sink g hg1
        have hu : ∃ u : Sl C, srcOf C u = Sum.inr g ∧ u.1 = h := by
          rcases hh with hh | hh
          · exact ⟨(h, 0), by rw [srcOf_zero, hh]; rfl, rfl⟩
          · exact ⟨(h, 1), by rw [srcOf_one, hh]; rfl, rfl⟩
        obtain ⟨u, hu1, hu2⟩ := hu
        have := R3 u
        rw [hu1, hu2] at this
        exact this.trans (ih h (by omega))
  have R5 : ∀ σ : Sg C, H.Reachable (v0 C σ) (v0 C (Sum.inr (lastG C))) := by
    rintro (j | g)
    · rcases used_of_isRead C (hC j) with h | h
      · simp at h
      · obtain ⟨u, hu⟩ := h
        have := R3 u
        rw [hu] at this
        exact this.trans (R4 _ u.1 le_rfl)
    · exact R4 _ g le_rfl
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v0 C (Sum.inr (lastG C)), ?_⟩
  rintro ⟨σ, j⟩
  exact ((Rv σ j).trans (R5 σ)).symm

theorem circuit_network {n : ℕ} (C : B2Circuit n) (hC : C.NonDegenerate) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (ends : E → Sym2 V) (cons : V → (E → Bool) → Prop) (vv : Fin n → V) (ve : Fin n → E),
      Fintype.card V = 2 * C.size + 1 ∧ Fintype.card E + n = 3 * C.size + 1 ∧
      (∀ e, ¬ (ends e).IsDiag) ∧ IsSubcubic (⟨ends⟩ : CombOpt.MatchingPolytope.Graph V E) ∧
      IsConnected (⟨ends⟩ : CombOpt.MatchingPolytope.Graph V E) ∧
      (∀ v a a', (∀ e, v ∈ ends e → a e = a' e) → (cons v a ↔ cons v a')) ∧
      (∀ v, {a : E → Bool | cons v a ∧ ∀ e, v ∉ ends e → a e = false}.ncard ≤ 4) ∧
      Function.Injective vv ∧ (∀ j, vv j ∈ ends (ve j)) ∧
      (∀ x, C.eval x = true ↔ ∃ a : E → Bool, (∀ v, cons v a) ∧ ∀ j, a (ve j) = x j) ∧
      (∀ a a' : E → Bool, (∀ v, cons v a) → (∀ v, cons v a') →
        (∀ j, a (ve j) = a' (ve j)) → a = a') := by
  classical
  refine ⟨Vt C, Ed C, inferInstance, inferInstance, inferInstance, inferInstance, ends C, consFn C,
    fun j => v0 C (Sum.inl j), veE C hC, card_Vt C hC, card_Ed C hC, loopless C, subcubic_thm C,
    connected_thm C hC, loc C, card4_thm C, ?_, ?_, hex_thm C hC, huniq_thm C hC⟩
  · intro j j' h
    have := congrArg Sigma.fst h
    exact Sum.inl.inj this
  · intro j
    exact baseE_mem C _ _

end Circ

theorem transport {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {N M : ℕ} (eV : V ≃ Fin N) (eE : E ≃ Fin M) :
    ((∀ e, ¬ (ends e).IsDiag) →
      (⟨fun e => Sym2.map eV (ends (eE.symm e))⟩ : CombOpt.MatchingPolytope.Graph (Fin N) (Fin M)).IsLoopless) ∧
    (IsSubcubic (⟨ends⟩ : CombOpt.MatchingPolytope.Graph V E) →
      IsSubcubic (⟨fun e => Sym2.map eV (ends (eE.symm e))⟩ : CombOpt.MatchingPolytope.Graph (Fin N) (Fin M))) ∧
    (IsConnected (⟨ends⟩ : CombOpt.MatchingPolytope.Graph V E) →
      IsConnected (⟨fun e => Sym2.map eV (ends (eE.symm e))⟩ : CombOpt.MatchingPolytope.Graph (Fin N) (Fin M))) ∧
    (∀ (π : Equiv.Perm (Fin N)) (i : ℕ),
      cutSize (edgeMultiset (⟨fun e => Sym2.map eV (ends (eE.symm e))⟩ :
        CombOpt.MatchingPolytope.Graph (Fin N) (Fin M))) π i
        = (cutSet ends (fun v => (eV.trans π.symm v).val) i).card) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h e
    show ¬ (Sym2.map eV (ends (eE.symm e))).IsDiag
    rw [Sym2.isDiag_map eV.injective]
    exact h _
  · intro h v
    have key : ∀ e : Fin M, v ∈ Sym2.map eV (ends (eE.symm e)) ↔ eV.symm v ∈ ends (eE.symm e) := by
      intro e
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact ⟨_, h, by simp⟩
    have := h (eV.symm v)
    refine le_trans (le_of_eq ?_) this
    refine Finset.card_nbij' (fun e => eE.symm e) (fun e => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rwa [key] at he
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [key]; simpa using he
    · intro e _; simp
    · intro e _; simp
  · intro h
    unfold IsConnected at h ⊢
    let H := SimpleGraph.fromRel (fun u v : V => ∃ e : E, ends e = s(u, v))
    let H' := SimpleGraph.fromRel (fun u v : Fin N =>
      ∃ e : Fin M, Sym2.map eV (ends (eE.symm e)) = s(u, v))
    let φ : H ≃g H' := ⟨eV, by
      intro u v
      simp only [H, H', SimpleGraph.fromRel_adj]
      have key : ∀ u v : V, (∃ e : Fin M, Sym2.map eV (ends (eE.symm e)) = s(eV u, eV v)) ↔
          ∃ e : E, ends e = s(u, v) := by
        intro u v
        constructor
        · rintro ⟨e, he⟩
          refine ⟨eE.symm e, ?_⟩
          have : Sym2.map eV (ends (eE.symm e)) = Sym2.map eV s(u, v) := by simpa using he
          exact Sym2.map.injective eV.injective this
        · rintro ⟨e, he⟩
          exact ⟨eE e, by simp [he]⟩
      rw [key u v, key v u]
      simp [eV.injective.eq_iff]⟩
    exact (SimpleGraph.Iso.connected_iff φ).1 h
  · intro π i
    unfold cutSize edgeMultiset cutSet
    rw [Multiset.countP_map]
    have key : ∀ (z : Sym2 V), Sym2.lift ⟨fun a b : Fin N => xor (decide ((π.symm a).val < i))
        (decide ((π.symm b).val < i)), fun _ _ => Bool.xor_comm _ _⟩ (Sym2.map eV z)
        = Sym2.lift ⟨fun a b : V => xor (decide ((eV.trans π.symm a).val < i))
        (decide ((eV.trans π.symm b).val < i)), fun _ _ => Bool.xor_comm _ _⟩ z := by
      intro z
      induction z using Sym2.ind
      simp
      rfl
    show (Finset.univ.filter _).card = _
    refine Finset.card_nbij' (fun e => eE.symm e) (fun e => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      have := key (ends (eE.symm e))
      simpa [this] using he
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      have := key (ends e)
      simpa [this] using he
    · intro e _; simp
    · intro e _; simp

theorem main_arith (α : ℝ) (hα : 0 < α) (hcw : CubicCutwidthAtMost α) (c : ℝ)
    (hc : c < 1 + 1 / α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C₀ : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ C : B2Circuit n, C.NonDegenerate →
      (C.size : ℝ) ≤ c * n →
        ∃ R : ROBP n, R.Computes C.eval ∧ R.Unambiguous ∧ R.len ≤ 2 * C.size + 1 ∧
          (R.width : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * n) ∧
          (R.numEdges : ℝ) ≤ C₀ * n * (2 : ℝ) ^ ((1 - δ) * n) := by
  classical
  set c' := max c 1 with hc'def
  have hc'1 : (1:ℝ) ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  have hinv : 0 < 1/α := by positivity
  have hc' : c' < 1 + 1/α := max_lt hc (by linarith)
  have hα' : α * (c' - 1) < 1 := by
    have h1 : c' - 1 < 1/α := by linarith
    calc α * (c' - 1) < α * (1/α) := mul_lt_mul_of_pos_left h1 hα
      _ = 1 := by field_simp
  set η := 1 - α * (c' - 1) with hη
  have hηpos : 0 < η := by linarith
  have hc'pos : 0 < c' := by linarith
  set β := α + η / (2 * c') with hβ
  have hβα : α < β := by have : 0 < η/(2*c') := by positivity
                         linarith
  have hβ0 : 0 ≤ β := by linarith
  have hβc : β * (c' - 1) ≤ 1 - η / 2 := by
    have : η/(2*c') * (c'-1) ≤ η/2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc β*(c'-1) = α*(c'-1) + η/(2*c')*(c'-1) := by rw [hβ]; ring
      _ ≤ _ := by linarith
  obtain ⟨r, hr, hG⟩ := hcw β hβα
  set ε := η / (8 * c') with hε
  have hεpos : 0 < ε := by positivity
  have hev := hr.def hεpos
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  set R0 : ℝ := ∑ k ∈ Finset.range K, |r k| with hR0
  have hR0nn : 0 ≤ R0 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hrb : ∀ m : ℕ, r m ≤ R0 + ε * m := by
    intro m
    by_cases hm : m < K
    · have h1 : |r m| ≤ R0 := Finset.single_le_sum (f := fun k => |r k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm)
      have h2 := le_abs_self (r m)
      have h3 : 0 ≤ ε * m := by positivity
      linarith
    · have h1 := hK m (not_lt.1 hm)
      have hm0 : |(m:ℝ)| = m := abs_of_nonneg (Nat.cast_nonneg m)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hm0] at h1
      have h2 := le_abs_self (r m)
      linarith
  refine ⟨η/8, by positivity, 4*(2*c'+1), ⌈8*(R0+ε)/η⌉₊ + 1, ?_⟩
  intro n hn C hC hs
  have hn1 : 1 ≤ n := by omega
  have hnR : 8*(R0+ε)/η ≤ n :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈8*(R0+ε)/η⌉₊ ≤ n))
  have hRε : R0 + ε ≤ η/8 * n := by
    rw [div_le_iff₀ hηpos] at hnR
    nlinarith
  have hn1r : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hs1 : 1 ≤ C.size := C.size_pos
  have hsc : (C.size:ℝ) ≤ c' * n := hs.trans (mul_le_mul_of_nonneg_right hcc' (Nat.cast_nonneg n))
  obtain ⟨V, E, fV, dV, fE, dE, ends, cons, vv, ve, hV, hE, hloop, hsub, hconn, hloc, hcard,
    hvv, hve, hex, huniq⟩ := circuit_network C hC
  have hnle : n ≤ 3 * C.size + 1 := by omega
  have hEM : Fintype.card E = 3 * C.size + 1 - n := by omega
  let eV : V ≃ Fin (2 * C.size + 1) := Fintype.equivFinOfCardEq hV
  let eE : E ≃ Fin (3 * C.size + 1 - n) := Fintype.equivFinOfCardEq hEM
  obtain ⟨t1, t2, t3, t4⟩ := transport ends eV eE
  obtain ⟨π, hπ⟩ := hG (2 * C.size + 1) (3 * C.size + 1 - n) _ (t3 hconn) (t1 hloop) (t2 hsub)
  have hMr : ((3 * C.size + 1 - n : ℕ) : ℝ) = 3 * C.size + 1 - n := by
    rw [Nat.cast_sub hnle]; push_cast; ring
  have hB : β * (((3 * C.size + 1 - n : ℕ) : ℝ) - ((2 * C.size + 1 : ℕ) : ℝ))
      + r (2 * C.size + 1) ≤ (1 - η/8) * n := by
    have h1 := hrb (2 * C.size + 1)
    rw [hMr]; push_cast at h1 ⊢
    have h2 : β * ((C.size:ℝ) - n) ≤ β * (c' * n - n) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    have h3 : ε * (2 * (C.size:ℝ) + 1) ≤ ε * (2 * (c' * n) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hεpos.le
    have h4 : ε * (2 * (c' * n) + 1) = η / 4 * n + ε := by
      rw [hε]; field_simp; ring
    have h5 : β * (c' * n - n) = β * (c' - 1) * n := by ring
    have h6 : β * (c' - 1) * n ≤ (1 - η/2) * n := mul_le_mul_of_nonneg_right hβc (by linarith)
    nlinarith
  set B : ℝ := β * (((3 * C.size + 1 - n : ℕ) : ℝ) - ((2 * C.size + 1 : ℕ) : ℝ))
      + r (2 * C.size + 1) with hBdef
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hπ 0 (Nat.zero_le _))
  have hw : ∀ i ≤ 2 * C.size + 1,
      (cutSet ends (fun v => (eV.trans π.symm v).val) i).card ≤ ⌊B⌋₊ := by
    intro i hi
    rw [← t4 π i]
    exact Nat.le_floor (hπ i hi)
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := compile ends hloop cons hloc hcard vv hvv ve hve
    (eV.trans π.symm) C.eval hex huniq ⌊B⌋₊ hw
  have hwB : ((⌊B⌋₊ : ℕ) : ℝ) ≤ (1 - η/8) * n := le_trans (Nat.floor_le hB0) hB
  have hpow : (2:ℝ) ^ (⌊B⌋₊) ≤ (2:ℝ) ^ ((1 - η/8) * n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hwB
  refine ⟨R, h1, h2, by omega, ?_, ?_⟩
  · calc (R.width : ℝ) ≤ ((2 ^ ⌊B⌋₊ : ℕ) : ℝ) := by exact_mod_cast h4
      _ = (2:ℝ) ^ (⌊B⌋₊) := by push_cast; rfl
      _ ≤ _ := hpow
  · have h5' : (R.numEdges : ℝ) ≤ 4 * ((2 * C.size + 1 : ℕ) : ℝ) * (2:ℝ) ^ (⌊B⌋₊) := by
      exact_mod_cast h5
    have h7 : 4 * ((2 * C.size + 1 : ℕ) : ℝ) ≤ 4 * (2 * c' + 1) * n := by
      push_cast; nlinarith
    calc (R.numEdges : ℝ) ≤ 4 * ((2 * C.size + 1 : ℕ) : ℝ) * (2:ℝ) ^ (⌊B⌋₊) := h5'
      _ ≤ 4 * (2 * c' + 1) * n * (2:ℝ) ^ (⌊B⌋₊) :=
          mul_le_mul_of_nonneg_right h7 (by positivity)
      _ ≤ 4 * (2 * c' + 1) * n * (2:ℝ) ^ ((1 - η/8) * n) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

end Dev51

/-- **Lemma 3.1 (Circuit Decomposition Lemma, Full Formal Statement)** (McGuire–Schlesinger–Williams, *Explicit functions requiring larger than 4.5n size circuits*, STOC 2027 submission manuscript (sha256 ed87148f…cfa3), Lemma 3.1, p.8):
suppose the cubic cutwidth constant is at most `α`, and let `c < 1 + 1/α`. Then there is a `δ > 0`
such that, for all sufficiently large `n`, every non-degenerate B₂-circuit with `s ≤ cn` gates on `n`
input variables has an equivalent unambiguous read-once program with at most `2s + 1` transition
layers and width at most `2^((1−δ)n)`; consequently this program has `O(n 2^((1−δ)n))` edges.

**Formalization Note** `0 < α` (the paper writes `1/α`; the constant is positive). "Equivalent"
is: the program computes the circuit's function. The `O(·)` is an explicit constant `C₀`, chosen
with `δ` before `n`. -/
theorem chk_lemma_3_1 (α : ℝ) (hα : 0 < α) (hcw : CubicCutwidthAtMost α) (c : ℝ)
    (hc : c < 1 + 1 / α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C₀ : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ C : B2Circuit n, C.NonDegenerate →
      (C.size : ℝ) ≤ c * n →
        ∃ R : ROBP n, R.Computes C.eval ∧ R.Unambiguous ∧ R.len ≤ 2 * C.size + 1 ∧
          (R.width : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * n) ∧
          (R.numEdges : ℝ) ≤ C₀ * n * (2 : ℝ) ^ ((1 - δ) * n) := by
  exact Dev51.main_arith α hα hcw c hc


end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_lemma_3_1 := @CutwidthCircuitLB.chk_lemma_3_1
