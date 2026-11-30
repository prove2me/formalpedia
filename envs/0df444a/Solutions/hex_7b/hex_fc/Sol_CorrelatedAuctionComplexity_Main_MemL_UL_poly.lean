-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.UL_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:09.81199+00:00
-- url     : https://prove2.me/submissions/4d0bddf2-5a10-48b2-970c-690370a389cb

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.MemL.ULP
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev eU : ℕ ↪ List Bool := Turing.MultiTapeTM.encUnary
theorem u2b {α : Type} {e : α ↪ List Bool} {f : α → ℕ} (hf : ComputableInPolyTime f e eU) :
    ComputableInPolyTime f e encNat :=
  (ComputableInPolyTime.unary_to_binary).comp (f := fun n : ℕ => n) hf
theorem intDecode_poly : ComputableTidilyInPolyTime intDecode encNat encIntBin := by
  unfold intDecode
  have hid : ComputableTidilyInPolyTime (fun z : ℕ => z) encNat encNat := .id'
  have h2c : ComputableTidilyInPolyTime (fun _ : ℕ => (2 : ℕ)) encNat encNat := .const _
  have h0c : ComputableTidilyInPolyTime (fun _ : ℕ => (0 : ℕ)) encNat encNat := .const _
  have hdiv : ComputableTidilyInPolyTime (fun z : ℕ => z / 2) encNat encNat :=
    ComputableTidilyInPolyTime.binary_div' hid h2c
  have hmod : ComputableTidilyInPolyTime (fun z : ℕ => decide (z % 2 = 0)) encNat encBool :=
    ComputableTidilyInPolyTime.decide_eq' (ComputableTidilyInPolyTime.binary_mod' hid h2c) h0c
  have hc : ComputableTidilyInPolyTime (fun z : ℕ => ((z / 2 : ℕ) : ℤ)) encNat encIntBin :=
    ComputableTidilyInPolyTime.intBin_natCast.comp hdiv
  exact ComputableTidilyInPolyTime.ite_decide hmod hc
    (ComputableTidilyInPolyTime.intBin_neg.comp hc)
theorem ratAt_polyT : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair (encList encNat) encUnary) encRat := by
  unfold ratAt
  have ha : ComputableInPolyTime (fun p : List ℕ × ℕ => intDecode (p.1.getD p.2 0))
      (encPair (encList encNat) encUnary) encIntBin := by
    have := intDecode_poly
    exact .of_tidy (by fun_prop)
  have hidx : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.2 + 1)
      (encPair (encList encNat) encUnary) encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp
      ((ComputableTidilyInPolyTime.snd _ _).prod (ComputableTidilyInPolyTime.const 1))
  have hg : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0)
      (encPair (encList encNat) encUnary) encNat :=
    (ComputableTidilyInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((ComputableTidilyInPolyTime.fst _ _).prod hidx)
  have hb : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0 + 1)
      (encPair (encList encNat) encUnary) encNat :=
    .of_tidy (ComputableTidilyInPolyTime.binary_add' hg (ComputableTidilyInPolyTime.const 1))
  exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_intCast' ha)
    (ComputableInPolyTime.rat_natCast' hb)).tidy
theorem ratAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair (encList encNat) encUnary) encRat := .of_tidy ratAt_polyT
theorem getD_min {α : Type} (l : List α) (j : ℕ) (d : α) :
    l.getD j d = l.getD (min l.length j) d := by
  rcases le_total j l.length with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h, List.getD_eq_default _ _ h, List.getD_eq_default _ _ le_rfl]
theorem ratAt_min (ns : List ℕ) (j : ℕ) : ratAt ns j = ratAt ns (min ns.length j) := by
  unfold ratAt
  rcases le_total j ns.length with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h, List.getD_eq_default _ _ h, List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ (by omega)]
theorem length_unary {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn eU := by
  fun_prop
theorem getDB {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {j : γ → ℕ} (hl : ComputableInPolyTime l encIn (encList encA))
    (hj : ComputableInPolyTime j encIn encNat) (d : α) :
    ComputableInPolyTime (fun x => (l x).getD (j x) d) encIn encA := by
  have hm : ComputableInPolyTime (fun x => min (l x).length (j x)) encIn eU :=
    ComputableInPolyTime.binary_min_unary' (length_unary hl) hj
  have h := ComputableInPolyTime.listGetDWithInput hl hm d
  have he : (fun x => (l x).getD (j x) d) = (fun x => (l x).getD (min (l x).length (j x)) d) := by
    funext x; exact getD_min _ _ _
  rw [he]; exact h
theorem ratAtB {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {j : γ → ℕ} (hl : ComputableInPolyTime l encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => ratAt (l x) (j x)) encIn encRat := by
  have hm : ComputableInPolyTime (fun x => min (l x).length (j x)) encIn eU :=
    ComputableInPolyTime.binary_min_unary' (length_unary hl) hj
  have h := ratAt_poly.comp (f := fun p : List ℕ × ℕ => ratAt p.1 p.2) (hl.prod hm)
  have he : (fun x => ratAt (l x) (j x)) = (fun p : List ℕ × ℕ => ratAt p.1 p.2) ∘
      (fun x => (l x, min (l x).length (j x))) := by
    funext x; exact ratAt_min _ _
  rw [he]; exact h
theorem ratAtU {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {j : γ → ℕ} (hl : ComputableInPolyTime l encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn eU) :
    ComputableInPolyTime (fun x => ratAt (l x) (j x)) encIn encRat := by
  have h := ratAt_poly.comp (f := fun p : List ℕ × ℕ => ratAt p.1 p.2) (hl.prod hj)
  rw [Function.comp_def] at h
  exact h
theorem badd {γ : Type} {e : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => f x + g x) e encNat :=
  .of_tidy (ComputableTidilyInPolyTime.binary_add' hf.tidy hg.tidy)
theorem bmul {γ : Type} {e : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => f x * g x) e encNat :=
  .of_tidy (ComputableTidilyInPolyTime.binary_mul' hf.tidy hg.tidy)
theorem nOf_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) :
    ComputableInPolyTime (fun x => nOf (l x)) e eU := by
  have h0 : ComputableInPolyTime (fun x => (l x).getD 0 0) e encNat :=
    ComputableInPolyTime.listGetDWithInput hl (by fun_prop) 0
  have h := ComputableInPolyTime.binary_min_unary' (length_unary hl) h0
  have he : (fun x => nOf (l x)) = (fun x => min (l x).length ((l x).getD 0 0)) := by
    funext x; unfold nOf; exact min_comm _ _
  rw [he]; exact h
theorem kOf_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) :
    ComputableInPolyTime (fun x => kOf (l x)) e eU := by
  have h0 : ComputableInPolyTime (fun x => (l x).getD 1 0) e encNat :=
    ComputableInPolyTime.listGetDWithInput hl (by fun_prop) 0
  have h := ComputableInPolyTime.binary_min_unary' (length_unary hl) h0
  have he : (fun x => kOf (l x)) = (fun x => min (l x).length ((l x).getD 1 0)) := by
    funext x; unfold kOf; exact min_comm _ _
  rw [he]; exact h
theorem mOf_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) :
    ComputableInPolyTime (fun x => mOf (l x)) e eU := by
  have h0 : ComputableInPolyTime (fun x => (l x).getD 2 0) e encNat :=
    ComputableInPolyTime.listGetDWithInput hl (by fun_prop) 0
  have h := ComputableInPolyTime.binary_min_unary' (length_unary hl) h0
  have he : (fun x => mOf (l x)) = (fun x => min (l x).length ((l x).getD 2 0)) := by
    funext x; unfold mOf; exact min_comm _ _
  rw [he]; exact h
theorem nOf_poly : ComputableInPolyTime nOf (encList encNat) eU :=
  nOf_poly' (l := fun l => l) (by fun_prop)
theorem kOf_poly : ComputableInPolyTime kOf (encList encNat) eU :=
  kOf_poly' (l := fun l => l) (by fun_prop)
theorem mOf_poly : ComputableInPolyTime mOf (encList encNat) eU :=
  mOf_poly' (l := fun l => l) (by fun_prop)
theorem bidAt_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ} {a : γ → ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) (ha : ComputableInPolyTime a e eU) :
    ComputableInPolyTime (fun x => bidAt (l x) (a x)) e encRat := by
  unfold bidAt
  exact ratAtU hl (by fun_prop)
theorem bidAtB_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ} {a : γ → ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) (ha : ComputableInPolyTime a e encNat) :
    ComputableInPolyTime (fun x => bidAt (l x) (a x)) e encRat := by
  unfold bidAt
  have h3 : ComputableInPolyTime (fun _ : γ => (3 : ℕ)) e encNat := .const _
  have h2 : ComputableInPolyTime (fun _ : γ => (2 : ℕ)) e encNat := .const _
  exact ratAtB hl (badd h3 (bmul h2 ha))
theorem valAt_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ} {d i : γ → ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) (hd : ComputableInPolyTime d e eU)
    (hi : ComputableInPolyTime i e encNat) :
    ComputableInPolyTime (fun x => valAt (l x) (d x) (i x)) e encRat := by
  unfold valAt
  have h3 : ComputableInPolyTime (fun _ : γ => (3 : ℕ)) e encNat := .const _
  have h2 : ComputableInPolyTime (fun _ : γ => (2 : ℕ)) e encNat := .const _
  have hk := u2b (kOf_poly' hl)
  have hn := u2b (nOf_poly' hl)
  have hd' := u2b hd
  exact ratAtB hl (badd
    (badd (badd h3
      (bmul h2 hk))
      (bmul hd' (badd
        (bmul h2 hn) h2)))
    (bmul h2 hi))
theorem massAt_poly' {γ : Type} {e : γ ↪ List Bool} {l : γ → List ℕ} {d : γ → ℕ}
    (hl : ComputableInPolyTime l e (encList encNat)) (hd : ComputableInPolyTime d e eU) :
    ComputableInPolyTime (fun x => massAt (l x) (d x)) e encRat := by
  unfold massAt
  have hk := kOf_poly' hl
  have hn := nOf_poly' hl
  exact ratAtU hl (by fun_prop)
theorem bidAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => bidAt p.1 p.2)
    (encPair (encList encNat) encNat) encRat := bidAtB_poly' (by fun_prop) (by fun_prop)
theorem valAt_poly : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => valAt p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encNat) eU) encNat) encRat :=
  valAt_poly' (by fun_prop) (by fun_prop) (by fun_prop)
theorem massAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => massAt p.1 p.2)
    (encPair (encList encNat) eU) encRat := massAt_poly' (by fun_prop) (by fun_prop)
attribute [fun_prop] nOf_poly' kOf_poly' mOf_poly' bidAt_poly' massAt_poly'
abbrev eCl : List (ℕ × ℚ) ↪ List Bool := encList (encPair encNat encRat)
abbrev eS : List ℚ ↪ List Bool := encList encRat
theorem beq_inst : (instBEqProd : BEq (ℕ × ℚ)) = instBEqOfDecidableEq :=
  lawful_beq_subsingleton _ _
theorem idxOf_inst :
    (fun l : List (ℕ × ℚ) => fun a : ℕ × ℚ => @List.idxOf _ instBEqOfDecidableEq a l) =
    (fun l : List (ℕ × ℚ) => fun a : ℕ × ℚ => @List.idxOf _ instBEqProd a l) := by
  rw [beq_inst]
abbrev eLt := encPair (encPair (encPair (encPair (encPair (encList encNat) eCl) eS) eU) encRat) encRat
theorem ltPair_poly : ComputableInPolyTime
    (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ =>
      ltPair p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) eLt (encPair encRat encRat) := by
  unfold ltPair
  have hidx : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        q.1.1.1.1.1.2.idxOf (q.1.1.1.2, q.1.1.2)) (encPair eLt eU) eU := by
    have hj : ComputableInPolyTime
        (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ => q.1.1.1.2)
        (encPair eLt eU) encNat := u2b (by fun_prop)
    have hw : ComputableInPolyTime
        (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ => q.1.1.2)
        (encPair eLt eU) encRat := by fun_prop
    have hc : ComputableInPolyTime
        (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ => q.1.1.1.1.1.2)
        (encPair eLt eU) eCl := by fun_prop
    have h := ComputableInPolyTime.idxOfWithInput hc (hj.prod hw)
    rw [← beq_inst] at h
    exact h
  have hk : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        kOf q.1.1.1.1.1.1) (encPair eLt eU) eU := by fun_prop
  have hlt : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        decide (bidAt q.1.1.1.1.1.1 q.2 < q.1.2)) (encPair eLt eU) encBool :=
    ComputableInPolyTime.rat_lt' (by fun_prop) (by fun_prop)
  have heq : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        decide (bidAt q.1.1.1.1.1.1 q.2 = q.1.2)) (encPair eLt eU) encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  have hg : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        q.1.1.1.1.2.getD (q.1.1.1.1.1.2.idxOf (q.1.1.1.2, q.1.1.2) * kOf q.1.1.1.1.1.1 + q.2) 0)
      (encPair eLt eU) encRat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  fun_prop
theorem ltPair_poly' {γ : Type} {e : γ ↪ List Bool} {ns : γ → List ℕ} {cl : γ → List (ℕ × ℚ)}
    {σ : γ → List ℚ} {j : γ → ℕ} {w b : γ → ℚ}
    (hns : ComputableInPolyTime ns e (encList encNat)) (hcl : ComputableInPolyTime cl e eCl)
    (hσ : ComputableInPolyTime σ e eS) (hj : ComputableInPolyTime j e eU)
    (hw : ComputableInPolyTime w e encRat) (hb : ComputableInPolyTime b e encRat) :
    ComputableInPolyTime (fun x => ltPair (ns x) (cl x) (σ x) (j x) (w x) (b x)) e
      (encPair encRat encRat) := by
  have h := ltPair_poly.comp (f := fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ =>
      ltPair p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (g := fun x => (((((ns x, cl x), σ x), j x), w x), b x))
    (((((hns.prod hcl).prod hσ).prod hj).prod hw).prod hb)
  rw [Function.comp_def] at h
  exact h
attribute [local irreducible] ltPair
theorem capQ_poly' {γ : Type} {e : γ ↪ List Bool} {S : γ → ℕ} {q : γ → ℚ}
    (hS : ComputableInPolyTime S e eU) (hq : ComputableInPolyTime q e encRat) :
    ComputableInPolyTime (fun x => capQ (S x) (q x)) e encRat := by
  unfold capQ
  have hn : ComputableInPolyTime (fun x => (q x).num.natAbs) e encNat :=
    .of_tidy (ComputableTidilyInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.rat_num' hq).tidy)
  have hsn : ComputableInPolyTime (fun x => (q x).num.natAbs.size) e eU :=
    ComputableInPolyTime.binary_size.comp (f := Nat.size) hn
  have hsd : ComputableInPolyTime (fun x => (q x).den.size) e eU :=
    ComputableInPolyTime.binary_size.comp (f := Nat.size) (ComputableInPolyTime.rat_den' hq)
  have hc : ComputableInPolyTime
      (fun x => decide ((q x).num.natAbs.size ≤ S x ∧ (q x).den.size ≤ S x)) e encBool := by
    simp only [Bool.decide_and]
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_le' hsn hS)
      (ComputableInPolyTime.unary_le' hsd hS)
  exact ComputableInPolyTime.ite_decide hc hq (.const _)
abbrev ePQ : ℚ × ℚ ↪ List Bool := encPair encRat encRat
abbrev eStep := encPair (encPair (encPair eU eU) eS) ePQ
theorem tieStepC_poly : ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × List ℚ) × (ℚ × ℚ) => tieStepC p.1.1.1 p.1.1.2 p.1.2 p.2) eStep eS := by
  unfold tieStepC
  have hz : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℚ) × (ℚ × ℚ)) × ℕ => decide (q.2 = 0))
      (encPair eStep eU) encBool := ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  have hg1 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℚ) × (ℚ × ℚ)) × ℕ =>
      q.1.1.2.getD q.2 0) (encPair eStep eU) encRat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hg2 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℚ) × (ℚ × ℚ)) × ℕ =>
      q.1.1.2.getD (q.2 - 1) 0) (encPair eStep eU) encRat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hite : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℚ) × (ℚ × ℚ)) × ℕ =>
      if q.2 = 0 then (0 : ℚ) else q.1.1.2.getD (q.2 - 1) 0) (encPair eStep eU) encRat :=
    ComputableInPolyTime.ite_decide hz (.const _) hg2
  have hv : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℚ) × (ℚ × ℚ)) × ℕ =>
      q.1.2.1 * q.1.1.2.getD q.2 0 + q.1.2.2 * (if q.2 = 0 then (0 : ℚ) else q.1.1.2.getD (q.2 - 1) 0))
      (encPair eStep eU) encRat :=
    ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' (by fun_prop) hg1)
      (ComputableInPolyTime.rat_mul' (by fun_prop) hite)
  have hcap : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℚ) × (ℚ × ℚ)) × ℕ =>
      capQ q.1.1.1.1 (q.1.2.1 * q.1.1.2.getD q.2 0 +
        q.1.2.2 * (if q.2 = 0 then (0 : ℚ) else q.1.1.2.getD (q.2 - 1) 0)))
      (encPair eStep eU) encRat := capQ_poly' (by fun_prop) hv
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℚ) × (ℚ × ℚ) => List.range (p.1.1.2 + 1))
      eStep (encList eU) := by fun_prop
  exact ComputableInPolyTime.mapWithInput hr hcap
theorem encNat_bits' (n : ℕ) : Encoding.encNat n = n.bits := rfl
theorem encRat_length (q : ℚ) :
    (encRat q).length = 2 * (q.num.natAbs.size + 1) + 1 + q.den.size := by
  simp only [Encoding.encRat, Encoding.encInt, Encoding.encPair, encNat_bits', Encoding.frame,
    Function.Embedding.coeFn_mk, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, Nat.size_eq_bits_len]
  ring
theorem encRat_capQ (S : ℕ) (x : ℚ) : (encRat (capQ S x)).length ≤ 3 * S + 4 := by
  unfold capQ
  split_ifs with h
  · rw [encRat_length]; omega
  · rw [encRat_length]; simp
theorem tieStepC_len (S m : ℕ) (row : List ℚ) (q : ℚ × ℚ) :
    (eS (tieStepC S m row q)).length ≤ (m + 1) * (6 * S + 9) := by
  unfold tieStepC
  rw [length_encList]
  have h : ∀ y ∈ ((List.range (m + 1)).map fun k =>
      capQ S (q.1 * row.getD k 0 + q.2 * (if k = 0 then 0 else row.getD (k - 1) 0))).map
        (fun a => 2 * (encRat a).length + 1), y ≤ 6 * S + 9 := by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨a, ⟨k, _, rfl⟩, rfl⟩ := hy
    have := encRat_capQ S (q.1 * row.getD k 0 + q.2 * (if k = 0 then 0 else row.getD (k - 1) 0))
    omega
  have := List.sum_le_card_nsmul _ _ h
  simpa using this
abbrev eRowIn := encPair (encPair eU eU) (encList ePQ)
theorem tieRowC_poly : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List (ℚ × ℚ) => tieRowC p.1.1 p.1.2 p.2) eRowIn eS := by
  unfold tieRowC
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℚ × ℚ) =>
      (List.range (p.1.2 + 1)).map fun k => if k = 0 then (1 : ℚ) else 0) eRowIn eS := by
    have hz : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℚ × ℚ)) × ℕ => decide (q.2 = 0))
        (encPair eRowIn eU) encBool := ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℚ × ℚ)) × ℕ =>
        if q.2 = 0 then (1 : ℚ) else 0) (encPair eRowIn eU) encRat :=
      ComputableInPolyTime.ite_decide hz (.const _) (.const _)
    exact ComputableInPolyTime.mapWithInput (by fun_prop) hi
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℚ × ℚ) => p.1) eRowIn
      (encPair eU eU) := by fun_prop
  have hlist : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℚ × ℚ) => p.2) eRowIn
      (encList ePQ) := by fun_prop
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (par := fun p : (ℕ × ℕ) × List (ℚ × ℚ) => p.1)
    (list := fun p => p.2)
    (init := fun p : (ℕ × ℕ) × List (ℚ × ℚ) =>
      (List.range (p.1.2 + 1)).map fun k => if k = 0 then (1 : ℚ) else 0)
    (step := fun par row q => tieStepC par.1 par.2 row q) hpar hlist hinit tieStepC_poly
    (growth := fun p => (p.1.2 + 1) * (6 * p.1.1 + 9))
    (PolyBounded.of_forall_le 9 2 (fun p => by
      have h1 : p.1.1 ≤ (eRowIn p).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      have h2 : p.1.2 ≤ (eRowIn p).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      have h3 : (p.1.2 + 1) * (6 * p.1.1 + 9) ≤ ((eRowIn p).length + 1) * (9 * ((eRowIn p).length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      calc (p.1.2 + 1) * (6 * p.1.1 + 9) ≤ ((eRowIn p).length + 1) * (9 * ((eRowIn p).length + 1)) := h3
        _ = 9 * ((eRowIn p).length + 1) ^ 2 := by ring))
    (fun p st q _ => by
      have := tieStepC_len p.1.1 p.1.2 st q
      omega)
  exact h
theorem tieRowC_poly' {γ : Type} {e : γ ↪ List Bool} {S m : γ → ℕ} {lts : γ → List (ℚ × ℚ)}
    (hS : ComputableInPolyTime S e eU) (hm : ComputableInPolyTime m e eU)
    (hl : ComputableInPolyTime lts e (encList ePQ)) :
    ComputableInPolyTime (fun x => tieRowC (S x) (m x) (lts x)) e eS := by
  have h := tieRowC_poly.comp (f := fun p : (ℕ × ℕ) × List (ℚ × ℚ) => tieRowC p.1.1 p.1.2 p.2)
    (g := fun x => ((S x, m x), lts x)) ((hS.prod hm).prod hl)
  rw [Function.comp_def] at h
  exact h
attribute [local irreducible] tieRowC
theorem winC_poly : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List (ℚ × ℚ) => winC p.1.1 p.1.2 p.2) eRowIn encRat := by
  unfold winC
  have hrow : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℚ × ℚ)) × ℕ =>
      tieRowC q.1.1.1 q.1.1.2 q.1.2) (encPair eRowIn eU) eS :=
    tieRowC_poly' (by fun_prop) (by fun_prop) (by fun_prop)
  have hg : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℚ × ℚ)) × ℕ =>
      (tieRowC q.1.1.1 q.1.1.2 q.1.2).getD q.2 0) (encPair eRowIn eU) encRat :=
    ComputableInPolyTime.listGetDWithInput hrow (by fun_prop) 0
  have hk : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℚ × ℚ)) × ℕ =>
      (((q.2 + 1 : ℕ)) : ℚ)) (encPair eRowIn eU) encRat :=
    ComputableInPolyTime.rat_natCast' (u2b (by fun_prop))
  have hd : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℚ × ℚ)) × ℕ =>
      (tieRowC q.1.1.1 q.1.1.2 q.1.2).getD q.2 0 / (((q.2 + 1 : ℕ)) : ℚ)) (encPair eRowIn eU) encRat :=
    ComputableInPolyTime.rat_div' hg hk
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℚ × ℚ) => List.range (p.1.2 + 1))
      eRowIn (encList eU) := by fun_prop
  exact ComputableInPolyTime.rat_sum' (ComputableInPolyTime.mapWithInput hr hd)
theorem winC_poly' {γ : Type} {e : γ ↪ List Bool} {S m : γ → ℕ} {lts : γ → List (ℚ × ℚ)}
    (hS : ComputableInPolyTime S e eU) (hm : ComputableInPolyTime m e eU)
    (hl : ComputableInPolyTime lts e (encList ePQ)) :
    ComputableInPolyTime (fun x => winC (S x) (m x) (lts x)) e encRat := by
  have h := winC_poly.comp (f := fun p : (ℕ × ℕ) × List (ℚ × ℚ) => winC p.1.1 p.1.2 p.2)
    (g := fun x => ((S x, m x), lts x)) ((hS.prod hm).prod hl)
  rw [Function.comp_def] at h
  exact h
attribute [local irreducible] winC
theorem unarySum_poly : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList eU) eU := by
  have hstep : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2 + p.1.2)
      (encPair (encPair (encList eU) eU) eU) eU := by fun_prop
  have h := ComputableInPolyTime.foldrWithInput_of_bounded_growth
    (list := fun l : List ℕ => l) (init := fun _ => 0) (step := fun _ a s => a + s)
    (encIn := encList eU) (encA := eU) (encB := eU)
    (by fun_prop) (.const _) hstep (growth := fun l => (encList eU l).length)
    (PolyBounded.of_forall_le 1 1 (fun l => by simp))
    (fun l st a ha => by
      have := length_le_encList_of_mem eU ha
      simp only [encUnary_apply, List.length_replicate] at this ⊢
      omega)
  have he : (fun l : List ℕ => l.sum) = (fun l : List ℕ => l.foldr (fun a s => a + s) 0) := by
    funext l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.sum_cons, ih]
  rw [he]; exact h
theorem capS_poly' {γ : Type} {e : γ ↪ List Bool} {ns : γ → List ℕ} {σ : γ → List ℚ}
    (hns : ComputableInPolyTime ns e (encList encNat)) (hσ : ComputableInPolyTime σ e eS) :
    ComputableInPolyTime (fun x => capS (ns x) (σ x)) e eU := by
  unfold capS
  have hsz : ComputableInPolyTime (fun p : γ × ℚ => p.2.den.size) (encPair e encRat) eU :=
    ComputableInPolyTime.binary_size.comp (f := Nat.size)
      (ComputableInPolyTime.rat_den' (by fun_prop))
  have hmap : ComputableInPolyTime (fun x => (σ x).map fun q => q.den.size) e (encList eU) :=
    ComputableInPolyTime.mapWithInput hσ hsz
  have hsum : ComputableInPolyTime (fun x => ((σ x).map fun q => q.den.size).sum) e eU := by
    have h := unarySum_poly.comp (f := fun l : List ℕ => l.sum) hmap
    rw [Function.comp_def] at h
    exact h
  have hn := nOf_poly' hns
  fun_prop
abbrev eAW := encPair (encPair (encPair (encPair (encPair (encList encNat) eCl) eS) eU) encNat) encRat
theorem atomWin_poly : ComputableInPolyTime
    (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ =>
      atomWin p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) eAW encRat := by
  unfold atomWin
  have hS : ComputableInPolyTime (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ =>
      capS p.1.1.1.1.1 p.1.1.1.2) eAW eU := capS_poly' (by fun_prop) (by fun_prop)
  have hn : ComputableInPolyTime (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ =>
      nOf p.1.1.1.1.1) eAW eU := nOf_poly' (by fun_prop)
  have htest : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ) × ℕ =>
        decide (q.2 ≠ q.1.1.2)) (encPair eAW eU) encBool := by
    have h1 : ComputableInPolyTime
        (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ) × ℕ =>
          decide (q.2 = q.1.1.2)) (encPair eAW eU) encBool :=
      ComputableInPolyTime.decide_eq' (u2b (by fun_prop)) (by fun_prop)
    have h2 := ComputableInPolyTime.bool_not.comp (f := Bool.not) h1
    rw [Function.comp_def] at h2
    simpa only [ne_eq, decide_not] using h2
  have hfil : ComputableInPolyTime (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ =>
      (List.range (nOf p.1.1.1.1.1)).filter fun j => decide (j ≠ p.1.2)) eAW (encList eU) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) htest
  have hval : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ) × ℕ =>
        valAt q.1.1.1.1.1.1 q.1.1.1.2 q.2) (encPair eAW eU) encRat :=
    valAt_poly' (by fun_prop) (by fun_prop) (u2b (by fun_prop))
  have hlt : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ) × ℕ =>
        ltPair q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.2 (valAt q.1.1.1.1.1.1 q.1.1.1.2 q.2) q.1.2)
      (encPair eAW eU) ePQ :=
    ltPair_poly' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hval (by fun_prop)
  exact winC_poly' hS hn (ComputableInPolyTime.mapWithInput hfil hlt)
theorem atomWin_poly' {γ : Type} {e : γ ↪ List Bool} {ns : γ → List ℕ} {cl : γ → List (ℕ × ℚ)}
    {σ : γ → List ℚ} {d i : γ → ℕ} {b : γ → ℚ}
    (hns : ComputableInPolyTime ns e (encList encNat)) (hcl : ComputableInPolyTime cl e eCl)
    (hσ : ComputableInPolyTime σ e eS) (hd : ComputableInPolyTime d e eU)
    (hi : ComputableInPolyTime i e encNat) (hb : ComputableInPolyTime b e encRat) :
    ComputableInPolyTime (fun x => atomWin (ns x) (cl x) (σ x) (d x) (i x) (b x)) e encRat := by
  have h := atomWin_poly.comp (f := fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℕ) × ℚ =>
      atomWin p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (g := fun x => (((((ns x, cl x), σ x), d x), i x), b x))
    (((((hns.prod hcl).prod hσ).prod hd).prod hi).prod hb)
  rw [Function.comp_def] at h
  exact h
attribute [local irreducible] atomWin
abbrev eUQ := encPair (encPair (encPair (encPair (encPair (encList encNat) eCl) eS) encNat) encRat) encRat
theorem uQ_poly : ComputableInPolyTime
    (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ =>
      uQ p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) eUQ encRat := by
  unfold uQ
  have htest : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        decide (valAt q.1.1.1.1.1.1 q.2 q.1.1.1.2 = q.1.1.2)) (encPair eUQ eU) encBool :=
    ComputableInPolyTime.decide_eq' (valAt_poly' (by fun_prop) (by fun_prop) (by fun_prop))
      (by fun_prop)
  have hfil : ComputableInPolyTime (fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ =>
      (List.range (mOf p.1.1.1.1.1)).filter fun d => decide (valAt p.1.1.1.1.1 d p.1.1.2 = p.1.2))
      eUQ (encList eU) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) htest
  have hmass : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        massAt q.1.1.1.1.1.1 q.2) (encPair eUQ eU) encRat := massAt_poly' (by fun_prop) (by fun_prop)
  have haw : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        atomWin q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.2 q.1.1.1.2 q.1.2) (encPair eUQ eU) encRat :=
    atomWin_poly' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hterm : ComputableInPolyTime
      (fun q : (((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ) × ℕ =>
        massAt q.1.1.1.1.1.1 q.2 * ((q.1.1.2 - q.1.2) *
          atomWin q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.2 q.1.1.1.2 q.1.2)) (encPair eUQ eU) encRat :=
    ComputableInPolyTime.rat_mul' hmass (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_sub' (by fun_prop) (by fun_prop)) haw)
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sum' (ComputableInPolyTime.mapWithInput hfil hterm))
    (ComputableInPolyTime.rat_sum' (ComputableInPolyTime.mapWithInput hfil hmass))
theorem uQ_poly' {γ : Type} {e : γ ↪ List Bool} {ns : γ → List ℕ} {cl : γ → List (ℕ × ℚ)}
    {σ : γ → List ℚ} {i : γ → ℕ} {v b : γ → ℚ}
    (hns : ComputableInPolyTime ns e (encList encNat)) (hcl : ComputableInPolyTime cl e eCl)
    (hσ : ComputableInPolyTime σ e eS) (hi : ComputableInPolyTime i e encNat)
    (hv : ComputableInPolyTime v e encRat) (hb : ComputableInPolyTime b e encRat) :
    ComputableInPolyTime (fun x => uQ (ns x) (cl x) (σ x) (i x) (v x) (b x)) e encRat := by
  have h := uQ_poly.comp (f := fun p : ((((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ) × ℚ) × ℚ =>
      uQ p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (g := fun x => (((((ns x, cl x), σ x), i x), v x), b x))
    (((((hns.prod hcl).prod hσ).prod hi).prod hv).prod hb)
  rw [Function.comp_def] at h
  exact h
attribute [local irreducible] uQ
abbrev eIn := encPair (encPair (encList encNat) eCl) eS
theorem UL_poly : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ => UL p.1.1 p.1.2 p.2)
    eIn (encList encRat) := by
  unfold UL
  have hk : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ => kOf q.1.1.1)
      (encPair eIn eU) eU := kOf_poly' (by fun_prop)
  have hc : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ =>
      q.1.1.2.getD (q.2 / kOf q.1.1.1) (0, 0)) (encPair eIn eU) (encPair encNat encRat) :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0, 0)
  have hb : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ =>
      bidAt q.1.1.1 (q.2 % kOf q.1.1.1)) (encPair eIn eU) encRat :=
    bidAt_poly' (by fun_prop) (by fun_prop)
  have hu : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℚ)) × List ℚ) × ℕ =>
      uQ q.1.1.1 q.1.1.2 q.1.2 (q.1.1.2.getD (q.2 / kOf q.1.1.1) (0, 0)).1
        (q.1.1.2.getD (q.2 / kOf q.1.1.1) (0, 0)).2 (bidAt q.1.1.1 (q.2 % kOf q.1.1.1)))
      (encPair eIn eU) encRat :=
    uQ_poly' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hb
  have hr : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ =>
      List.range (p.1.2.length * kOf p.1.1)) eIn (encList eU) := by
    have hk' : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ => kOf p.1.1) eIn eU :=
      kOf_poly' (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.mapWithInput hr hu
end CorrelatedAuctionComplexity.Main.MemL.ULP
open Turing.MultiTapeTM in
theorem solution : ComputableInPolyTime
    (fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ => CorrelatedAuctionComplexity.Main.MemL.UL p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encNat) (encList (encPair encNat Encoding.encRat))) (encList Encoding.encRat))
    (encList Encoding.encRat) :=
  CorrelatedAuctionComplexity.Main.MemL.ULP.UL_poly
