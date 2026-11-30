-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Grid.grid_decode_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:38:37.7249+00:00
-- url     : https://prove2.me/submissions/f6c2a7ac-ac54-4998-8549-25f1623bd788

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
set_option autoImplicit false

namespace CDD
open Turing.MultiTapeTM
open NetworkEquilibriumCLS.LinearNash.Grid
open LinearChoresCLS.Codec

abbrev U2 := encPair encUnary encUnary
abbrev U3 := encPair encUnary (encPair encUnary encUnary)
abbrev U4 := encPair encUnary (encPair encUnary (encPair encUnary encUnary))

section helpers
variable {β : Type} {encB : β ↪ List Bool} {α : Type} {input : α ↪ List Bool}

theorem c1 {f : ℕ → β} (h : ComputableInPolyTime f encUnary encB) {a : α → ℕ}
    (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => f (a x)) input encB :=
  h.comp (f := f) (g := a) ha

theorem c2 {f : ℕ → ℕ → β} (h : ComputableInPolyTime (fun a : ℕ × ℕ => f a.1 a.2) U2 encB)
    {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => f (a x) (b x)) input encB :=
  h.comp (f := fun a : ℕ × ℕ => f a.1 a.2) (g := fun x => (a x, b x)) (ha.prod hb)

theorem c3 {f : ℕ → ℕ → ℕ → β}
    (h : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => f a.1 a.2.1 a.2.2) U3 encB)
    {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => f (a x) (b x) (c x)) input encB :=
  h.comp (f := fun a : ℕ × ℕ × ℕ => f a.1 a.2.1 a.2.2) (g := fun x => (a x, b x, c x))
    (ha.prod (hb.prod hc))

theorem c4 {f : ℕ → ℕ → ℕ → ℕ → β}
    (h : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ × ℕ => f a.1 a.2.1 a.2.2.1 a.2.2.2) U4 encB)
    {a b c d : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary)
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun x => f (a x) (b x) (c x) (d x)) input encB :=
  h.comp (f := fun a : ℕ × ℕ × ℕ × ℕ => f a.1 a.2.1 a.2.2.1 a.2.2.2)
    (g := fun x => (a x, b x, c x, d x)) (ha.prod (hb.prod (hc.prod hd)))

end helpers

section arith
variable {α : Type} {input : α ↪ List Bool}

theorem L_poly : ComputableInPolyTime (fun N : ℕ => L N) encUnary encUnary := by unfold L; fun_prop
@[fun_prop] theorem L_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => L (a x)) input encUnary := c1 L_poly ha

theorem Kc_poly : ComputableInPolyTime (fun N : ℕ => Kc N) encUnary encUnary := by unfold Kc; fun_prop
@[fun_prop] theorem Kc_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => Kc (a x)) input encUnary := c1 Kc_poly ha

theorem Dc_poly : ComputableInPolyTime (fun N : ℕ => Dc N) encUnary encUnary := by unfold Dc; fun_prop
@[fun_prop] theorem Dc_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => Dc (a x)) input encUnary := c1 Dc_poly ha

attribute [local irreducible] L Kc Dc

theorem nE_poly : ComputableInPolyTime (fun N : ℕ => nE N) encUnary encUnary := by unfold nE; fun_prop
@[fun_prop] theorem nE_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => nE (a x)) input encUnary := c1 nE_poly ha
attribute [local irreducible] nE
theorem nV_poly : ComputableInPolyTime (fun N : ℕ => nV N) encUnary encUnary := by unfold nV; fun_prop
@[fun_prop] theorem nV_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => nV (a x)) input encUnary := c1 nV_poly ha
theorem nP_poly : ComputableInPolyTime (fun N : ℕ => nP N) encUnary encUnary := by unfold nP; fun_prop
@[fun_prop] theorem nP_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => nP (a x)) input encUnary := c1 nP_poly ha

theorem hRow_poly : ComputableInPolyTime (fun a : ℕ × ℕ => hRow a.1 a.2) U2 encUnary := by
  unfold hRow; fun_prop
@[fun_prop] theorem hRow_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => hRow (a x) (b x)) input encUnary := c2 hRow_poly ha hb
theorem srcBase_poly : ComputableInPolyTime (fun a : ℕ × ℕ => srcBase a.1 a.2) U2 encUnary := by
  unfold srcBase; fun_prop
@[fun_prop] theorem srcBase_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => srcBase (a x) (b x)) input encUnary := c2 srcBase_poly ha hb
theorem Tc_poly : ComputableInPolyTime (fun N : ℕ => Tc N) encUnary encUnary := by unfold Tc; fun_prop
@[fun_prop] theorem Tc_p {a : α → ℕ} (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => Tc (a x)) input encUnary := c1 Tc_poly ha
attribute [local irreducible] hRow srcBase Tc
theorem dstCost_poly : ComputableInPolyTime (fun a : ℕ × ℕ => dstCost a.1 a.2) U2 encUnary := by
  unfold dstCost; fun_prop
@[fun_prop] theorem dstCost_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => dstCost (a x) (b x)) input encUnary := c2 dstCost_poly ha hb

theorem kindOf_poly : ComputableInPolyTime (fun a : ℕ × ℕ => kindOf a.1 a.2) U2 encUnary := by
  unfold kindOf; fun_prop
theorem rowOf_poly : ComputableInPolyTime (fun a : ℕ × ℕ => rowOf a.1 a.2) U2 encUnary := by
  unfold rowOf; fun_prop
theorem colOf_poly : ComputableInPolyTime (fun a : ℕ × ℕ => colOf a.1 a.2) U2 encUnary := by
  unfold colOf; fun_prop
@[fun_prop] theorem kindOf_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => kindOf (a x) (b x)) input encUnary := c2 kindOf_poly ha hb
@[fun_prop] theorem rowOf_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => rowOf (a x) (b x)) input encUnary := c2 rowOf_poly ha hb
@[fun_prop] theorem colOf_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => colOf (a x) (b x)) input encUnary := c2 colOf_poly ha hb

theorem node_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ × ℕ => node a.1 a.2.1 a.2.2.1 a.2.2.2)
    U4 encUnary := by unfold node; fun_prop
@[fun_prop] theorem node_p {a b c d : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary)
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun x => node (a x) (b x) (c x) (d x)) input encUnary :=
  c4 node_poly ha hb hc hd
theorem sV_poly : ComputableInPolyTime (fun a : ℕ × ℕ => sV a.1 a.2) U2 encUnary := by
  unfold sV; fun_prop
@[fun_prop] theorem sV_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => sV (a x) (b x)) input encUnary := c2 sV_poly ha hb
theorem tV_poly : ComputableInPolyTime (fun a : ℕ × ℕ => tV a.1 a.2) U2 encUnary := by
  unfold tV; fun_prop
@[fun_prop] theorem tV_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => tV (a x) (b x)) input encUnary := c2 tV_poly ha hb
theorem dummy_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => dummy a.1 a.2.1 a.2.2) U3 encUnary := by
  unfold dummy; fun_prop
@[fun_prop] theorem dummy_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => dummy (a x) (b x) (c x)) input encUnary := c3 dummy_poly ha hb hc

theorem isBridge_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => decide (isBridge a.1 a.2.1 a.2.2))
    U3 encBool := by unfold isBridge; fun_prop
@[fun_prop] theorem isBridge_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => decide (isBridge (a x) (b x) (c x))) input encBool :=
  c3 (f := fun N ρ j => decide (isBridge N ρ j)) isBridge_poly ha hb hc
theorem isShared_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => decide (isShared a.1 a.2.1 a.2.2))
    U3 encBool := by unfold isShared; fun_prop
@[fun_prop] theorem isShared_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => decide (isShared (a x) (b x) (c x))) input encBool :=
  c3 (f := fun N ρ j => decide (isShared N ρ j)) isShared_poly ha hb hc

attribute [local irreducible] node sV tV dummy isBridge isShared kindOf rowOf colOf

end arith

section ports
variable {α : Type} {input : α ↪ List Bool}
attribute [local irreducible] L Kc Dc nE hRow srcBase Tc node sV tV dummy isBridge isShared kindOf rowOf colOf

theorem hIn_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => hIn a.1 a.2.1 a.2.2) U3 encUnary := by
  unfold hIn; fun_prop
@[fun_prop] theorem hIn_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => hIn (a x) (b x) (c x)) input encUnary := c3 hIn_poly ha hb hc
theorem vIn_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => vIn a.1 a.2.1 a.2.2) U3 encUnary := by
  unfold vIn; fun_prop
@[fun_prop] theorem vIn_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => vIn (a x) (b x) (c x)) input encUnary := c3 vIn_poly ha hb hc
theorem hOut_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => hOut a.1 a.2.1 a.2.2) U3 encUnary := by
  unfold hOut; fun_prop
@[fun_prop] theorem hOut_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => hOut (a x) (b x) (c x)) input encUnary := c3 hOut_poly ha hb hc
theorem vOut_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => vOut a.1 a.2.1 a.2.2) U3 encUnary := by
  unfold vOut; fun_prop
@[fun_prop] theorem vOut_p {a b c : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun x => vOut (a x) (b x) (c x)) input encUnary := c3 vOut_poly ha hb hc

theorem slotValid_poly : ComputableInPolyTime (fun a : ℕ × ℕ => decide (slotValid a.1 a.2)) U2 encBool := by
  unfold slotValid; fun_prop
@[fun_prop] theorem slotValid_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => decide (slotValid (a x) (b x))) input encBool :=
  c2 (f := fun N e => decide (slotValid N e)) slotValid_poly ha hb

attribute [local irreducible] hIn vIn hOut vOut slotValid

theorem tailN_poly : ComputableInPolyTime (fun a : ℕ × ℕ => tailN a.1 a.2) U2 encUnary := by
  unfold tailN; simp only; fun_prop
@[fun_prop] theorem tailN_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => tailN (a x) (b x)) input encUnary := c2 tailN_poly ha hb
theorem headN_poly : ComputableInPolyTime (fun a : ℕ × ℕ => headN a.1 a.2) U2 encUnary := by
  unfold headN; simp only; fun_prop
@[fun_prop] theorem headN_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => headN (a x) (b x)) input encUnary := c2 headN_poly ha hb

theorem auxSrc_poly : ComputableInPolyTime (fun a : ℕ × ℕ => auxSrc a.1 a.2) U2 encUnary := by
  unfold auxSrc; simp only; fun_prop
theorem auxDst_poly : ComputableInPolyTime (fun a : ℕ × ℕ => auxDst a.1 a.2) U2 encUnary := by
  unfold auxDst; simp only; fun_prop
@[fun_prop] theorem auxSrc_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => auxSrc (a x) (b x)) input encUnary := c2 auxSrc_poly ha hb
@[fun_prop] theorem auxDst_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => auxDst (a x) (b x)) input encUnary := c2 auxDst_poly ha hb
attribute [local irreducible] auxSrc auxDst
theorem srcN_poly : ComputableInPolyTime (fun a : ℕ × ℕ => srcN a.1 a.2) U2 encUnary := by
  unfold srcN; fun_prop
theorem dstN_poly : ComputableInPolyTime (fun a : ℕ × ℕ => dstN a.1 a.2) U2 encUnary := by
  unfold dstN; fun_prop
@[fun_prop] theorem srcN_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => srcN (a x) (b x)) input encUnary := c2 srcN_poly ha hb
@[fun_prop] theorem dstN_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => dstN (a x) (b x)) input encUnary := c2 dstN_poly ha hb

end ports

section rat
variable {α : Type} {input : α ↪ List Bool}
attribute [local irreducible] L Kc Dc nE hRow srcBase Tc dstCost node sV tV dummy isBridge isShared
  kindOf rowOf colOf hIn vIn hOut vOut slotValid

open Encoding (encRat)

/-- Identity, marking a unary natural to be converted to binary. -/
def bin (n : ℕ) : ℕ := n

@[fun_prop] theorem bin_p {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun x => bin (f x)) input encNat :=
  .of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp hf.tidy)

@[fun_prop] theorem natCastU_p {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun x => ((f x : ℕ) : ℚ)) input encRat :=
  ComputableInPolyTime.rat_natCast' (bin_p hf)

abbrev Ent := (ℕ × ℕ) × List ℚ
abbrev encEnt : Ent ↪ List Bool := encPair (encPair encNat encNat) (encList encRat)
abbrev encEnts : List Ent ↪ List Bool := encList encEnt

/-- Upper weight read off the parsed edge list. -/
def wL (ents : List Ent) (r r' : ℕ) : ℚ :=
  if r / 2 < r' / 2 then
    ((ents.filter (fun x => decide (x.1.1 = bin (r / 2) ∧ x.1.2 = bin (r' / 2)))).map
      (fun x => 1 - x.2.getD (2 * (r % 2) + r' % 2) 0)).sum
  else 0

theorem wL_poly : ComputableInPolyTime (fun a : List Ent × ℕ × ℕ => wL a.1 a.2.1 a.2.2)
    (encPair encEnts U2) encRat := by
  unfold wL; fun_prop

@[fun_prop] theorem wL_p {e : α → List Ent} {a b : α → ℕ} (he : ComputableInPolyTime e input encEnts)
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => wL (e x) (a x) (b x)) input encRat :=
  wL_poly.comp (f := fun a : List Ent × ℕ × ℕ => wL a.1 a.2.1 a.2.2) (g := fun x => (e x, a x, b x))
    (he.prod (ha.prod hb))

attribute [local irreducible] wL

def wgtL (ents : List Ent) (r r' : ℕ) : ℚ := wL ents r r' + wL ents r' r

def WrL (N : ℕ) (ents : List Ent) (r : ℕ) : ℚ := ((List.range (L N)).map (fun r' => wgtL ents r r')).sum

theorem WrL_poly : ComputableInPolyTime (fun a : ℕ × List Ent × ℕ => WrL a.1 a.2.1 a.2.2)
    (encPair encUnary (encPair encEnts encUnary)) encRat := by
  unfold WrL wgtL; fun_prop

@[fun_prop] theorem WrL_p {n : α → ℕ} {e : α → List Ent} {a : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (he : ComputableInPolyTime e input encEnts)
    (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => WrL (n x) (e x) (a x)) input encRat :=
  WrL_poly.comp (f := fun a : ℕ × List Ent × ℕ => WrL a.1 a.2.1 a.2.2) (g := fun x => (n x, e x, a x))
    (hn.prod (he.prod ha))

attribute [local irreducible] WrL

/-- The coefficient of edge slot `e`, read off the parsed edge list. -/
def alphaL (N : ℕ) (ents : List Ent) (e : ℕ) : ℚ :=
  if slotValid N e then
    (if kindOf N e = 0 then wgtL ents (rowOf N e) (colOf N e)
     else if kindOf N e = 1 then (hRow N (rowOf N e) : ℚ) / ((Kc N : ℚ) + 1)
     else if kindOf N e = 2 then 0
     else if kindOf N e = 3 then (dstCost N (colOf N e) : ℚ)
     else (srcBase N (rowOf N e) : ℚ) + (L N : ℚ) - WrL N ents (rowOf N e))
  else 0

theorem alphaL_poly : ComputableInPolyTime (fun a : ℕ × List Ent × ℕ => alphaL a.1 a.2.1 a.2.2)
    (encPair encUnary (encPair encEnts encUnary)) encRat := by
  unfold alphaL wgtL; fun_prop

end rat

section out
variable {α : Type} {input : α ↪ List Bool}
attribute [local irreducible] L Kc Dc nE nV nP hRow srcBase Tc dstCost node sV tV dummy isBridge
  isShared kindOf rowOf colOf hIn vIn hOut vOut slotValid tailN headN auxSrc auxDst srcN dstN
  alphaL WrL wL

open Encoding (encRat)
abbrev LNencNat := NetworkEquilibriumCLS.LinearNash.encNat
abbrev LNencRat := NetworkEquilibriumCLS.LinearNash.encRat

@[fun_prop] theorem lnNatU_p {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => LNencNat (f a)) input encBits :=
  .of_tidy (lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp hf.tidy))

@[fun_prop] theorem lnRat_p {f : α → ℚ} (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a => LNencRat (f a)) input encBits :=
  .of_tidy (lnRat_poly.comp hf.tidy)

theorem alphaL_p {n : α → ℕ} {e : α → List Ent} {a : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (he : ComputableInPolyTime e input encEnts)
    (ha : ComputableInPolyTime a input encUnary) :
    ComputableInPolyTime (fun x => alphaL (n x) (e x) (a x)) input encRat :=
  alphaL_poly.comp (f := fun a : ℕ × List Ent × ℕ => alphaL a.1 a.2.1 a.2.2)
    (g := fun x => (n x, e x, a x)) (hn.prod (he.prod ha))

def outVert (N : ℕ) : List Bool := LNencNat (nV N) ++ (List.range (nV N)).flatMap LNencNat

theorem outVert_poly : ComputableInPolyTime outVert encUnary encBits := by
  unfold outVert
  refine ComputableInPolyTime.bitsAppend (by fun_prop) ?_
  exact ComputableInPolyTime.flatMapToBitsWithInput (list := fun N => List.range (nV N))
    (f := fun _ n => LNencNat n) (by fun_prop) (by fun_prop)

def edgeBits (N : ℕ) (ents : List Ent) (e : ℕ) : List Bool :=
  LNencNat (tailN N e) ++ LNencNat (headN N e) ++ LNencRat (alphaL N ents e)

def outEdges (a : ℕ × List Ent) : List Bool :=
  LNencNat (nE a.1) ++ (List.range (nE a.1)).flatMap (fun e => edgeBits a.1 a.2 e)

theorem outEdges_poly : ComputableInPolyTime outEdges (encPair encUnary encEnts) encBits := by
  unfold outEdges
  refine ComputableInPolyTime.bitsAppend (by fun_prop) ?_
  refine ComputableInPolyTime.flatMapToBitsWithInput (list := fun a : ℕ × List Ent => List.range (nE a.1))
    (f := fun a e => edgeBits a.1 a.2 e) (by fun_prop) ?_
  unfold edgeBits
  refine ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)) ?_
  exact lnRat_p (alphaL_p (by fun_prop) (by fun_prop) (by fun_prop))

def outPl (N : ℕ) : List Bool :=
  LNencNat (nP N) ++ (List.range (nP N)).flatMap (fun p => LNencNat (srcN N p) ++ LNencNat (dstN N p))

theorem outPl_poly : ComputableInPolyTime outPl encUnary encBits := by
  unfold outPl
  refine ComputableInPolyTime.bitsAppend (by fun_prop) ?_
  refine ComputableInPolyTime.flatMapToBitsWithInput (list := fun N => List.range (nP N))
    (f := fun N p => LNencNat (srcN N p) ++ LNencNat (dstN N p)) (by fun_prop) ?_
  exact ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)

def outNet (a : ℕ × List Ent) : List Bool := outVert a.1 ++ outEdges a ++ outPl a.1

theorem outNet_poly : ComputableInPolyTime outNet (encPair encUnary encEnts) encBits := by
  unfold outNet
  have hf : ComputableInPolyTime (fun a : ℕ × List Ent => a.1) (encPair encUnary encEnts) encUnary :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have h1 : ComputableInPolyTime (fun a : ℕ × List Ent => outVert a.1) (encPair encUnary encEnts)
    encBits := outVert_poly.comp (f := outVert) (g := fun a : ℕ × List Ent => a.1) hf
  have h3 : ComputableInPolyTime (fun a : ℕ × List Ent => outPl a.1) (encPair encUnary encEnts)
    encBits := outPl_poly.comp (f := outPl) (g := fun a : ℕ × List Ent => a.1) hf
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend h1 outEdges_poly) h3

end out

section parse
open Encoding (encRat)

def NOf (w : List Bool) : ℕ := min w.length (natVal w)

theorem NOf_poly : ComputableInPolyTime NOf encBits encUnary := by
  unfold NOf
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (.of_tidy natVal_poly)

def afterNodes (w : List Bool) : List Bool := (parseN natVal natRest (NOf w) (natRest w)).2

theorem afterNodes_tidy : ComputableTidilyInPolyTime afterNodes encBits encBits := by
  unfold afterNodes
  exact (ComputableTidilyInPolyTime.snd _ _).comp
    (parseN_poly natVal natRest natVal_poly natRest_poly natRest_le (count := NOf) (word := natRest)
      NOf_poly.tidy natRest_poly)

def entVal (u : List Bool) : Ent := ((natVal u, natVal (natRest u)), (ratsOf (natRest (natRest u))).1)
def entRest (u : List Bool) : List Bool := (ratsOf (natRest (natRest u))).2

theorem entVal_tidy : ComputableTidilyInPolyTime entVal encBits encEnt := by
  unfold entVal
  exact ComputableTidilyInPolyTime.prod (ComputableTidilyInPolyTime.prod natVal_poly
    (natVal_poly.comp natRest_poly))
    ((ComputableTidilyInPolyTime.fst _ _).comp (ratsOf_poly.comp (natRest_poly.comp natRest_poly)))

theorem entRest_tidy : ComputableTidilyInPolyTime entRest encBits encBits := by
  unfold entRest
  exact (ComputableTidilyInPolyTime.snd _ _).comp (ratsOf_poly.comp (natRest_poly.comp natRest_poly))

theorem entRest_le (w : List Bool) : (entRest w).length ≤ w.length :=
  (ratsOf_le _).trans ((natRest_le _).trans (natRest_le _))

def entsOf (w : List Bool) : List Ent := (listOf entVal entRest (afterNodes w)).1

theorem entsOf_poly : ComputableInPolyTime entsOf encBits encEnts := by
  unfold entsOf
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp
    ((listOf_poly entVal entRest entVal_tidy entRest_tidy entRest_le).comp afterNodes_tidy))

/-- The instance map of the reduction. -/
def encF (w : List Bool) : List Bool := outNet (NOf w, entsOf w)

theorem encF_poly : ComputableInPolyTime encF encBits encBits := by
  unfold encF
  exact outNet_poly.comp (f := outNet) (g := fun w => (NOf w, entsOf w)) (NOf_poly.prod entsOf_poly)

end parse

section correct
open NetworkEquilibriumCLS.LinearNash

theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem flatMap_finRange {β : Type} (n : ℕ) (g : ℕ → List β) :
    (List.finRange n).flatMap (fun e => g e.val) = (List.range n).flatMap g := by
  rw [← finRange_map_val, List.flatMap_map]

theorem encNat_ne (n : ℕ) : NetworkEquilibriumCLS.LinearNash.encNat n ≠ [] := by
  simp [NetworkEquilibriumCLS.LinearNash.encNat]

theorem len_flatMap_encNat (l : List ℕ) :
    l.length ≤ (l.flatMap NetworkEquilibriumCLS.LinearNash.encNat).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_of_ne_nil (encNat_ne a); omega

/-- Entry encoder (the item code of `encCoordination`, on parsed entries). -/
def entEnc (x : Ent) : List Bool :=
  NetworkEquilibriumCLS.LinearNash.encNat x.1.1 ++ NetworkEquilibriumCLS.LinearNash.encNat x.1.2 ++
    NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat x.2

theorem entVal_spec (x : Ent) (r : List Bool) : entVal (entEnc x ++ r) = x := by
  unfold entVal entEnc
  simp only [List.append_assoc, natVal_spec, natRest_spec, ratsOf_spec]

theorem entRest_spec (x : Ent) (r : List Bool) : entRest (entEnc x ++ r) = r := by
  unfold entRest entEnc
  simp only [List.append_assoc, natRest_spec, ratsOf_spec]

theorem entEnc_ne (x : Ent) : entEnc x ≠ [] := by
  unfold entEnc; simp [NetworkEquilibriumCLS.LinearNash.encNat]

/-- Parsed entries of a coordination game. -/
def toEnt {N : ℕ} (G : Coordination N) (ij : Fin N × Fin N) : Ent :=
  ((ij.1.val, ij.2.val), [G.payoff ij.1 ij.2 false false, G.payoff ij.1 ij.2 false true,
    G.payoff ij.1 ij.2 true false, G.payoff ij.1 ij.2 true true])

def pairsG {N : ℕ} (G : Coordination N) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i =>
    ((List.finRange N).filter (fun j => i < j ∧ G.edge i j = true)).map (i, ·)

theorem encCoordination_eq {N : ℕ} (G : Coordination N) :
    encCoordination G = (NetworkEquilibriumCLS.LinearNash.encNat N ++
      ((List.range N).flatMap NetworkEquilibriumCLS.LinearNash.encNat ++
        NetworkEquilibriumCLS.LinearNash.encList entEnc ((pairsG G).map (toEnt G)))) := by
  unfold encCoordination
  simp only [NetworkEquilibriumCLS.LinearNash.encList, List.length_range, List.length_map,
    List.flatMap_map, List.append_assoc]
  simp only [pairsG, entEnc, toEnt, NetworkEquilibriumCLS.LinearNash.encList, List.append_assoc]

theorem NOf_enc {N : ℕ} (G : Coordination N) : NOf (encCoordination G) = N := by
  rw [encCoordination_eq]
  unfold NOf
  rw [natVal_spec]
  apply min_eq_right
  simp only [List.length_append]
  have := len_flatMap_encNat (List.range N)
  simp only [List.length_range] at this
  omega

theorem afterNodes_enc {N : ℕ} (G : Coordination N) :
    afterNodes (encCoordination G) =
      NetworkEquilibriumCLS.LinearNash.encList entEnc ((pairsG G).map (toEnt G)) := by
  unfold afterNodes
  rw [NOf_enc]
  rw [encCoordination_eq, natRest_spec]
  unfold parseN
  have h := parseN_spec natVal natRest NetworkEquilibriumCLS.LinearNash.encNat natVal_spec
    natRest_spec (List.range N) []
    (NetworkEquilibriumCLS.LinearNash.encList entEnc ((pairsG G).map (toEnt G)))
  rw [List.length_range] at h
  rw [h]

theorem entsOf_enc {N : ℕ} (G : Coordination N) :
    entsOf (encCoordination G) = (pairsG G).map (toEnt G) := by
  unfold entsOf
  rw [afterNodes_enc]
  have := listOf_spec entVal entRest entEnc entEnc_ne entVal_spec entRest_spec
    ((pairsG G).map (toEnt G)) []
  rw [List.append_nil] at this
  rw [this]

/-! ### The weights read off the entries -/

theorem sum_map_filter {β γ : Type} (l : List β) (t : β → γ) (p : γ → Bool) (g : γ → ℚ) :
    (((l.map t).filter p).map g).sum = (l.map (fun x => if p (t x) then g (t x) else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    split_ifs with h <;> simp [h, ih]

theorem sum_flatMap {β γ : Type} (l : List β) (f : β → List γ) (h : γ → ℚ) :
    ((l.flatMap f).map h).sum = (l.map (fun b => ((f b).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_filter {β : Type} (l : List β) (q : β → Bool) (h : β → ℚ) :
    ((l.filter q).map h).sum = (l.map (fun x => if q x then h x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    split_ifs with hq <;> simp [hq, ih]

theorem wL_spec {N : ℕ} (G : Coordination N) (r r' : ℕ) :
    wL ((pairsG G).map (toEnt G)) r r' = wUp G r r' := by
  unfold wL wUp
  by_cases h1 : r / 2 < r' / 2
  swap
  · rw [if_neg h1, dif_neg (by tauto)]
  rw [if_pos h1, sum_map_filter]
  unfold pairsG
  rw [sum_flatMap, ← Fin.sum_univ_def]
  simp_rw [List.map_map, Function.comp_def]
  have inner : ∀ i : Fin N,
      (List.map (fun j => if decide ((toEnt G (i, j)).1.1 = bin (r / 2) ∧ (toEnt G (i, j)).1.2 = bin (r' / 2))
        = true then 1 - (toEnt G (i, j)).2.getD (2 * (r % 2) + r' % 2) 0 else 0)
        ((List.finRange N).filter (fun j => decide (i < j ∧ G.edge i j = true)))).sum
      = ∑ j : Fin N, if (i < j ∧ G.edge i j = true) ∧ (i.val = r / 2 ∧ j.val = r' / 2) then
          1 - (toEnt G (i, j)).2.getD (2 * (r % 2) + r' % 2) 0 else 0 := by
    intro i
    rw [sum_filter, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro j _
    have e : decide ((toEnt G (i, j)).1.1 = bin (r / 2) ∧ (toEnt G (i, j)).1.2 = bin (r' / 2)) =
        decide (i.val = r / 2 ∧ j.val = r' / 2) := rfl
    rw [e]
    by_cases hq : (i < j ∧ G.edge i j = true) <;>
      by_cases hk : (i.val = r / 2 ∧ j.val = r' / 2)
    · rw [if_pos (decide_eq_true hq), if_pos (decide_eq_true hk), if_pos ⟨hq, hk⟩]
    · rw [if_pos (decide_eq_true hq), if_neg (by simpa using hk), if_neg (fun h => hk h.2)]
    · rw [if_neg (by simpa using hq), if_neg (fun h => hq h.1)]
    · rw [if_neg (by simpa using hq), if_neg (fun h => hq h.1)]
  simp_rw [inner]
  by_cases h2 : r' / 2 < N
  · rw [dif_pos ⟨h1, h2⟩]
    set i0 : Fin N := ⟨r / 2, by omega⟩
    set j0 : Fin N := ⟨r' / 2, h2⟩
    rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0]
    · have hij : i0 < j0 := by rw [Fin.lt_def]; exact h1
      by_cases he : G.edge i0 j0 = true
      · rw [if_pos ⟨⟨hij, he⟩, rfl, rfl⟩, if_pos he]
        congr 1
        simp only [toEnt]
        rcases Nat.mod_two_eq_zero_or_one r with a | a <;>
          rcases Nat.mod_two_eq_zero_or_one r' with b | b <;> simp [a, b]
      · rw [if_neg (by tauto), if_neg he]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨-, -, h⟩
      exact hj (Fin.ext h)
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      rintro ⟨-, h, -⟩
      exact hi (Fin.ext h)
    · simp
  · rw [dif_neg (by tauto)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := j.isLt
    omega

theorem list_sum_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem alphaL_spec {N : ℕ} (G : Coordination N) (e : ℕ) :
    alphaL N ((pairsG G).map (toEnt G)) e = alphaQ G e := by
  have hw : ∀ r r', wgtL ((pairsG G).map (toEnt G)) r r' = wgt G r r' := by
    intro r r'; unfold wgtL wgt; rw [wL_spec, wL_spec]
  have hW : ∀ r, WrL N ((pairsG G).map (toEnt G)) r = Wr G r := by
    intro r; unfold WrL Wr; rw [list_sum_range]; simp only [hw]
  unfold alphaL alphaQ
  simp only [hw, hW]

theorem outNet_spec {N : ℕ} (G : Coordination N) :
    outNet (N, (pairsG G).map (toEnt G)) = encNetwork (gridNet G) := by
  unfold outNet outVert outEdges outPl edgeBits encNetwork
  simp only [NetworkEquilibriumCLS.LinearNash.encList, List.length_range, List.length_finRange,
    alphaL_spec]
  have h2 := flatMap_finRange (nE N)
    (fun n => LNencNat (tailN N n) ++ LNencNat (headN N n) ++ LNencRat (alphaQ G n))
  have h3 := flatMap_finRange (nP N) (fun n => LNencNat (srcN N n) ++ LNencNat (dstN N n))
  rw [← h2, ← h3]
  rfl

theorem encF_spec {N : ℕ} (G : Coordination N) :
    encF (encCoordination G) = encNetwork (gridNet G) := by
  unfold encF
  rw [NOf_enc, entsOf_enc, outNet_spec]

end correct
end CDD

namespace CDD
open Turing.MultiTapeTM
open NetworkEquilibriumCLS.LinearNash.Grid
open LinearChoresCLS.Codec

section dpoly
variable {α : Type} {input : α ↪ List Bool}
attribute [local irreducible] L Kc Dc nE nV nP hRow srcBase Tc dstCost node sV tV dummy isBridge
  isShared kindOf rowOf colOf hIn vIn hOut vOut slotValid tailN headN auxSrc auxDst srcN dstN
  alphaL WrL wL
open Encoding (encRat)

theorem slot_poly : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ × ℕ => slot a.1 a.2.1 a.2.2.1 a.2.2.2)
    U4 encUnary := by unfold slot; fun_prop
@[fun_prop] theorem slot_p {a b c d : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hc : ComputableInPolyTime c input encUnary)
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun x => slot (a x) (b x) (c x) (d x)) input encUnary :=
  c4 slot_poly ha hb hc hd
attribute [local irreducible] slot

/-- Canonical slots in binary. -/
def canonB (N r : ℕ) : List ℕ := (canonSlots N r).map bin

theorem canonB_poly : ComputableInPolyTime (fun a : ℕ × ℕ => canonB a.1 a.2) U2 (encList encNat) := by
  unfold canonB canonSlots; fun_prop

@[fun_prop] theorem canonB_p {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => canonB (a x) (b x)) input (encList encNat) :=
  c2 (f := canonB) canonB_poly ha hb
attribute [local irreducible] canonB

/-- Does the edge list `es` describe the canonical path of label `r` (as a set of real edges)? -/
def matchC (N : ℕ) (es : List ℕ) (r : ℕ) : Bool :=
  es.all (fun n => !(decide (n < bin (nE N))) || decide (n ∈ canonB N r)) &&
    (canonB N r).all (fun m => decide (m ∈ es))

theorem matchC_poly : ComputableInPolyTime (fun a : ℕ × List ℕ × ℕ => matchC a.1 a.2.1 a.2.2)
    (encPair encUnary (encPair (encList encNat) encUnary)) encBool := by
  unfold matchC; fun_prop

@[fun_prop] theorem matchC_p {n : α → ℕ} {es : α → List ℕ} {r : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (he : ComputableInPolyTime es input (encList encNat))
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun x => matchC (n x) (es x) (r x)) input encBool :=
  matchC_poly.comp (f := fun a : ℕ × List ℕ × ℕ => matchC a.1 a.2.1 a.2.2)
    (g := fun x => (n x, es x, r x)) (hn.prod (he.prod hr))
attribute [local irreducible] matchC

abbrev AEnt := List ℕ × ℚ
abbrev encAEnt : AEnt ↪ List Bool := encPair (encList encNat) encRat
abbrev encAns : List (List AEnt) ↪ List Bool := encList (encList encAEnt)

/-- Probability of the canonical path of label `2i+1` for player `i`. -/
def xOf (N : ℕ) (ans : List (List AEnt)) (i : ℕ) : ℚ :=
  (((ans.getD i []).filter (fun en => matchC N en.1 (2 * i + 1))).map Prod.snd).sum

theorem xOf_poly : ComputableInPolyTime (fun a : ℕ × List (List AEnt) × ℕ => xOf a.1 a.2.1 a.2.2)
    (encPair encUnary (encPair encAns encUnary)) encRat := by
  unfold xOf; fun_prop

def xsOf (a : ℕ × List (List AEnt)) : List ℚ := (List.range a.1).map (fun i => xOf a.1 a.2 i)

theorem xsOf_poly : ComputableInPolyTime xsOf (encPair encUnary encAns) (encList encRat) := by
  unfold xsOf
  have := xOf_poly
  fun_prop

end dpoly

section dparse
open Encoding (encRat)

def natsOf : List Bool → List ℕ × List Bool := listOf natVal natRest

theorem natsOf_poly : ComputableTidilyInPolyTime natsOf encBits (encPair (encList encNat) encBits) :=
  listOf_poly natVal natRest natVal_poly natRest_poly natRest_le

theorem natsOf_le (w : List Bool) : (natsOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ natRest_le _ _).trans (natRest_le _)

def aentVal (u : List Bool) : AEnt := ((natsOf u).1, ratVal (natsOf u).2)
def aentRest (u : List Bool) : List Bool := ratRest (natsOf u).2

theorem aentVal_tidy : ComputableTidilyInPolyTime aentVal encBits encAEnt := by
  unfold aentVal
  exact ComputableTidilyInPolyTime.prod ((ComputableTidilyInPolyTime.fst _ _).comp natsOf_poly)
    (ratVal_poly.tidy.comp ((ComputableTidilyInPolyTime.snd _ _).comp natsOf_poly))

theorem aentRest_tidy : ComputableTidilyInPolyTime aentRest encBits encBits := by
  unfold aentRest
  exact ratRest_poly.comp ((ComputableTidilyInPolyTime.snd _ _).comp natsOf_poly)

theorem aentRest_le (w : List Bool) : (aentRest w).length ≤ w.length :=
  (ratRest_le _).trans (natsOf_le _)

def plOf : List Bool → List AEnt × List Bool := listOf aentVal aentRest

theorem plOf_poly : ComputableTidilyInPolyTime plOf encBits (encPair (encList encAEnt) encBits) :=
  listOf_poly aentVal aentRest aentVal_tidy aentRest_tidy aentRest_le

theorem plOf_le (w : List Bool) : (plOf w).2.length ≤ w.length :=
  (parseN_rest_le _ _ aentRest_le _ _).trans (natRest_le _)

def ansOf (t : List Bool) : List (List AEnt) :=
  (listOf (fun u => (plOf u).1) (fun u => (plOf u).2) t).1

theorem ansOf_poly : ComputableInPolyTime ansOf encBits encAns := by
  unfold ansOf
  exact .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp
    (listOf_poly _ _ plOf_poly.fst' plOf_poly.snd' plOf_le))

@[fun_prop] theorem lnRatList_p {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encList
      NetworkEquilibriumCLS.LinearNash.encRat (f a)) input encBits :=
  .of_tidy (lnRatList_poly.comp hf.tidy)

/-- The answer map of the reduction (on the source code and the answer code). -/
def decF (p : List Bool × List Bool) : List Bool :=
  NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat
    (xsOf (NOf p.1, ansOf p.2))

theorem decF_poly : ComputableInPolyTime decF (encPair encBits encBits) encBits := by
  unfold decF
  have hA : ComputableInPolyTime (fun p : List Bool × List Bool => (NOf p.1, ansOf p.2))
      (encPair encBits encBits) (encPair encUnary encAns) :=
    (NOf_poly.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod
      (ansOf_poly.comp (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
  exact lnRatList_p (xsOf_poly.comp (f := xsOf) (g := fun p : List Bool × List Bool => (NOf p.1, ansOf p.2)) hA)

end dparse

section dcorrect
open NetworkEquilibriumCLS.LinearNash

def srcSlot (N r : ℕ) : ℕ := slot N 4 r 0

theorem slot_dec (N k ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) :
    kindOf N (slot N k ρ j) = k ∧ rowOf N (slot N k ρ j) = ρ ∧ colOf N (slot N k ρ j) = j := by
  have hL : 0 < L N := by omega
  have h1 : ρ * L N + j < L N * L N := by nlinarith
  have hLL : 0 < L N * L N := Nat.mul_pos hL hL
  have e1 : slot N k ρ j = (ρ * L N + j) + k * (L N * L N) := by unfold slot; ring
  unfold kindOf rowOf colOf
  rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_div_right _ _ hLL, Nat.div_eq_of_lt h1]; simp
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    rw [show ρ * L N + j = j + ρ * L N by ring, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]
    simp
  · rw [show ρ * L N + j + k * (L N * L N) = j + (ρ + k * L N) * L N by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem slot_lt (N k ρ j : ℕ) (hk : k < 5) (hρ : ρ < L N) (hj : j < L N) :
    slot N k ρ j < nE N := by
  have h1 : ρ * L N + j < L N * L N := by nlinarith
  unfold slot nE
  have : k * (L N * L N) ≤ 4 * (L N * L N) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mem_canonSlots (N r n : ℕ) : n ∈ canonSlots N r ↔
    n = srcSlot N r ∨ (∃ j < r, isShared N r j ∧ n = slot N 0 r j) ∨ (∃ j < r, n = slot N 1 r j) ∨
    (∃ t < L N - r, isShared N (r + t) r ∧ n = slot N 0 (r + t) r) ∨
    (∃ t < L N - r, n = if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r) := by
  unfold canonSlots srcSlot
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((h | ⟨j, hj, h⟩) | ⟨t, ht, h⟩)
    · exact Or.inl h
    · rcases h with h | h
      · split_ifs at h with hs
        · simp only [List.mem_singleton] at h; exact Or.inr (Or.inl ⟨j, hj, hs, h⟩)
        · simp at h
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩))
    · rcases h with h | h
      · split_ifs at h with hs
        · simp only [List.mem_singleton] at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, hs, h⟩)))
        · simp at h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩)))
  · rintro (h | ⟨j, hj, hs, h⟩ | ⟨j, hj, h⟩ | ⟨t, ht, hs, h⟩ | ⟨t, ht, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inl (by rw [if_pos hs]; simp [h])⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inr h⟩)
    · exact Or.inr ⟨t, ht, Or.inl (by rw [if_pos hs]; simp [h])⟩
    · exact Or.inr ⟨t, ht, Or.inr h⟩

theorem canonSlots_lt (N r : ℕ) (hr : r < L N) : ∀ n ∈ canonSlots N r, n < nE N := by
  intro n hn
  rcases (mem_canonSlots N r n).1 hn with h | ⟨j, hj, -, h⟩ | ⟨j, hj, h⟩ | ⟨t, ht, -, h⟩ | ⟨t, ht, h⟩
  · rw [h]; exact slot_lt N 4 r 0 (by norm_num) hr (by omega)
  · rw [h]; exact slot_lt N 0 r j (by norm_num) hr (by omega)
  · rw [h]; exact slot_lt N 1 r j (by norm_num) hr (by omega)
  · rw [h]; exact slot_lt N 0 (r + t) r (by norm_num) (by omega) hr
  · rw [h]; split_ifs
    · exact slot_lt N 2 (r + t) r (by norm_num) (by omega) hr
    · exact slot_lt N 3 (r + t) r (by norm_num) (by omega) hr

theorem mem_canonSet {N : ℕ} (G : Coordination N) (r : ℕ) (e : Fin (gridNet G).edges) :
    e ∈ canonSet G r ↔ e.val ∈ canonSlots N r := by
  unfold canonSet canonPath
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    split_ifs at h with h'
    · simp only [Option.some.injEq] at h; rw [← h]; exact hn
  · intro h
    refine ⟨e.val, h, ?_⟩
    have he : e.val < nE N := e.isLt
    rw [dif_pos he]


theorem natsOf_spec (l : List ℕ) (r : List Bool) :
    natsOf (NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encNat l ++ r) =
      (l, r) :=
  listOf_spec natVal natRest _ encNat_ne natVal_spec natRest_spec l r

/-- Item code of a sparse-answer entry. -/
def aentEnc (e : AEnt) : List Bool :=
  NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encNat e.1 ++
    NetworkEquilibriumCLS.LinearNash.encRat e.2

theorem aentVal_spec (e : AEnt) (r : List Bool) : aentVal (aentEnc e ++ r) = e := by
  unfold aentVal aentEnc
  rw [List.append_assoc, natsOf_spec, ratVal_spec]

theorem aentRest_spec (e : AEnt) (r : List Bool) : aentRest (aentEnc e ++ r) = r := by
  unfold aentRest aentEnc
  rw [List.append_assoc, natsOf_spec, ratRest_spec]

theorem aentEnc_ne (e : AEnt) : aentEnc e ≠ [] := by
  unfold aentEnc; simp [NetworkEquilibriumCLS.LinearNash.encList, NetworkEquilibriumCLS.LinearNash.encNat]

theorem plOf_spec (l : List AEnt) (r : List Bool) :
    plOf (NetworkEquilibriumCLS.LinearNash.encList aentEnc l ++ r) = (l, r) :=
  listOf_spec aentVal aentRest aentEnc aentEnc_ne aentVal_spec aentRest_spec l r

theorem ansOf_spec (L' : List (List AEnt)) :
    ansOf (NetworkEquilibriumCLS.LinearNash.encList (NetworkEquilibriumCLS.LinearNash.encList aentEnc) L') = L' := by
  unfold ansOf
  have := listOf_spec (fun u => (plOf u).1) (fun u => (plOf u).2)
    (NetworkEquilibriumCLS.LinearNash.encList aentEnc) (lnList_ne _)
    (fun b r => by simp [plOf_spec]) (fun b r => by simp [plOf_spec]) L' []
  rw [List.append_nil] at this
  rw [this]

theorem matchC_iff {N : ℕ} (G : Coordination N) (es : List ℕ) (r : ℕ) (hr : r < L N) :
    matchC N es r = true ↔ listEdgeSet (gridNet G) es = canonSet G r := by
  have key : matchC N es r = true ↔
      (∀ n ∈ es, n < nE N → n ∈ canonSlots N r) ∧ (∀ m ∈ canonSlots N r, m ∈ es) := by
    unfold matchC canonB bin
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.map_id']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun n hn hlt => ?_, h2⟩
      rcases h1 n hn with h | h
      · exact absurd hlt h
      · simpa using h
    · rintro ⟨h1, h2⟩
      refine ⟨fun n hn => ?_, fun m hm => by simpa using h2 m (by simpa using hm)⟩
      by_cases hlt : n < nE N
      · exact Or.inr (by simpa using h1 n hn hlt)
      · exact Or.inl hlt
  rw [key, Finset.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩ e
    rw [mem_canonSet]
    unfold listEdgeSet
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩; exact h1 _ h e.isLt
    · intro h; exact ⟨Finset.mem_univ _, h2 _ h⟩
  · intro h
    refine ⟨fun n hn hlt => ?_, fun m hm => ?_⟩
    · have := (h ⟨n, hlt⟩).1 (by unfold listEdgeSet; simp [hn])
      rwa [mem_canonSet] at this
    · have hlt := canonSlots_lt N r hr m hm
      have := (h ⟨m, hlt⟩).2 (by rw [mem_canonSet]; exact hm)
      unfold listEdgeSet at this
      simpa using this

theorem decodeX_eq {N : ℕ} (G : Coordination N) (a : SparseAnswer (gridNet G)) (i : Fin N) :
    decodeX G a i = xOf N (List.ofFn a) i.val := by
  unfold decodeX xOf
  have hi : i.val < nP N := orig_lt i
  have hg : (List.ofFn a).getD i.val [] = a (origPlayer G i) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hi' : i.val < (gridNet G).players := hi
    simp only [dif_pos hi']
    rfl
  rw [hg]
  have hr : 2 * i.val + 1 < L N := by unfold L; omega
  congr 2
  apply List.filter_congr
  intro x _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, matchC_iff G x.1 _ hr]

theorem decF_spec {N : ℕ} (G : Coordination N) (a : SparseAnswer (gridNet G)) :
    decF (encCoordination G, encSparseAnswer (gridNet G) a) = encVector (decodeX G a) := by
  have ha : ansOf (encSparseAnswer (gridNet G) a) = List.ofFn a := by
    have := ansOf_spec (List.ofFn a)
    exact this
  have hx : xsOf (N, List.ofFn a) = List.ofFn (decodeX G a) := by
    unfold xsOf
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hk : k < N := by simpa using h1
    exact (decodeX_eq G a ⟨k, hk⟩).symm
  show NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat
    (xsOf (NOf (encCoordination G), ansOf (encSparseAnswer (gridNet G) a))) = _
  rw [NOf_enc, ha, hx]
  rfl

end dcorrect
end CDD

open NetworkEquilibriumCLS.LinearNash

theorem solution : ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime g ∧
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (a : SparseAnswer (Grid.gridNet G)),
      g (pairCode (encCoordination G) (encSparseAnswer (Grid.gridNet G) a)) =
        encVector (Grid.decodeX G a) := by
  obtain ⟨g, hg, hgs⟩ := NadlerCLS.decoder_of_clib CDD.decF CDD.decF_poly
  refine ⟨g, hg, fun N _ G a => ?_⟩
  unfold pairCode
  rw [hgs]
  exact CDD.decF_spec G a
