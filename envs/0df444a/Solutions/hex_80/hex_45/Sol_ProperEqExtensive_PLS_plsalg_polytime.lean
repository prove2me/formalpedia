-- Prove2me | solution 1 for ProperEqExtensive.PLS.plsalg_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:33:56.518891+00:00
-- url     : https://prove2.me/submissions/c61e689c-6939-4811-883b-d7b54ae09bf9

import Mathlib
import Definitions.hex_08.hex_e2.Def_ProperEqExtensive_PLSAlg
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div

-- ===== PolyA =====

/-! Polynomial time of the PLS instance: arithmetic wrappers, parsing, frames. -/

namespace PLSP
open Turing.MultiTapeTM

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop] theorem nAdd {f g : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat)
    (hg : ComputableInPolyTime g e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => f x + g x) e Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.binary_add' hf.tidy hg.tidy)

@[fun_prop] theorem nMul {f g : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat)
    (hg : ComputableInPolyTime g e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => f x * g x) e Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.binary_mul' hf.tidy hg.tidy)

@[fun_prop] theorem nSub {f g : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat)
    (hg : ComputableInPolyTime g e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => f x - g x) e Turing.MultiTapeTM.encNat :=
  ComputableInPolyTime.binary_sub' hf hg

@[fun_prop] theorem nPow {f g : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat)
    (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => f x ^ g x) e Turing.MultiTapeTM.encNat :=
  ComputableInPolyTime.binary_pow' hf hg

@[fun_prop] theorem nLe {f g : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat)
    (hg : ComputableInPolyTime g e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) e encBool :=
  .of_tidy (ComputableTidilyInPolyTime.binary_le' hf.tidy hg.tidy)

@[fun_prop] theorem nOfU {f : α → ℕ} (hf : ComputableInPolyTime f e encUnary) :
    ComputableInPolyTime (fun x => f x) e Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp hf.tidy)

@[fun_prop] theorem nSum {f : α → List ℕ}
    (hf : ComputableInPolyTime f e (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)) :
    ComputableInPolyTime (fun x => (f x).sum) e Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.binary_sum.comp hf.tidy)

@[fun_prop] theorem nTestBit {f g : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat)
    (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => (f x).testBit (g x)) e encBool :=
  .of_tidy (ComputableTidilyInPolyTime.binary_testBit hf.tidy hg.tidy)

@[fun_prop] theorem nSize {f : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => Nat.size (f x)) e encUnary :=
  ComputableInPolyTime.binary_size.comp hf

@[fun_prop] theorem zAdd {f g : α → ℤ} (hf : ComputableInPolyTime f e encIntBin)
    (hg : ComputableInPolyTime g e encIntBin) :
    ComputableInPolyTime (fun x => f x + g x) e encIntBin :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_add' hf.tidy hg.tidy)

@[fun_prop] theorem zSub {f g : α → ℤ} (hf : ComputableInPolyTime f e encIntBin)
    (hg : ComputableInPolyTime g e encIntBin) :
    ComputableInPolyTime (fun x => f x - g x) e encIntBin :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_sub' hf.tidy hg.tidy)

@[fun_prop] theorem zMul {f g : α → ℤ} (hf : ComputableInPolyTime f e encIntBin)
    (hg : ComputableInPolyTime g e encIntBin) :
    ComputableInPolyTime (fun x => f x * g x) e encIntBin :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_mul' hf.tidy hg.tidy)

@[fun_prop] theorem zLt {f g : α → ℤ} (hf : ComputableInPolyTime f e encIntBin)
    (hg : ComputableInPolyTime g e encIntBin) :
    ComputableInPolyTime (fun x => decide (f x < g x)) e encBool :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_lt' hf.tidy hg.tidy)

@[fun_prop] theorem zOfN {f : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => (f x : ℤ)) e encIntBin :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_natCast.comp hf.tidy)

@[fun_prop] theorem zToNat {f : α → ℤ} (hf : ComputableInPolyTime f e encIntBin) :
    ComputableInPolyTime (fun x => (f x).toNat) e Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_toNat.comp hf.tidy)

@[fun_prop] theorem zNatAbs {f : α → ℤ} (hf : ComputableInPolyTime f e encIntBin) :
    ComputableInPolyTime (fun x => (f x).natAbs) e Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_natAbs.comp hf.tidy)

@[fun_prop] theorem zSum {f : α → List ℤ}
    (hf : ComputableInPolyTime f e (Turing.MultiTapeTM.encList encIntBin)) :
    ComputableInPolyTime (fun x => (f x).sum) e encIntBin :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_sum.comp hf.tidy)

@[fun_prop] theorem zProd {f : α → List ℤ}
    (hf : ComputableInPolyTime f e (Turing.MultiTapeTM.encList encIntBin)) :
    ComputableInPolyTime (fun x => (f x).prod) e encIntBin :=
  .of_tidy (ComputableTidilyInPolyTime.intBin_prod.comp hf.tidy)

theorem nProd {f : α → List ℕ}
    (hf : ComputableInPolyTime f e (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)) :
    ComputableInPolyTime (fun x => (f x).prod) e Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun x => ((f x).map (fun n : ℕ => (n : ℤ)))) e
      (Turing.MultiTapeTM.encList encIntBin) := by
    have hc : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) Turing.MultiTapeTM.encNat encIntBin :=
      ComputableInPolyTime.intBin_natCast
    fun_prop
  have h2 := zToNat (zProd h1)
  convert h2 using 2 with x
  rw [show (f x).map (fun n : ℕ => (n : ℤ)) = (f x).map Nat.cast from rfl, ← Nat.cast_list_prod,
    Int.toNat_natCast]

@[fun_prop] theorem qNum {f : α → ℚ} (hf : ComputableInPolyTime f e Encoding.encRat) :
    ComputableInPolyTime (fun x => (f x).num) e encIntBin := ComputableInPolyTime.rat_num' hf

@[fun_prop] theorem qDen {f : α → ℚ} (hf : ComputableInPolyTime f e Encoding.encRat) :
    ComputableInPolyTime (fun x => (f x).den) e Turing.MultiTapeTM.encNat :=
  ComputableInPolyTime.rat_den' hf

@[fun_prop] theorem qOfZ {f : α → ℤ} (hf : ComputableInPolyTime f e encIntBin) :
    ComputableInPolyTime (fun x => ((f x : ℤ) : ℚ)) e Encoding.encRat :=
  ComputableInPolyTime.rat_intCast' hf

@[fun_prop] theorem qOfN {f : α → ℕ} (hf : ComputableInPolyTime f e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => ((f x : ℕ) : ℚ)) e Encoding.encRat :=
  ComputableInPolyTime.rat_natCast' hf

@[fun_prop] theorem qMul {f g : α → ℚ} (hf : ComputableInPolyTime f e Encoding.encRat)
    (hg : ComputableInPolyTime g e Encoding.encRat) :
    ComputableInPolyTime (fun x => f x * g x) e Encoding.encRat :=
  ComputableInPolyTime.rat_mul' hf hg

end
end PLSP

namespace PLSP
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec
open ProperEqExtensive.PLSA

section
variable {β : Type}

theorem tr_le (rest : List Bool → List Bool) (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) :
    (ProperEqExtensive.PLSA.tr rest w).length ≤ w.length := by
  unfold ProperEqExtensive.PLSA.tr
  cases w with
  | nil => simp
  | cons b w => cases b <;> simp; exact (h w).trans (by simp)

theorem tl_pt {encB : β ↪ List Bool} (val : List Bool → β) (rest : List Bool → List Bool)
    (hval : ComputableTidilyInPolyTime val Turing.MultiTapeTM.encBits encB)
    (hrest : ComputableTidilyInPolyTime rest Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (hshrink : ∀ w, (rest w).length ≤ w.length) :
    ComputableInPolyTime (tl val rest) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList encB) Turing.MultiTapeTM.encBits) := by
  have hh : ComputableTidilyInPolyTime (fun w : List Bool => w.headD false)
      Turing.MultiTapeTM.encBits encBool := ComputableTidilyInPolyTime.headD (encA := encBool) false
  have htv : ComputableTidilyInPolyTime (tv val) Turing.MultiTapeTM.encBits (encPair encBool encB) :=
    hh.prod (hval.comp ComputableTidilyInPolyTime.bitsTail)
  have htr : ComputableTidilyInPolyTime (ProperEqExtensive.PLSA.tr rest) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    unfold ProperEqExtensive.PLSA.tr
    exact ComputableTidilyInPolyTime.cond hh (hrest.comp ComputableTidilyInPolyTime.bitsTail)
      ComputableTidilyInPolyTime.id'
  have hp := LinearChoresCLS.Codec.parseN_poly (tv val) (ProperEqExtensive.PLSA.tr rest) htv htr (tr_le rest hshrink)
    (count := fun w : List Bool => w.length) (word := fun w => w)
    ComputableTidilyInPolyTime.length_bits ComputableTidilyInPolyTime.id'
  have hP : ComputableInPolyTime (fun w : List Bool =>
      LinearChoresCLS.Codec.parseN (tv val) (ProperEqExtensive.PLSA.tr rest) w.length w) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList (encPair encBool encB)) Turing.MultiTapeTM.encBits) :=
    .of_tidy hp
  unfold tl
  fun_prop

theorem iter_le (val : List Bool → β) (rest : List Bool → List Bool)
    (h : ∀ w, (rest w).length ≤ w.length) (k : ℕ) (acc : List β) (w : List Bool) :
    ((LinearChoresCLS.Codec.pstep val rest)^[k] (acc, w)).2.length ≤ w.length := by
  induction k generalizing acc w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _ _).trans (h w)

theorem tl_le (val : List Bool → β) (rest : List Bool → List Bool)
    (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) : (tl val rest w).2.length ≤ w.length := by
  unfold tl LinearChoresCLS.Codec.parseN
  simp only [List.length_tail]
  have := iter_le (tv val) (ProperEqExtensive.PLSA.tr rest) (tr_le rest h) w.length [] w
  omega

end

theorem optR_le (w : List Bool) : (optR w).length ≤ w.length := by
  unfold optR
  split_ifs
  · exact (natR_le _).trans (by simp)
  · simp

theorem optV_tidy : ComputableTidilyInPolyTime optV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun w : List Bool => natV w.tail) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := .of_tidy (natV_tidy.comp ComputableTidilyInPolyTime.bitsTail)
  have : ComputableInPolyTime optV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    unfold optV; fun_prop
  exact this.tidy

theorem optR_tidy : ComputableTidilyInPolyTime optR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have hh : ComputableTidilyInPolyTime (fun w : List Bool => w.headD false)
      Turing.MultiTapeTM.encBits encBool := ComputableTidilyInPolyTime.headD (encA := encBool) false
  unfold optR
  exact ComputableTidilyInPolyTime.cond hh (natR_tidy.comp ComputableTidilyInPolyTime.bitsTail)
    ComputableTidilyInPolyTime.bitsTail

theorem skipT_le (w : List Bool) : (skipT w).length ≤ w.length := by
  unfold skipT
  refine (tl_le _ _ optR_le _).trans ((tl_le _ _ natR_le _).trans ?_)
  exact (natR_le _).trans ((natR_le _).trans (natR_le _))

theorem skipT_pt : ComputableTidilyInPolyTime skipT Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h1 := tl_pt natV natR natV_tidy natR_tidy natR_le
  have h2 := tl_pt optV optR optV_tidy optR_tidy optR_le
  have hr : ComputableInPolyTime natR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := .of_tidy natR_tidy
  have : ComputableInPolyTime skipT Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    have h3 := ComputableInPolyTime.snd' (h2.comp (ComputableInPolyTime.snd' (h1.comp (hr.comp (hr.comp hr)))))
    exact h3
  exact this.tidy

abbrev ELN : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat
abbrev EPN : ℕ × List ℕ × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair ELN ELN)
abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
abbrev EL : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList encUnary
abbrev EPD : PD ↪ List Bool := encPair encUnary (encPair EL EL)
abbrev ETM : TMr ↪ List Bool := encPair EQ EL
abbrev EG : GD ↪ List Bool := encPair (Turing.MultiTapeTM.encList EPD) (Turing.MultiTapeTM.encList ETM)

theorem vA_pt : ComputableInPolyTime vA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  .of_tidy (by unfold vA; exact natR_tidy.comp natR_tidy)

theorem vP_pt : ComputableInPolyTime vP Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt natV natR natV_tidy natR_tidy natR_le
  exact h.comp (ComputableInPolyTime.of_tidy natR_tidy |>.comp vA_pt)

theorem vD_pt : ComputableInPolyTime vD Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt optV optR optV_tidy optR_tidy optR_le
  exact h.comp (ComputableInPolyTime.snd' vP_pt)

theorem valT_pt : ComputableInPolyTime valT Turing.MultiTapeTM.encBits EPN := by
  have h1 := vP_pt
  have h2 := vD_pt
  have h5 : ComputableInPolyTime (fun w => natV (vA w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := (ComputableInPolyTime.of_tidy natV_tidy).comp vA_pt
  unfold valT
  exact h5.prod ((ComputableInPolyTime.fst' h1).prod (ComputableInPolyTime.fst' h2))

theorem vQ_pt : ComputableInPolyTime vQ Turing.MultiTapeTM.encBits
    (encPair EQ Turing.MultiTapeTM.encBits) :=
  tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le

theorem vS_pt : ComputableInPolyTime vS Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt natV natR natV_tidy natR_tidy natR_le
  exact h.comp (ComputableInPolyTime.snd' vQ_pt)

theorem valTm_pt : ComputableInPolyTime valTm Turing.MultiTapeTM.encBits (encPair EQ ELN) :=
  (ComputableInPolyTime.fst' vQ_pt).prod (ComputableInPolyTime.fst' vS_pt)

theorem skipTm_pt : ComputableInPolyTime skipTm Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.snd' vS_pt

theorem skipTm_le (w : List Bool) : (skipTm w).length ≤ w.length := by
  unfold skipTm vS vQ
  exact (tl_le _ _ natR_le _).trans (tl_le _ _ ratR_le _)

theorem pPl_pt : ComputableInPolyTime pPl Turing.MultiTapeTM.encBits
    (encPair (Turing.MultiTapeTM.encList EPN) Turing.MultiTapeTM.encBits) := by
  have h := tl_pt valT skipT valT_pt.tidy skipT_pt skipT_le
  exact h.comp (ComputableInPolyTime.of_tidy natR_tidy)

theorem pTm_pt : ComputableInPolyTime pTm Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList (encPair EQ ELN)) := by
  have h := tl_pt valTm skipTm valTm_pt.tidy skipTm_pt.tidy skipTm_le
  exact ComputableInPolyTime.fst' (h.comp (ComputableInPolyTime.snd' pPl_pt))

theorem clipP_pt : ComputableInPolyTime clipP EPN EPD := by
  unfold clipP
  fun_prop

theorem clipT_pt : ComputableInPolyTime (fun p : ℕ × (List ℚ × List ℕ) => clipT p.1 p.2)
    (encPair encUnary (encPair EQ ELN)) ETM := by
  unfold clipT
  fun_prop

theorem parseG_pt : ComputableInPolyTime parseG Turing.MultiTapeTM.encBits EG := by
  have h1 := pPl_pt
  have h2 := pTm_pt
  have h4 := clipP_pt
  have h5 := clipT_pt
  have a1 : ComputableInPolyTime (fun c : List Bool => (pPl c).1.map clipP)
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList EPD) :=
    ComputableInPolyTime.mapWithInput (f := fun _ q => clipP q)
      (ComputableInPolyTime.fst' h1)
      (h4.comp (ComputableInPolyTime.snd _ _))
  have a2 : ComputableInPolyTime (fun c : List Bool => (pTm c).map (clipT c.length))
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList ETM) := by
    have hl : ComputableInPolyTime (fun q : List Bool × (List ℚ × List ℕ) => q.1.length)
        (encPair Turing.MultiTapeTM.encBits (encPair EQ ELN)) encUnary :=
      (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.length_bits).comp
        (ComputableInPolyTime.fst _ _)
    have h6 : ComputableInPolyTime (fun q : List Bool × (List ℚ × List ℕ) => clipT q.1.length q.2)
        (encPair Turing.MultiTapeTM.encBits (encPair EQ ELN)) ETM :=
      h5.comp (hl.prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.mapWithInput (f := fun c q => clipT c.length q) h2 h6
  unfold parseG
  exact a1.prod a2

end PLSP

namespace PLSP
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization

def rdUnaryImpl (b : List Bool) : Option (ℕ × List Bool) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem rdUnary_eq (b : List Bool) : readUnary b = rdUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, rdUnaryImpl]
    · simp only [readUnary, ih, rdUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem rdUnary_ptime : ComputableTidilyInPolyTime readUnary Turing.MultiTapeTM.encBits
    (encOption (encPair encUnary Turing.MultiTapeTM.encBits)) := by
  have : readUnary = rdUnaryImpl := funext rdUnary_eq
  rw [this]
  unfold rdUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : List Bool => b) Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : List Bool => b.idxOf false) Turing.MultiTapeTM.encBits
      encUnary := idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi

def rdFrameImpl (b : List Bool) : Option (List Bool × List Bool) :=
  (readUnary b).elim none
    (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem rdFrame_eq (b : List Bool) : readFrame b = rdFrameImpl b := by
  unfold readFrame rdFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem rdFrame_ptime : ComputableTidilyInPolyTime readFrame Turing.MultiTapeTM.encBits
    (encOption (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) := by
  have : readFrame = rdFrameImpl := funext rdFrame_eq
  rw [this]
  unfold rdFrameImpl
  refine optionElimWithInput rdUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : List Bool × (ℕ × List Bool) => p.2.1)
      (encPair Turing.MultiTapeTM.encBits (encPair encUnary Turing.MultiTapeTM.encBits)) encUnary :=
    (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : List Bool × (ℕ × List Bool) => p.2.2)
      (encPair Turing.MultiTapeTM.encBits (encPair encUnary Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def rdStep (k : ℕ) (p : List Bool × (List Bool × List Bool)) : Option (List (List Bool) × List Bool) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem rdFrames_succ_eq (k : ℕ) (b : List Bool) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => rdStep k (b, p)) := by
  simp only [readFrames, rdStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem rdFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) Turing.MultiTapeTM.encBits
      (encOption (encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => rdStep k (b, p)) :=
      funext (rdFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput rdFrame_ptime (const none) ?_
    unfold rdStep
    have hr : ComputableTidilyInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.2)
        (encPair Turing.MultiTapeTM.encBits (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (List Bool × (List Bool × List Bool)) × (List (List Bool) × List Bool) => p.1.2.1)
        (encPair (encPair Turing.MultiTapeTM.encBits (encPair Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits)) (encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (List Bool × (List Bool × List Bool)) × (List (List Bool) × List Bool) => p.2.1)
        (encPair (encPair Turing.MultiTapeTM.encBits (encPair Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits)) (encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (List Bool × (List Bool × List Bool)) × (List (List Bool) × List Bool) => p.2.2)
        (encPair (encPair Turing.MultiTapeTM.encBits (encPair Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits)) (encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

/-- parsed pair `(c, v)` from `⟨c, v⟩`, defaulting on failure. -/
def pq2 (w : List Bool) : List (List Bool) × List Bool := (readFrames 2 w).getD ([], [true])

theorem pq2_pt : ComputableInPolyTime pq2 Turing.MultiTapeTM.encBits
    (encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits) :=
  .of_tidy (optionGetDWithInput (rdFrames_ptime 2) (const _))

/-- generic dispatch: any `F` reading `⟨c, v⟩` like `SF`/`VF`. -/
theorem frames2_eq (F : List Bool → List Bool → List Bool) (w : List Bool) :
    (match readFrames 2 w with
      | some ([c, v], _) => F c v
      | _ => []) =
    if (pq2 w).1.length == 2 then F ((pq2 w).1.getD 0 []) ((pq2 w).1.getD 1 []) else [] := by
  unfold pq2
  rcases h : readFrames 2 w with _ | ⟨l, rest⟩
  · simp
  · simp only [Option.getD_some]
    rcases l with _ | ⟨a, _ | ⟨a2, _ | ⟨a3, l⟩⟩⟩ <;> simp

theorem frames2_pt {F : List Bool → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun w => match readFrames 2 w with
      | some ([c, v], _) => F c v
      | _ => []) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have e : (fun w => match readFrames 2 w with
      | some ([c, v], _) => F c v
      | _ => []) = fun w =>
      if (pq2 w).1.length == 2 then F ((pq2 w).1.getD 0 []) ((pq2 w).1.getD 1 []) else [] :=
    funext (frames2_eq F)
  rw [e]
  have h1 := pq2_pt
  have h2 : ComputableInPolyTime (fun w => ((pq2 w).1.getD 0 [], (pq2 w).1.getD 1 []))
      Turing.MultiTapeTM.encBits (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    fun_prop
  have h3 := hF.comp h2
  have h3' : ComputableInPolyTime (fun w => F ((pq2 w).1.getD 0 []) ((pq2 w).1.getD 1 []))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := h3
  fun_prop

end PLSP


-- ===== PolyB =====

/-! Polynomial time of the Lemma 4.1 routines (copied from the one-player algorithm). -/

namespace PLSP
open Turing.MultiTapeTM
open ProperEqExtensive.PLSA

abbrev ES : List (List Bool) ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
abbrev ELL : List (List ℕ) ↪ List Bool := Turing.MultiTapeTM.encList EL
abbrev PS := List ℚ × List (List ℕ) × List (List ℕ)
abbrev EPS : PS ↪ List Bool := encPair EQ (encPair ELL ELL)
abbrev DE : Data ↪ List Bool := encPair encUnary (encPair EL (encPair EL EQ))

section
variable {α : Type} {e : α ↪ List Bool}

theorem valS_pt : ComputableInPolyTime (fun p : List ℚ × List Bool => valS p.1 p.2)
    (encPair EQ Turing.MultiTapeTM.encBits) Encoding.encRat := by
  unfold valS
  fun_prop

@[fun_prop]
theorem valS_pt' {f : α → List ℚ} {g : α → List Bool}
    (hf : ComputableInPolyTime f e EQ) (hg : ComputableInPolyTime g e Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun x => valS (f x) (g x)) e Encoding.encRat := by
  have h1 := valS_pt.comp (hf.prod hg)
  exact h1

theorem bestOf_pt : ComputableInPolyTime (fun p : (List ℚ × List (List Bool)) × List ℕ =>
    bestOf p.1.1 p.1.2 p.2) (encPair (encPair EQ ES) EL) encUnary := by
  unfold bestOf
  fun_prop

@[fun_prop]
theorem bestOf_pt' {f : α → List ℚ} {g : α → List (List Bool)}
    {h : α → List ℕ} (hf : ComputableInPolyTime f e EQ) (hg : ComputableInPolyTime g e ES)
    (hh : ComputableInPolyTime h e EL) :
    ComputableInPolyTime (fun x => bestOf (f x) (g x) (h x)) e encUnary := by
  have h1 := bestOf_pt.comp ((hf.prod hg).prod hh)
  exact h1

def sB (q : PS × List (List Bool)) (j i : ℕ) : Bool :=
  (q.2.getD (bestOf q.1.1 q.2 (q.1.2.1.getD j [])) []).getD i false

theorem sB_pt : ComputableInPolyTime (fun r : ((PS × List (List Bool)) × ℕ) × ℕ => sB r.1.1 r.1.2 r.2)
    (encPair (encPair (encPair EPS ES) encUnary) encUnary) encBool := by
  unfold sB
  fun_prop

@[fun_prop]
theorem sB_pt' {q : α → PS × List (List Bool)} {j i : α → ℕ}
    (hq : ComputableInPolyTime q e (encPair EPS ES)) (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => sB (q x) (j x) (i x)) e encBool := by
  have h1 := sB_pt.comp ((hq.prod hj).prod hi)
  exact h1

def sBit (q : PS × List (List Bool)) (τ i : ℕ) : Bool :=
  i == τ || (q.1.2.2.getD τ []).any (fun j => sB q j i)

theorem sBit_pt : ComputableInPolyTime (fun r : ((PS × List (List Bool)) × ℕ) × ℕ => sBit r.1.1 r.1.2 r.2)
    (encPair (encPair (encPair EPS ES) encUnary) encUnary) encBool := by
  unfold sBit
  fun_prop

@[fun_prop]
theorem sBit_pt' {q : α → PS × List (List Bool)} {j i : α → ℕ}
    (hq : ComputableInPolyTime q e (encPair EPS ES)) (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => sBit (q x) (j x) (i x)) e encBool := by
  have h1 := sBit_pt.comp ((hq.prod hj).prod hi)
  exact h1

theorem Sstep_pt : ComputableInPolyTime
    (fun q : PS × List (List Bool) => Sstep q.1 q.2) (encPair EPS ES) ES := by
  have h : (fun q : PS × List (List Bool) => Sstep q.1 q.2) =
      fun q => (List.range q.1.1.length).map (fun τ =>
        (List.range q.1.1.length).map (fun i => sBit q τ i)) := rfl
  rw [h]
  fun_prop

theorem Astep_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × List (List Bool) => Astep q.1 q.2)
    (encPair (encPair encUnary EL) ES) ES := by
  unfold Astep
  fun_prop

theorem encList_len_le {β : Type} (enc : β ↪ List Bool) (l : List β) (B : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (Turing.MultiTapeTM.encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

theorem M_le (d : Data) : M d ≤ (DE d).length := by
  have h1 : d.2.2.2.length ≤ (EQ d.2.2.2).length := by
    rw [length_encList]
    have : ∀ l : List ℚ, l.length ≤ (l.map fun a => 2 * (Encoding.encRat a).length + 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact this _
  unfold M
  simp only [DE, encPair_apply, List.length_append]
  omega

theorem sz_poly (c : ℕ) : PolyBounded (fun d : Data => (DE d).length) (fun d => M d * (c * M d + 1)) :=
  PolyBounded.of_forall_le (c + 1) 2 (fun d => by
    have := M_le d
    have h2 : M d * (c * M d + 1) ≤ (c + 1) * ((DE d).length + 1) ^ 2 := by
      have h3 : M d ≤ (DE d).length + 1 := by omega
      calc M d * (c * M d + 1) ≤ ((DE d).length + 1) * (c * ((DE d).length + 1) + ((DE d).length + 1)) := by
            gcongr; omega
        _ = (c + 1) * ((DE d).length + 1) ^ 2 := by ring
    exact h2)

theorem Sf_pt : ComputableInPolyTime Sf DE ES := by
  have hpar : ComputableInPolyTime (fun d : Data => (d.2.2.2, actsL d, kidsJ d)) DE EPS := by
    unfold actsL kidsJ M K decOf parOf; fun_prop
  have hc : ComputableInPolyTime (fun d : Data => M d) DE encUnary := by unfold M; fun_prop
  have key := ComputableTidilyInPolyTime.iterateWith_spec (encState := ES) hpar.tidy hc.tidy
    (init := fun _ => ([] : List (List Bool))) (ComputableTidilyInPolyTime.const _) Sstep_pt.tidy
    (fun d _ S => S.length ≤ M d ∧ ∀ l ∈ S, l.length ≤ M d)
    (fun d => by simp) (fun d i S _ _ => by
      refine ⟨by simp [Sstep, M], ?_⟩
      intro l hl
      simp only [Sstep, List.mem_map, List.mem_range] at hl
      obtain ⟨τ, _, rfl⟩ := hl
      simp [M])
    (sz_poly 2) (fun d i S _ hS => by
      have := encList_len_le Turing.MultiTapeTM.encBits S (M d) (fun l hl => by simpa using hS.2 l hl)
      calc _ ≤ S.length * (2 * M d + 1) := this
        _ ≤ M d * (2 * M d + 1) := Nat.mul_le_mul_right _ hS.1)
  exact .of_tidy key.1

theorem Af_pt : ComputableInPolyTime Af DE ES := by
  have hpar : ComputableInPolyTime (fun d : Data => (d.1, pseqL d)) DE (encPair encUnary EL) := by
    unfold pseqL M decOf parOf; fun_prop
  have hc : ComputableInPolyTime (fun d : Data => M d) DE encUnary := by unfold M; fun_prop
  have key := ComputableTidilyInPolyTime.iterateWith_spec (encState := ES) hpar.tidy hc.tidy
    (init := fun _ => ([] : List (List Bool))) (ComputableTidilyInPolyTime.const _) Astep_pt.tidy
    (fun d _ S => S.length ≤ M d ∧ ∀ l ∈ S, l.length ≤ M d)
    (fun d => by simp) (fun d i S _ _ => by
      refine ⟨by simp [Astep, pseqL], ?_⟩
      intro l hl
      simp only [Astep, List.mem_map, List.mem_range] at hl
      obtain ⟨τ, _, rfl⟩ := hl
      simp [pseqL])
    (sz_poly 2) (fun d i S _ hS => by
      have := encList_len_le Turing.MultiTapeTM.encBits S (M d) (fun l hl => by simpa using hS.2 l hl)
      calc _ ≤ S.length * (2 * M d + 1) := this
        _ ≤ M d * (2 * M d + 1) := Nat.mul_le_mul_right _ hS.1)
  exact .of_tidy key.1

@[fun_prop]
theorem Sf_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => Sf (d x)) e ES := by
  have h1 := Sf_pt.comp hd
  exact h1

@[fun_prop]
theorem Af_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => Af (d x)) e ES := by
  have h1 := Af_pt.comp hd
  exact h1

theorem actsL_pt : ComputableInPolyTime actsL DE ELL := by
  unfold actsL M K decOf; fun_prop

@[fun_prop]
theorem actsL_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => actsL (d x)) e ELL := by
  have h1 := actsL_pt.comp hd
  exact h1

theorem pseqL_pt : ComputableInPolyTime pseqL DE EL := by
  unfold pseqL M decOf parOf; fun_prop

@[fun_prop]
theorem pseqL_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => pseqL (d x)) e EL := by
  have h1 := pseqL_pt.comp hd
  exact h1

@[fun_prop]
theorem decOf_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => decOf (d x) (i x)) e encUnary := by
  unfold decOf; fun_prop

@[fun_prop]
theorem M_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => M (d x)) e encUnary := by
  unfold M; fun_prop

theorem Wv_pt : ComputableInPolyTime (fun p : Data × ℕ => Wv p.1 p.2) (encPair DE encUnary)
    Encoding.encRat := by
  unfold Wv; fun_prop

@[fun_prop]
theorem Wv_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => Wv (d x) (i x)) e Encoding.encRat := by
  have h1 := Wv_pt.comp (hd.prod hi)
  exact h1

theorem bestF_pt : ComputableInPolyTime (fun p : Data × ℕ => bestF p.1 p.2) (encPair DE encUnary)
    encUnary := by
  unfold bestF; fun_prop

@[fun_prop]
theorem bestF_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => bestF (d x) (i x)) e encUnary := by
  have h1 := bestF_pt.comp (hd.prod hi)
  exact h1

theorem anc_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => anc p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold anc; fun_prop

@[fun_prop]
theorem anc_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => anc (d x) (i x) (j x)) e encBool := by
  have h1 := anc_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem dv_pt : ComputableInPolyTime (fun p : Data × ℕ => dv p.1 p.2) (encPair DE encUnary)
    Encoding.encRat := by
  unfold dv; fun_prop

@[fun_prop]
theorem dv_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => dv (d x) (i x)) e Encoding.encRat := by
  have h1 := dv_pt.comp (hd.prod hi)
  exact h1

theorem Ust_pt : ComputableInPolyTime (fun p : Data × ℕ => Ust p.1 p.2) (encPair DE encUnary)
    Encoding.encRat := by
  unfold Ust; fun_prop

@[fun_prop]
theorem Ust_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => Ust (d x) (i x)) e Encoding.encRat := by
  have h1 := Ust_pt.comp (hd.prod hi)
  exact h1

theorem hh_pt : ComputableInPolyTime (fun p : Data × ℕ => hh p.1 p.2) (encPair DE encUnary)
    encUnary := by
  unfold hh; fun_prop

@[fun_prop]
theorem hh_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => hh (d x) (i x)) e encUnary := by
  have h1 := hh_pt.comp (hd.prod hi)
  exact h1

theorem ltK_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => ltK p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold ltK; fun_prop

@[fun_prop]
theorem ltK_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ltK (d x) (i x) (j x)) e encBool := by
  have h1 := ltK_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem kk_pt : ComputableInPolyTime (fun p : Data × ℕ => kk p.1 p.2) (encPair DE encUnary)
    encUnary := by
  unfold kk; fun_prop

@[fun_prop]
theorem kk_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => kk (d x) (i x)) e encUnary := by
  have h1 := kk_pt.comp (hd.prod hi)
  exact h1


theorem kk_le (d : Data) (σ : ℕ) : kk d σ ≤ M d := by
  unfold kk
  exact (List.length_filter_le _ _).trans (by simp)

theorem acts_len (d : Data) (j : ℕ) : ((actsL d).getD j []).length ≤ M d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (actsL d)[j]? with
  | none => simp
  | some l =>
    have hm := List.mem_of_getElem? h
    simp only [actsL, List.mem_map, List.mem_range] at hm
    obtain ⟨_, _, rfl⟩ := hm
    simpa using (List.length_filter_le _ (List.range (M d)))


theorem onPath_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => onPath p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold onPath; fun_prop

@[fun_prop]
theorem onPath_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => onPath (d x) (i x) (j x)) e encBool := by
  have h1 := onPath_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem planBit_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => planBit p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold planBit; fun_prop

@[fun_prop]
theorem planBit_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => planBit (d x) (i x) (j x)) e encBool := by
  have h1 := planBit_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem goodCode_pt : ComputableInPolyTime goodCode DE Turing.MultiTapeTM.encBits := by
  unfold goodCode; fun_prop

@[fun_prop]
theorem goodCode_pt' {d : α → Data} (hd : ComputableInPolyTime d e DE) :
    ComputableInPolyTime (fun x => goodCode (d x)) e Turing.MultiTapeTM.encBits := by
  have h1 := goodCode_pt.comp hd
  exact h1

end

end PLSP


-- ===== PolyC =====

/-! Polynomial time of the game parameters. -/

namespace PLSP
open Turing.MultiTapeTM
open ProperEqExtensive.PLSA

attribute [fun_prop] nProd

section
variable {α : Type} {e : α ↪ List Bool}

theorem nP_pt : ComputableInPolyTime nP EG encUnary := by unfold nP; fun_prop
@[fun_prop] theorem nP_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => nP (g x)) e encUnary := nP_pt.comp hg

theorem mOf_pt : ComputableInPolyTime (fun p : GD × ℕ => mOf p.1 p.2) (encPair EG encUnary) encUnary := by
  unfold mOf; fun_prop
@[fun_prop] theorem mOf_pt' {g : α → GD} {i : α → ℕ} (hg : ComputableInPolyTime g e EG)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => mOf (g x) (i x)) e encUnary := by
  have h1 := mOf_pt.comp (hg.prod hi)
  exact h1

theorem LT_pt : ComputableInPolyTime ProperEqExtensive.PLSA.LT EG encUnary := by
  unfold ProperEqExtensive.PLSA.LT; fun_prop
@[fun_prop] theorem LT_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => ProperEqExtensive.PLSA.LT (g x)) e encUnary := LT_pt.comp hg

theorem Qd_pt : ComputableInPolyTime Qd EG Turing.MultiTapeTM.encNat := by unfold Qd; fun_prop
@[fun_prop] theorem Qd_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => Qd (g x)) e Turing.MultiTapeTM.encNat := Qd_pt.comp hg

theorem zq_pt : ComputableInPolyTime (fun p : (GD × TMr) × ℕ => zq p.1.1 p.1.2 p.2)
    (encPair (encPair EG ETM) encUnary) encIntBin := by
  unfold zq; fun_prop
@[fun_prop] theorem zq_pt' {g : α → GD} {t : α → TMr} {k : α → ℕ} (hg : ComputableInPolyTime g e EG)
    (ht : ComputableInPolyTime t e ETM) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => zq (g x) (t x) (k x)) e encIntBin := by
  have h1 := zq_pt.comp ((hg.prod ht).prod hk)
  exact h1

theorem Pt_pt : ComputableInPolyTime Pt EG Turing.MultiTapeTM.encNat := by unfold Pt; fun_prop
@[fun_prop] theorem Pt_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => Pt (g x)) e Turing.MultiTapeTM.encNat := Pt_pt.comp hg

theorem prodM_pt : ComputableInPolyTime prodM EG Turing.MultiTapeTM.encNat := by unfold prodM; fun_prop
theorem Bs_pt : ComputableInPolyTime Bs EG Turing.MultiTapeTM.encNat := by
  have := prodM_pt; unfold Bs; fun_prop
@[fun_prop] theorem Bs_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => Bs (g x)) e Turing.MultiTapeTM.encNat := Bs_pt.comp hg

theorem Ei_pt : ComputableInPolyTime (fun p : GD × ℕ => Ei p.1 p.2) (encPair EG encUnary)
    Turing.MultiTapeTM.encNat := by
  unfold Ei; fun_prop
theorem prodE_pt : ComputableInPolyTime prodE EG Turing.MultiTapeTM.encNat := by
  have h := Ei_pt
  have h' : ∀ {g : GD → GD} {i : GD → ℕ}, ComputableInPolyTime g EG EG →
      ComputableInPolyTime i EG encUnary →
      ComputableInPolyTime (fun x => Ei (g x) (i x)) EG Turing.MultiTapeTM.encNat :=
    fun hg hi => by have h1 := h.comp (hg.prod hi); exact h1
  unfold prodE; fun_prop
theorem Cst_pt : ComputableInPolyTime Cst EG Turing.MultiTapeTM.encNat := by
  have := prodE_pt; unfold Cst; fun_prop
@[fun_prop] theorem Cst_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => Cst (g x)) e Turing.MultiTapeTM.encNat := Cst_pt.comp hg

theorem offB_pt : ComputableInPolyTime (fun p : GD × ℕ => offB p.1 p.2) (encPair EG encUnary)
    encUnary := by
  have e : (fun p : GD × ℕ => offB p.1 p.2) = fun p => ((List.range p.2).flatMap fun j =>
      List.replicate (2 * mOf p.1 j * mOf p.1 j) true).length := by
    funext p; simp [offB, List.length_flatMap]
  rw [e]; fun_prop
@[fun_prop] theorem offB_pt' {g : α → GD} {i : α → ℕ} (hg : ComputableInPolyTime g e EG)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => offB (g x) (i x)) e encUnary := by
  have h1 := offB_pt.comp (hg.prod hi)
  exact h1

theorem Nb_pt : ComputableInPolyTime Nb EG encUnary := by unfold Nb; fun_prop
@[fun_prop] theorem Nb_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => Nb (g x)) e encUnary := Nb_pt.comp hg

end
end PLSP


-- ===== PolyD =====

/-! Polynomial time of vertex decoding and the integer utilities. -/

namespace PLSP
open Turing.MultiTapeTM
open ProperEqExtensive.PLSA

abbrev EX : List (List ℕ) ↪ List Bool := Turing.MultiTapeTM.encList ELN
abbrev EGV : GD × List Bool ↪ List Bool := encPair EG Turing.MultiTapeTM.encBits

section
variable {α : Type} {e : α ↪ List Bool}

theorem dataI_pt : ComputableInPolyTime (fun p : (GD × ℕ) × List ℚ => dataI p.1.1 p.1.2 p.2)
    (encPair (encPair EG encUnary) EQ) DE := by
  unfold dataI; fun_prop
@[fun_prop] theorem dataI_pt' {g : α → GD} {i : α → ℕ} {u : α → List ℚ}
    (hg : ComputableInPolyTime g e EG) (hi : ComputableInPolyTime i e encUnary)
    (hu : ComputableInPolyTime u e EQ) :
    ComputableInPolyTime (fun x => dataI (g x) (i x) (u x)) e DE := by
  have h1 := dataI_pt.comp ((hg.prod hi).prod hu)
  exact h1

theorem rkRow_pt : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ × ℕ => rkRow p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair EGV (encPair encUnary encUnary)) Turing.MultiTapeTM.encBits := by
  unfold rkRow bitAt; fun_prop
@[fun_prop] theorem rkRow_pt' {g : α → GD} {v : α → List Bool} {i j : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rkRow (g x) (v x) (i x) (j x)) e Turing.MultiTapeTM.encBits := by
  have h1 := rkRow_pt.comp ((hg.prod hv).prod (hi.prod hj))
  exact h1

theorem plRow_pt : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ × ℕ => plRow p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair EGV (encPair encUnary encUnary)) Turing.MultiTapeTM.encBits := by
  unfold plRow bitAt; fun_prop
@[fun_prop] theorem plRow_pt' {g : α → GD} {v : α → List Bool} {i j : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => plRow (g x) (v x) (i x) (j x)) e Turing.MultiTapeTM.encBits := by
  have h1 := plRow_pt.comp ((hg.prod hv).prod (hi.prod hj))
  exact h1

theorem rk_pt : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ × ℕ => rk p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair EGV (encPair encUnary encUnary)) encUnary := by
  unfold rk; fun_prop
@[fun_prop] theorem rk_pt' {g : α → GD} {v : α → List Bool} {i j : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rk (g x) (v x) (i x) (j x)) e encUnary := by
  have h1 := rk_pt.comp ((hg.prod hv).prod (hi.prod hj))
  exact h1

theorem validRank_pt : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ => validRank p.1.1 p.1.2 p.2)
    (encPair EGV encUnary) encBool := by
  unfold validRank; fun_prop
@[fun_prop] theorem validRank_pt' {g : α → GD} {v : α → List Bool} {i : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => validRank (g x) (v x) (i x)) e encBool := by
  have h1 := validRank_pt.comp ((hg.prod hv).prod hi)
  exact h1

def vpCnt (d : Data) (m : ℕ) (b : List Bool) (j : ℕ) : ℕ :=
  ((List.range m).filter (fun a => b.getD a false && decOf d a == j + 1)).length

@[fun_prop] theorem vpCnt_pt' {d : α → Data} {m : α → ℕ} {b : α → List Bool} {j : α → ℕ}
    (hd : ComputableInPolyTime d e DE) (hm : ComputableInPolyTime m e encUnary)
    (hb : ComputableInPolyTime b e Turing.MultiTapeTM.encBits) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => vpCnt (d x) (m x) (b x) (j x)) e encUnary := by
  unfold vpCnt; fun_prop

def vpPar (d : Data) (b : List Bool) (j : ℕ) : ℕ := if b.getD (parOf d j) false then 1 else 0

@[fun_prop] theorem vpPar_pt' {d : α → Data} {b : α → List Bool} {j : α → ℕ}
    (hd : ComputableInPolyTime d e DE)
    (hb : ComputableInPolyTime b e Turing.MultiTapeTM.encBits) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => vpPar (d x) (b x) (j x)) e encUnary := by
  unfold vpPar parOf; fun_prop

def vpCore (d : Data) (m : ℕ) (b : List Bool) (σ : ℕ) : Bool :=
  b.getD σ false && b.getD d.1 false &&
    (List.range d.2.1.length).all (fun j => vpCnt d m b j == vpPar d b j)

theorem validPlan_eq (G : GD) (v : List Bool) (i σ : ℕ) :
    validPlan G v i σ = vpCore (dataI G i []) (mOf G i) (plRow G v i σ) σ := by
  simp only [validPlan, vpCore, vpCnt, vpPar, List.filter_filter]

@[fun_prop] theorem vpCore_pt' {d : α → Data} {m : α → ℕ} {b : α → List Bool} {j : α → ℕ}
    (hd : ComputableInPolyTime d e DE) (hm : ComputableInPolyTime m e encUnary)
    (hb : ComputableInPolyTime b e Turing.MultiTapeTM.encBits) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => vpCore (d x) (m x) (b x) (j x)) e encBool := by
  unfold vpCore; fun_prop

@[fun_prop] theorem validPlan_pt' {g : α → GD} {v : α → List Bool} {i j : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => validPlan (g x) (v x) (i x) (j x)) e encBool := by
  simp only [validPlan_eq]
  fun_prop

theorem validV_pt : ComputableInPolyTime (fun p : GD × List Bool => validV p.1 p.2) EGV encBool := by
  unfold validV
  fun_prop

@[fun_prop] theorem xt_pt' {g : α → GD} {v : α → List Bool} {i : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => xt (g x) (v x) (i x)) e ELN := by
  unfold xt; fun_prop

@[fun_prop] theorem xProf_pt' {g : α → GD} {v : α → List Bool}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun x => xProf (g x) (v x)) e EX := by
  unfold xProf; fun_prop

@[fun_prop] theorem Ut_pt' {g : α → GD} {X : α → List (List ℕ)} {k : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hX : ComputableInPolyTime X e EX)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => Ut (g x) (X x) (k x)) e encIntBin := by
  unfold Ut; fun_prop

@[fun_prop] theorem uvt_pt' {g : α → GD} {X : α → List (List ℕ)} {k : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hX : ComputableInPolyTime X e EX)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => uvt (g x) (X x) (k x)) e EQ := by
  unfold uvt; fun_prop

@[fun_prop] theorem hyb_pt' {g : α → GD} {X Y : α → List (List ℕ)} {k : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hX : ComputableInPolyTime X e EX)
    (hY : ComputableInPolyTime Y e EX) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => hyb (g x) (X x) (Y x) (k x)) e EX := by
  unfold hyb; fun_prop

@[fun_prop] theorem baseCode_pt' {g : α → GD} (hg : ComputableInPolyTime g e EG) :
    ComputableInPolyTime (fun x => baseCode (g x)) e Turing.MultiTapeTM.encBits := by
  unfold baseCode
  have hl : ComputableInPolyTime (fun x => List.range (nP (g x))) e EL := by fun_prop
  have hf : ComputableInPolyTime (fun p : α × ℕ => goodCode (dataI (g p.1) p.2
      ((List.range (mOf (g p.1) p.2)).map fun _ => (0 : ℚ)))) (encPair e encUnary)
      Turing.MultiTapeTM.encBits := by
    have hz : ComputableInPolyTime (fun p : α × ℕ => (List.range (mOf (g p.1) p.2)).map fun _ => (0 : ℚ))
        (encPair e encUnary) EQ := by
      have : (fun p : α × ℕ => (List.range (mOf (g p.1) p.2)).map fun _ => (0 : ℚ)) =
          fun p => List.replicate (mOf (g p.1) p.2) 0 := by
        funext p; simp [List.map_const']
      rw [this]; fun_prop
    fun_prop
  exact ComputableInPolyTime.flatMapToBitsWithInput hl hf

@[fun_prop] theorem Phit_pt' {g : α → GD} {X : α → List (List ℕ)}
    (hg : ComputableInPolyTime g e EG) (hX : ComputableInPolyTime X e EX) :
    ComputableInPolyTime (fun x => Phit (g x) (X x)) e encIntBin := by
  unfold Phit; fun_prop

@[fun_prop] theorem bitsN_pt' {N : α → ℕ} {y : α → ℕ}
    (hN : ComputableInPolyTime N e encUnary) (hy : ComputableInPolyTime y e Turing.MultiTapeTM.encNat) :
    ComputableInPolyTime (fun x => bitsN (N x) (y x)) e Turing.MultiTapeTM.encBits := by
  unfold bitsN; fun_prop

end
end PLSP


-- ===== PolyE =====

/-! Polynomial time of the successor, value, length and decoder. -/

namespace PLSP
open Turing.MultiTapeTM
open ProperEqExtensive.PLSA

section
variable {α β : Type} {e : α ↪ List Bool}

@[fun_prop] theorem oIsSome {encB : β ↪ List Bool} {o : α → Option β}
    (ho : ComputableInPolyTime o e (encOption encB)) :
    ComputableInPolyTime (fun x => (o x).isSome) e encBool :=
  .of_tidy (ComputableTidilyInPolyTime.optionIsSome ho.tidy)

@[fun_prop] theorem oGetD {encB : β ↪ List Bool} {o : α → Option β} {f : α → β}
    (ho : ComputableInPolyTime o e (encOption encB)) (hf : ComputableInPolyTime f e encB) :
    ComputableInPolyTime (fun x => (o x).getD (f x)) e encB :=
  .of_tidy (ComputableTidilyInPolyTime.optionGetDWithInput ho.tidy hf.tidy)

@[fun_prop] theorem uDiv2 {f : α → ℕ} (hf : ComputableInPolyTime f e encUnary) :
    ComputableInPolyTime (fun x => f x / 2) e encUnary :=
  (ComputableInPolyTime.unary_div_const 2).comp hf

@[fun_prop] theorem encRat_pt' {f : α → ℚ} (hf : ComputableInPolyTime f e Encoding.encRat) :
    ComputableInPolyTime (fun x => CoupledMinMaxHardness.encRat (f x)) e Turing.MultiTapeTM.encBits :=
  CoupledMinMaxHardness.Codec.encRat_poly.comp hf

@[fun_prop] theorem goodI_pt' {g : α → GD} {v : α → List Bool} {i : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => goodI (g x) (v x) (i x)) e Turing.MultiTapeTM.encBits := by
  unfold goodI; fun_prop

@[fun_prop] theorem replB_pt' {g : α → GD} {v : α → List Bool} {i : α → ℕ} {b : α → List Bool}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) (hb : ComputableInPolyTime b e Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun x => replB (g x) (v x) (i x) (b x)) e Turing.MultiTapeTM.encBits := by
  unfold replB; fun_prop

@[fun_prop] theorem improves_pt' {g : α → GD} {v : α → List Bool} {i : α → ℕ}
    (hg : ComputableInPolyTime g e EG) (hv : ComputableInPolyTime v e Turing.MultiTapeTM.encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => improves (g x) (v x) (i x)) e encBool := by
  unfold improves; fun_prop

end

def fnd (G : GD) (v : List Bool) : Option ℕ := (List.range (nP G)).find? (improves G v)

theorem fnd_pt : ComputableInPolyTime (fun p : GD × List Bool => fnd p.1 p.2) EGV (encOption encUnary) := by
  unfold fnd
  have hl : ComputableInPolyTime (fun p : GD × List Bool => List.range (nP p.1)) EGV EL := by fun_prop
  have ht : ComputableInPolyTime (fun q : (GD × List Bool) × ℕ => improves q.1.1 q.1.2 q.2)
      (encPair EGV encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.findWithInput hl ht

theorem Sv_eq (G : GD) (v : List Bool) : Sv G v =
    if validV G v then
      (if (fnd G v).isSome then replB G v ((fnd G v).getD 0) (goodI G v ((fnd G v).getD 0)) else v)
    else baseCode G ++ List.replicate (Nb G - offB G (nP G)) false := by
  unfold Sv fnd
  split_ifs <;> rcases h : (List.range (nP G)).find? (improves G v) with _ | i <;> simp_all

theorem Sv_pt : ComputableInPolyTime (fun p : GD × List Bool => Sv p.1 p.2) EGV
    Turing.MultiTapeTM.encBits := by
  simp only [Sv_eq]
  have h := fnd_pt
  have h' : ComputableInPolyTime (fun p : GD × List Bool => fnd p.1 p.2) EGV (encOption encUnary) := h
  have hv := validV_pt
  fun_prop

theorem Vv_pt : ComputableInPolyTime (fun p : GD × List Bool => Vv p.1 p.2) EGV
    Turing.MultiTapeTM.encBits := by
  have hv := validV_pt
  unfold Vv; fun_prop

theorem topPlan_eq (G : GD) (v : List Bool) (i : ℕ) : topPlan G v i =
    (List.range (mOf G i)).map fun τ =>
      if bitAt v (offB G i + mOf G i * mOf G i +
        (((List.range (mOf G i)).find? (fun σ => rk G v i σ == 0)).getD 0) * mOf G i + τ)
      then (1 : ℚ) else 0 := by
  unfold topPlan plRow
  rw [List.map_map]; rfl

theorem topPlan_pt : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ => topPlan p.1.1 p.1.2 p.2)
    (encPair EGV encUnary) EQ := by
  simp only [topPlan_eq]
  unfold bitAt
  fun_prop

theorem encL_pt {γ : Type} {α : Type} {e : α ↪ List Bool} {enc : γ ↪ List Bool} {L : α → List γ}
    {f : α → γ → List Bool}
    (hL : ComputableInPolyTime L e (Turing.MultiTapeTM.encList enc))
    (hf : ComputableInPolyTime (fun p : α × γ => f p.1 p.2) (encPair e enc) Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun x => ((L x).flatMap fun b => true :: f x b) ++ [false]) e
      Turing.MultiTapeTM.encBits := by
  have h1 : ComputableInPolyTime (fun p : α × γ => true :: f p.1 p.2) (encPair e enc)
      Turing.MultiTapeTM.encBits := by fun_prop
  have h2 := ComputableInPolyTime.flatMapToBitsWithInput (f := fun x b => true :: f x b) hL h1
  fun_prop

def pRow (G : GD) (v : List Bool) (i : ℕ) : List Bool :=
  ProperEqExtensive.encList ProperEqExtensive.encRat (topPlan G v i)

theorem pRow_pt : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ => pRow p.1.1 p.1.2 p.2)
    (encPair EGV encUnary) Turing.MultiTapeTM.encBits := by
  have h : (fun p : (GD × List Bool) × ℕ => pRow p.1.1 p.1.2 p.2) = fun p =>
      ((topPlan p.1.1 p.1.2 p.2).flatMap fun b => true :: (fun _ r => CoupledMinMaxHardness.encRat r) p b) ++ [false] := by
    funext p; rfl
  rw [h]
  refine encL_pt topPlan_pt ?_
  have h2 : ComputableInPolyTime (fun q : ((GD × List Bool) × ℕ) × ℚ => q.2) (encPair (encPair EGV encUnary) Encoding.encRat)
      Encoding.encRat := ComputableInPolyTime.snd _ _
  exact encRat_pt' h2

theorem decodeAns_eq (G : GD) (v : List Bool) : decodeAns G v =
    ((List.range (nP G)).flatMap fun i => true :: pRow G v i) ++ [false] := by
  unfold decodeAns ProperEqExtensive.encList
  simp only [List.flatMap_map, id]
  rfl

theorem decodeAns_pt : ComputableInPolyTime (fun p : GD × List Bool => decodeAns p.1 p.2) EGV
    Turing.MultiTapeTM.encBits := by
  have h : (fun p : GD × List Bool => decodeAns p.1 p.2) = fun p =>
      ((List.range (nP p.1)).flatMap fun i => true :: pRow p.1 p.2 i) ++ [false] :=
    funext fun p => decodeAns_eq p.1 p.2
  rw [h]
  have hl : ComputableInPolyTime (fun p : GD × List Bool => List.range (nP p.1)) EGV EL := by fun_prop
  have hr : ComputableInPolyTime (fun p : (GD × List Bool) × ℕ => pRow p.1.1 p.1.2 p.2)
    (encPair EGV encUnary) Turing.MultiTapeTM.encBits := pRow_pt
  exact encL_pt (L := fun p : GD × List Bool => List.range (nP p.1)) (f := fun p i => pRow p.1 p.2 i) hl hr

theorem ansF_eq : (fun p : List Bool × List Bool => ProperEqExtensive.PLSA.ansF p.1 p.2) =
    (fun p => decodeAns p.1 p.2) ∘ (fun p : List Bool × List Bool =>
      (parseG p.1, (List.range (p.2.length / 2)).map fun k => p.2.getD (2 * k + 1) false)) := by
  funext p; rfl

end PLSP


-- ===== Poly =====

/-! Polynomial time of the PLS instance functions `S`, `V`, `N` and the answer decoder. -/

namespace ProperEqExtensive.PLSA

open ProperEqExtensive

open Turing.MultiTapeTM in
theorem SF_poly : ComputableInPolyTime SF Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h : ComputableInPolyTime (fun p : List Bool × List Bool => Sv (parseG p.1) p.2)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits := by
    have h1 := PLSP.Sv_pt
    have h2 := PLSP.parseG_pt
    have h3 : ComputableInPolyTime (fun p : List Bool × List Bool => (parseG p.1, p.2))
        (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) PLSP.EGV := by fun_prop
    exact h1.comp h3
  exact PLSP.frames2_pt (F := fun c v => Sv (parseG c) v) h

open Turing.MultiTapeTM in
theorem VF_poly : ComputableInPolyTime VF Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h : ComputableInPolyTime (fun p : List Bool × List Bool => Vv (parseG p.1) p.2)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits := by
    have h1 := PLSP.Vv_pt
    have h2 := PLSP.parseG_pt
    have h3 : ComputableInPolyTime (fun p : List Bool × List Bool => (parseG p.1, p.2))
        (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) PLSP.EGV := by fun_prop
    exact h1.comp h3
  exact PLSP.frames2_pt (F := fun c v => Vv (parseG c) v) h

open Turing.MultiTapeTM in
theorem NF_poly : ComputableInPolyTime NF Turing.MultiTapeTM.encBits encUnary :=
  PLSP.Nb_pt.comp PLSP.parseG_pt

open Turing.MultiTapeTM in
theorem ansF_poly : ComputableInPolyTime (fun p : List Bool × List Bool => ansF p.1 p.2)
    (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits := by
  have h1 := PLSP.decodeAns_pt
  have h2 := PLSP.parseG_pt
  have hl : ComputableInPolyTime (fun p : List Bool × List Bool => List.range (p.2.length / 2))
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) PLSP.EL := by fun_prop
  have hf : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2.getD (2 * q.2 + 1) false)
      (encPair (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) encUnary) encBool := by
    fun_prop
  have hv := ComputableInPolyTime.mapToBitsWithInput (f := fun p k => p.2.getD (2 * k + 1) false) hl hf
  have h3 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (parseG p.1, (List.range (p.2.length / 2)).map fun k => p.2.getD (2 * k + 1) false))
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) PLSP.EGV :=
    (h2.comp (ComputableInPolyTime.fst _ _)).prod hv
  rw [PLSP.ansF_eq]
  exact h1.comp h3

end ProperEqExtensive.PLSA


-- ===== PolyF =====

/-! Polynomial time of the PLS instance printer `x ↦ ⟨N, S, V⟩`. -/

namespace PLSP
open Turing.MultiTapeTM

theorem nat_tp : ComputableTidilyInPolyTime ProperEqExtensive.encNat Turing.MultiTapeTM.encNat
    Turing.MultiTapeTM.encBits :=
  ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame fun _ => rfl)

theorem frame_pt : ComputableInPolyTime AMRangeAvoid.Characterization.frame
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h : ComputableTidilyInPolyTime AMRangeAvoid.Characterization.frame
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    unfold AMRangeAvoid.Characterization.frame
    exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
      ((ComputableTidilyInPolyTime.bitsReplicate true).comp ComputableTidilyInPolyTime.length_bits)
      (ComputableTidilyInPolyTime.const [false])) ComputableTidilyInPolyTime.id'
  exact .of_tidy h

theorem tup3_eq (a b c : List Bool) : AMRangeAvoid.Characterization.tupleCode [a, b, c] =
    AMRangeAvoid.Characterization.frame a ++ AMRangeAvoid.Characterization.frame b ++
      AMRangeAvoid.Characterization.frame c := by
  simp [AMRangeAvoid.Characterization.tupleCode]

end PLSP

namespace ProperEqExtensive.PLSA

open ProperEqExtensive

open Turing.MultiTapeTM in
theorem P_poly (GS GV : List Bool → List Bool)
    (hS : ComputableInPolyTime GS Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (hV : ComputableInPolyTime GV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime (fun x => ProperEqExtensive.encNat (NF x) ++
        GS (AMRangeAvoid.Characterization.tupleCode [x, List.replicate (NF x) true, List.replicate (NF x) true]) ++
        GV (AMRangeAvoid.Characterization.tupleCode [x, List.replicate (NF x) true, List.replicate (NF x) true]))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have hN := NF_poly
  have hF := PLSP.frame_pt
  have hr : ComputableInPolyTime (fun x => List.replicate (NF x) true) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by fun_prop
  have ht : ComputableInPolyTime (fun x => AMRangeAvoid.Characterization.tupleCode
      [x, List.replicate (NF x) true, List.replicate (NF x) true]) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by
    simp only [PLSP.tup3_eq]
    have h1 : ComputableInPolyTime (fun x => AMRangeAvoid.Characterization.frame x)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := hF
    have h2 := hF.comp hr
    fun_prop
  have hn : ComputableInPolyTime (fun x => ProperEqExtensive.encNat (NF x)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits :=
    (ComputableInPolyTime.of_tidy PLSP.nat_tp).comp (PLSP.nOfU hN)
  have hs := hS.comp ht
  have hv := hV.comp ht
  fun_prop

end ProperEqExtensive.PLSA

open ProperEqExtensive.PLSA in
theorem solution :
    Turing.MultiTapeTM.ComputableInPolyTime SF Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits ∧
    Turing.MultiTapeTM.ComputableInPolyTime VF Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List Bool => ansF p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits ∧
    ∀ GS GV : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime GS Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime GV Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime (fun x => ProperEqExtensive.encNat (NF x) ++
          GS (AMRangeAvoid.Characterization.tupleCode
            [x, List.replicate (NF x) true, List.replicate (NF x) true]) ++
          GV (AMRangeAvoid.Characterization.tupleCode
            [x, List.replicate (NF x) true, List.replicate (NF x) true]))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  ⟨SF_poly, VF_poly, ansF_poly, fun GS GV hS hV => P_poly GS GV hS hV⟩
