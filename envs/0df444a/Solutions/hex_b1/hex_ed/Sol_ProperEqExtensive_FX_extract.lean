-- Prove2me | solution 1 for ProperEqExtensive.FX.extract
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:01:21.112789+00:00
-- url     : https://prove2.me/submissions/ec1abc3e-c344-48dc-9520-8f0ac6a62963

import Mathlib
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
namespace ProperEqExtensive.FXE
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec
section
variable {β : Type}
def tv (val : List Bool → β) (w : List Bool) : Bool × β := (w.headD false, val w.tail)
def tr (rest : List Bool → List Bool) (w : List Bool) : List Bool := if w.headD false then rest w.tail else w
def tl (val : List Bool → β) (rest : List Bool → List Bool) (w : List Bool) : List β × List Bool :=
  (((LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).1.filter (fun p => p.1)).map
    (fun p => p.2), (LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).2.tail)
theorem tl_iter1 {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[xs.length]
      (acc, xs.flatMap (fun a => true :: enc a) ++ r) = (acc ++ xs.map (fun a => (true, g a)), r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc, LinearChoresCLS.Codec.pstep,
      tv, tr, List.headD_cons, List.tail_cons, if_true, hval, hrest]
    rw [ih]; simp
theorem tl_iter2 (val : List Bool → β) (rest : List Bool → List Bool) (n : ℕ)
    (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[n] (acc, false :: r) =
      (acc ++ List.replicate n (false, val r), false :: r) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [LinearChoresCLS.Codec.pstep, tv, tr, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false]
    rw [ih]; simp [List.replicate_succ]
theorem tl_spec {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (r : List Bool) :
    tl val rest (ProperEqExtensive.encList enc xs ++ r) = (xs.map g, r) := by
  have hw : ProperEqExtensive.encList enc xs ++ r = xs.flatMap (fun a => true :: enc a) ++ (false :: r) := by
    simp [ProperEqExtensive.encList]
  have hlen : xs.length ≤ (ProperEqExtensive.encList enc xs ++ r).length := by
    rw [hw, List.length_append]
    have : xs.length ≤ (xs.flatMap (fun a => true :: enc a)).length := by
      clear hw
      induction xs with
      | nil => simp
      | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    omega
  obtain ⟨n, hn⟩ : ∃ n, (ProperEqExtensive.encList enc xs ++ r).length = n + xs.length :=
    ⟨(ProperEqExtensive.encList enc xs ++ r).length - xs.length, by omega⟩
  unfold tl LinearChoresCLS.Codec.parseN
  rw [hn, Function.iterate_add_apply, hw, tl_iter1 val rest enc g hval hrest, tl_iter2]
  simp [List.filter_append, List.filter_map, Function.comp_def]
theorem tr_le (rest : List Bool → List Bool) (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) :
    (tr rest w).length ≤ w.length := by
  unfold tr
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
  have htr : ComputableTidilyInPolyTime (tr rest) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    unfold tr
    exact ComputableTidilyInPolyTime.cond hh (hrest.comp ComputableTidilyInPolyTime.bitsTail)
      ComputableTidilyInPolyTime.id'
  have hp := LinearChoresCLS.Codec.parseN_poly (tv val) (tr rest) htv htr (tr_le rest hshrink)
    (count := fun w : List Bool => w.length) (word := fun w => w)
    ComputableTidilyInPolyTime.length_bits ComputableTidilyInPolyTime.id'
  have hP : ComputableInPolyTime (fun w : List Bool =>
      LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList (encPair encBool encB)) Turing.MultiTapeTM.encBits) :=
    .of_tidy hp
  unfold tl
  fun_prop
end
def optV (w : List Bool) : ℕ := if w.headD false then natV w.tail + 1 else 0
def optR (w : List Bool) : List Bool := if w.headD false then natR w.tail else w.tail
def optG : Option ℕ → ℕ
  | none => 0
  | some n => n + 1
theorem optV_spec (o : Option ℕ) (r : List Bool) : optV (ProperEqExtensive.encOptNat o ++ r) = optG o := by
  cases o with
  | none => simp [optV, ProperEqExtensive.encOptNat, optG]
  | some n =>
    simp only [optV, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true, optG]
    rw [show natV (ProperEqExtensive.encNat n ++ r) = n from natV_spec n r]
theorem optR_spec (o : Option ℕ) (r : List Bool) : optR (ProperEqExtensive.encOptNat o ++ r) = r := by
  cases o with
  | none => simp [optR, ProperEqExtensive.encOptNat]
  | some n =>
    simp only [optR, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true]
    exact natR_spec n r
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
end ProperEqExtensive.FXE
namespace ProperEqExtensive.FXE
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec
theorem pnatV (n : ℕ) (r : List Bool) : natV (ProperEqExtensive.encNat n ++ r) = n := natV_spec n r
theorem pnatR (n : ℕ) (r : List Bool) : natR (ProperEqExtensive.encNat n ++ r) = r := natR_spec n r
def skipT (w : List Bool) : List Bool :=
  (tl optV optR (tl natV natR (natR (natR (natR w)))).2).2
theorem skipT_spec (T : ProperEqExtensive.TFDP) (r : List Bool) : skipT (T.enc ++ r) = r := by
  simp only [skipT, ProperEqExtensive.TFDP.enc, List.append_assoc, pnatR,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR,
    tl_spec optV optR ProperEqExtensive.encOptNat optG optV_spec optR_spec]
theorem iter_le {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (h : ∀ w, (rest w).length ≤ w.length) (k : ℕ) (acc : List β) (w : List Bool) :
    ((LinearChoresCLS.Codec.pstep val rest)^[k] (acc, w)).2.length ≤ w.length := by
  induction k generalizing acc w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _ _).trans (h w)
theorem tl_le {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) : (tl val rest w).2.length ≤ w.length := by
  unfold tl LinearChoresCLS.Codec.parseN
  simp only [List.length_tail]
  have := iter_le (tv val) (tr rest) (tr_le rest h) w.length [] w
  omega
theorem skipT_le (w : List Bool) : (skipT w).length ≤ w.length := by
  unfold skipT
  refine (tl_le _ _ optR_le _).trans ((tl_le _ _ natR_le _).trans ?_)
  exact (natR_le _).trans ((natR_le _).trans (natR_le _))
theorem flat_len_ge {α : Type} (e : α → List Bool) (L : List α) :
    L.length ≤ (L.flatMap (fun a => true :: e a)).length := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem flat_len_mem {α : Type} (e : α → List Bool) (L : List α) (a : α) (ha : a ∈ L) :
    (e a).length ≤ (L.flatMap (fun a => true :: e a)).length := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega
theorem tm_le_enc (T : ProperEqExtensive.TFDP) : T.m ≤ T.enc.length := by
  have h := flat_len_ge ProperEqExtensive.encOptNat
    (List.ofFn fun σ => (T.dec σ).map (fun j : Fin T.k => (j : ℕ)))
  simp only [List.length_ofFn] at h
  simp only [ProperEqExtensive.TFDP.enc, ProperEqExtensive.encList, List.length_append]
  omega
theorem m_le_enc (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) : (Γ.T i).m ≤ Γ.enc.length := by
  have h1 := tm_le_enc (Γ.T i)
  have h2 := flat_len_mem id (List.ofFn fun i => (Γ.T i).enc) (Γ.T i).enc
    (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [id] at h2
  simp only [ProperEqExtensive.EFG.enc, ProperEqExtensive.encList, List.length_append, id]
  omega
def pM (w : List Bool) : List ℕ := (tl natV skipT (natR w)).1
theorem encList_id_ofFn {n : ℕ} (f : Fin n → ProperEqExtensive.TFDP) :
    ProperEqExtensive.encList id (List.ofFn fun i => (f i).enc) =
      ProperEqExtensive.encList ProperEqExtensive.TFDP.enc (List.ofFn f) := by
  simp [ProperEqExtensive.encList, List.flatMap, List.map_ofFn, Function.comp_def]
theorem tm_val (T : ProperEqExtensive.TFDP) (r : List Bool) : natV (T.enc ++ r) = T.m := by
  simp only [ProperEqExtensive.TFDP.enc, List.append_assoc, pnatV]
theorem pM_spec (Γ : ProperEqExtensive.EFG) (r : List Bool) : pM (Γ.enc ++ r) = List.ofFn (fun i => (Γ.T i).m) := by
  simp only [pM, ProperEqExtensive.EFG.enc, List.append_assoc, pnatR, encList_id_ofFn,
    tl_spec natV skipT ProperEqExtensive.TFDP.enc ProperEqExtensive.TFDP.m tm_val skipT_spec,
    List.map_ofFn]
  rfl
def msC (w : List Bool) : List ℕ := (pM w).map (fun m => min w.length m)
theorem msC_spec (Γ : ProperEqExtensive.EFG) (r : List Bool) : msC (Γ.enc ++ r) = List.ofFn (fun i => (Γ.T i).m) := by
  simp only [msC, pM_spec, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp]
  exact Nat.min_eq_right ((m_le_enc Γ i).trans (by simp))
theorem take_ofFn_sum {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    ((List.ofFn f).take i).sum = ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i), f j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.sum_cons, ih (fun j => f j.succ) i]
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [Fin.val_succ]
theorem off_eq (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) :
    ((List.ofFn (fun j => (Γ.T j).m)).take i).sum = Γ.off i := by
  rw [take_ofFn_sum]
  simp only [ProperEqExtensive.EFG.off]
  rfl
theorem encRat_same : CoupledMinMaxHardness.encRat = ProperEqExtensive.encRat := by
  funext q; rfl
def gq (q : ((List Bool × List ℚ) × ℕ) × ℕ) : ℚ :=
  q.1.1.2.getD (((msC q.1.1.1).take q.1.2).sum + (q.2 + 1)) 0
def blk (p : List Bool × List ℚ) : List (List ℚ) :=
  (List.range (msC p.1).length).map (fun i =>
    (List.range ((msC p.1).getD i 0)).map (fun σ => gq ((p, i), σ)))
def prt (B : List (List ℚ)) : List Bool :=
  B.flatMap (fun b => true :: (b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q) ++ [false])) ++ [false]
def Oo (p : List Bool × List ℚ) : List Bool := prt (blk p)
def xo (Γ : ProperEqExtensive.EFG) (l : List ℚ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ℚ :=
  l.getD (Γ.off i + ((σ : ℕ) + 1)) 0
theorem range_map_ofFn {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem <;> simp
theorem blk_spec (Γ : ProperEqExtensive.EFG) (r : List Bool) (l : List ℚ) :
    blk (Γ.enc ++ r, l) = List.ofFn (fun i : Fin Γ.n => List.ofFn (fun σ : Fin (Γ.T i).m =>
      xo Γ l i σ)) := by
  simp only [blk, msC_spec, List.length_ofFn, range_map_ofFn]
  congr 1
  funext i
  have hg : (List.ofFn fun j => (Γ.T j).m).getD i 0 = (Γ.T i).m := by
    simp [List.getD_eq_getElem?_getD]
  rw [hg]
  congr 1
  funext σ
  simp only [gq, msC_spec, off_eq, xo]
theorem prt_ofFn {n : ℕ} (m : Fin n → ℕ) (g : ∀ i, Fin (m i) → ℚ) :
    prt (List.ofFn (fun i => List.ofFn (g i))) =
      ProperEqExtensive.encList id (List.ofFn fun i => ProperEqExtensive.encRatVec (g i)) := by
  simp only [prt, ProperEqExtensive.encList, ProperEqExtensive.encRatVec, encRat_same, id,
    List.flatMap, List.map_ofFn]
  congr 3
  funext i
  simp [Function.comp_def, List.map_ofFn]
theorem Oo_spec (Γ : ProperEqExtensive.EFG) (r : List Bool) (l : List ℚ) :
    Oo (Γ.enc ++ r, l) = Γ.encProfile (xo Γ l) := by
  rw [Oo, blk_spec, prt_ofFn]
  rfl
theorem pratV (q : ℚ) (r : List Bool) : ratV (ProperEqExtensive.encRat q ++ r) = q := ratV_spec q r
theorem pratR (q : ℚ) (r : List Bool) : ratR (ProperEqExtensive.encRat q ++ r) = r := ratR_spec q r
theorem pZ_spec {N : ℕ} (z : Fin N → ℚ) : (tl ratV ratR (ProperEqExtensive.encRatVec z)).1 = List.ofFn z := by
  have := tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR (List.ofFn z) []
  rw [List.append_nil] at this
  simp only [ProperEqExtensive.encRatVec, this, List.map_id]
end ProperEqExtensive.FXE
namespace ProperEqExtensive.FXE
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec
abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
theorem skipT_pt : ComputableTidilyInPolyTime skipT Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h1 := tl_pt natV natR natV_tidy natR_tidy natR_le
  have h2 := tl_pt optV optR optV_tidy optR_tidy optR_le
  have hr : ComputableInPolyTime natR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := .of_tidy natR_tidy
  have : ComputableInPolyTime skipT Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    have h3 := ComputableInPolyTime.snd' (h2.comp (ComputableInPolyTime.snd' (h1.comp (hr.comp (hr.comp hr)))))
    exact h3
  exact this.tidy
theorem pM_pt : ComputableInPolyTime pM Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
  have h1 := tl_pt natV skipT natV_tidy skipT_pt skipT_le
  have hr : ComputableInPolyTime natR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := .of_tidy natR_tidy
  exact ComputableInPolyTime.fst' (h1.comp hr)
theorem msC_pt : ComputableInPolyTime msC Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList encUnary) := by
  have h := pM_pt
  unfold msC
  fun_prop
theorem sumU_pt : ComputableInPolyTime (fun L : List ℕ => L.sum) (Turing.MultiTapeTM.encList encUnary)
    Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun L : List ℕ => L.map (fun n => n)) (Turing.MultiTapeTM.encList encUnary)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have h2 := (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.binary_sum).comp h1
  have he : (List.sum ∘ fun L : List ℕ => List.map (fun n => n) L) = fun L : List ℕ => L.sum := by
    funext L; simp
  rw [he] at h2
  exact h2
abbrev EG : ((List Bool × List ℚ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair Turing.MultiTapeTM.encBits EQ) encUnary) encUnary
theorem gq_pt : ComputableInPolyTime gq EG Encoding.encRat := by
  have hm := msC_pt
  have hs := sumU_pt
  have hi : ComputableInPolyTime (fun q : ((List Bool × List ℚ) × ℕ) × ℕ =>
      ((msC q.1.1.1).take q.1.2).sum + (q.2 + 1)) EG Turing.MultiTapeTM.encNat := by
    have a1 : ComputableInPolyTime (fun q : ((List Bool × List ℚ) × ℕ) × ℕ => (msC q.1.1.1).take q.1.2) EG
        (Turing.MultiTapeTM.encList encUnary) := by fun_prop
    have a2 := hs.comp a1
    have a0 : ComputableInPolyTime (fun q : ((List Bool × List ℚ) × ℕ) × ℕ => q.2 + 1) EG encUnary := by
      fun_prop
    have a3 : ComputableInPolyTime (fun q : ((List Bool × List ℚ) × ℕ) × ℕ => q.2 + 1) EG
        Turing.MultiTapeTM.encNat :=
      ComputableInPolyTime.unary_to_binary.comp a0
    exact .of_tidy (ComputableTidilyInPolyTime.binary_add' a2.tidy a3.tidy)
  have hl : ComputableInPolyTime (fun q : ((List Bool × List ℚ) × ℕ) × ℕ => q.1.1.2) EG EQ := by fun_prop
  exact ComputableInPolyTime.listGetD_binary (encA := Encoding.encRat) (encL := EQ) (0 : ℚ) hl hi
theorem blk_pt : ComputableInPolyTime blk (encPair Turing.MultiTapeTM.encBits EQ)
    (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat)) := by
  have hm := msC_pt
  have hg := gq_pt
  unfold blk
  fun_prop
theorem prt_pt : ComputableInPolyTime prt (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat))
    Turing.MultiTapeTM.encBits := by
  have he := encRat_poly
  have hin : ComputableInPolyTime (fun b : List ℚ => b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q) ++ [false])
      EQ Turing.MultiTapeTM.encBits := by
    have h0 : ComputableInPolyTime (fun b : List ℚ => b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q))
        EQ Turing.MultiTapeTM.encBits := by
      apply ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ q => true :: CoupledMinMaxHardness.encRat q)
        ComputableInPolyTime.id'
      fun_prop
    fun_prop
  have h0 : ComputableInPolyTime (fun B : List (List ℚ) =>
      B.flatMap (fun b => true :: (b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q) ++ [false])))
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat)) Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (enc := EQ)
      (f := fun (_ : List (List ℚ)) (b : List ℚ) => true :: (b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q) ++ [false]))
      ComputableInPolyTime.id'
    have h5 := hin.comp (ComputableInPolyTime.snd (Turing.MultiTapeTM.encList EQ) EQ)
    fun_prop
  unfold prt
  fun_prop
theorem Oo_pt : ComputableInPolyTime Oo (encPair Turing.MultiTapeTM.encBits EQ) Turing.MultiTapeTM.encBits :=
  prt_pt.comp blk_pt
def hF (p : List Bool × List Bool) : List Bool := Oo (p.1, (tl ratV ratR p.2).1)
theorem hF_pt : ComputableInPolyTime hF (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits := by
  have h1 := tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le
  have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => (tl ratV ratR p.2).1)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) EQ :=
    ComputableInPolyTime.fst' (h1.comp (ComputableInPolyTime.snd _ _))
  have h3 : ComputableInPolyTime (fun p : List Bool × List Bool => (p.1, (tl ratV ratR p.2).1))
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (encPair Turing.MultiTapeTM.encBits EQ) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.fst _ _) h2
  exact Oo_pt.comp h3
end ProperEqExtensive.FXE
namespace ProperEqExtensive.FXE
theorem off_succ (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) :
    Γ.off i + (Γ.T i).m = ∑ j ∈ Finset.univ.filter (fun j : Fin Γ.n => j ≤ i), (Γ.T j).m := by
  rw [ProperEqExtensive.EFG.off, ← Finset.sum_erase_add _ _ (by simp : i ∈ Finset.univ.filter (fun j : Fin Γ.n => j ≤ i))]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp [lt_iff_le_and_ne, and_comm]
theorem off_add_le (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) : Γ.off i + (Γ.T i).m ≤ Γ.dim := by
  rw [off_succ, ProperEqExtensive.EFG.dim]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
theorem off_mono (Γ : ProperEqExtensive.EFG) (i j : Fin Γ.n) (h : i < j) : Γ.off i + (Γ.T i).m ≤ Γ.off j := by
  rw [off_succ, ProperEqExtensive.EFG.off]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_le_of_lt hk h
theorem idx_inj (Γ : ProperEqExtensive.EFG) (i j : Fin Γ.n) (σ : Fin (Γ.T i).m) (τ : Fin (Γ.T j).m)
    (h : Γ.off i + (σ : ℕ) = Γ.off j + (τ : ℕ)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := off_mono Γ i j hij; have := σ.2; omega
  · exact hij
  · have := off_mono Γ j i hij; have := τ.2; omega
def eI (Γ : ProperEqExtensive.EFG) (N : ℕ) (hN : Γ.dim + 1 ≤ N) (s : Σ i : Fin Γ.n, Fin (Γ.T i).m) : Fin N :=
  ⟨Γ.off s.1 + ((s.2 : ℕ) + 1), by have := off_add_le Γ s.1; have := s.2.2; omega⟩
theorem eI_inj (Γ : ProperEqExtensive.EFG) (N : ℕ) (hN : Γ.dim + 1 ≤ N) : Function.Injective (eI Γ N hN) := by
  rintro ⟨i, σ⟩ ⟨j, τ⟩ h
  have h' : Γ.off i + (σ : ℕ) = Γ.off j + (τ : ℕ) := by
    have := congrArg Fin.val h
    simp only [eI] at this
    omega
  have hij := idx_inj Γ i j σ τ h'
  subst hij
  have : σ = τ := Fin.ext (by omega)
  subst this
  rfl
theorem lip (Γ : ProperEqExtensive.EFG) (N : ℕ) (x : Fin N → ℚ) (hN : Γ.dim + 1 ≤ N) (xs : Fin N → ℝ) :
    Γ.profDist (Γ.ofRat (xo Γ (List.ofFn x))) (Γ.unflat (ProperEqExtensive.Circuit.extend xs)) ≤
      ProperEqExtensive.eucDist (fun k => (x k : ℝ)) xs := by
  unfold ProperEqExtensive.EFG.profDist ProperEqExtensive.eucDist
  apply Real.sqrt_le_sqrt
  let F : Fin N → ℝ := fun k => ((x k : ℝ) - xs k) ^ 2
  have hterm : ∀ (i : Fin Γ.n) (σ : Fin (Γ.T i).m),
      (Γ.ofRat (xo Γ (List.ofFn x)) i σ - Γ.unflat (ProperEqExtensive.Circuit.extend xs) i σ) ^ 2 =
        F (eI Γ N hN ⟨i, σ⟩) := by
    intro i σ
    have hk : Γ.off i + ((σ : ℕ) + 1) < N := (eI Γ N hN ⟨i, σ⟩).2
    have h1 : xo Γ (List.ofFn x) i σ = x ⟨Γ.off i + ((σ : ℕ) + 1), hk⟩ := by
      simp [xo, List.getD_eq_getElem?_getD, hk]
    have h2 : Γ.unflat (ProperEqExtensive.Circuit.extend xs) i σ = xs ⟨Γ.off i + ((σ : ℕ) + 1), hk⟩ := by
      simp only [ProperEqExtensive.EFG.unflat, ProperEqExtensive.Circuit.extend]
      have he : 1 + Γ.off i + (σ : ℕ) = Γ.off i + ((σ : ℕ) + 1) := by omega
      rw [he, dif_pos hk]
    simp only [ProperEqExtensive.EFG.ofRat, h1, h2, F, eI]
  simp_rw [hterm]
  rw [← Fintype.sum_sigma (fun s : Σ i : Fin Γ.n, Fin (Γ.T i).m => F (eI Γ N hN s))]
  rw [← Finset.sum_image (f := F) (fun a _ b _ hab => eI_inj Γ N hN hab)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun k => sq_nonneg _)
end ProperEqExtensive.FXE
open ProperEqExtensive in
theorem solution : ∃ P' : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable P' ∧
    ∀ (Γ : EFG) (δ : ℚ) (N : ℕ) (x : Fin N → ℚ), Γ.dim + 1 ≤ N →
      ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
        P' (pairCode (Γ.enc ++ encRat δ) (encRatVec x)) = Γ.encProfile xq ∧
        ∀ xs : Fin N → ℝ, Γ.profDist (Γ.ofRat xq) (Γ.unflat (Circuit.extend xs)) ≤
          eucDist (fun k => (x k : ℝ)) xs := by
  obtain ⟨g, hg, hgs⟩ := NadlerCLS.decoder_of_clib FXE.hF FXE.hF_pt
  refine ⟨g, hg, fun Γ δ N x hN => ⟨FXE.xo Γ (List.ofFn x), ?_, fun xs => FXE.lip Γ N x hN xs⟩⟩
  have hpc : pairCode (Γ.enc ++ encRat δ) (encRatVec x) =
      (Γ.enc ++ encRat δ).map (some ∘ Sum.inl) ++ none :: (encRatVec x).map (some ∘ Sum.inr) := rfl
  rw [hpc, hgs]
  show FXE.Oo (Γ.enc ++ encRat δ, (FXE.tl CoupledMinMaxHardness.Codec.ratV CoupledMinMaxHardness.Codec.ratR (encRatVec x)).1) = _
  rw [FXE.pZ_spec, FXE.Oo_spec]
