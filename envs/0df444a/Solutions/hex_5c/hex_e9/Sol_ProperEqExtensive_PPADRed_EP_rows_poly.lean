-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.EP.rows_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:06:20.896809+00:00
-- url     : https://prove2.me/submissions/4ab5e77c-f615-4d09-a206-a6937ef0e6fb

import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

section
namespace ProperEqExtensive.PPADRed.EPO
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

end ProperEqExtensive.PPADRed.EPO
end

section
namespace ProperEqExtensive.PPADRed.EPO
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

theorem pM_spec (Γ : ProperEqExtensive.EFG) : pM Γ.enc = List.ofFn (fun i => (Γ.T i).m) := by
  simp only [pM, ProperEqExtensive.EFG.enc, List.append_assoc, pnatR, encList_id_ofFn,
    tl_spec natV skipT ProperEqExtensive.TFDP.enc ProperEqExtensive.TFDP.m tm_val skipT_spec,
    List.map_ofFn]
  rfl

def msC (w : List Bool) : List ℕ := (pM w).map (fun m => min w.length m)

theorem msC_spec (Γ : ProperEqExtensive.EFG) : msC Γ.enc = List.ofFn (fun i => (Γ.T i).m) := by
  simp only [msC, pM_spec, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp]
  exact Nat.min_eq_right (m_le_enc Γ i)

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

def qB (w : List Bool) : ℕ := 2 ^ ((w.length + 10) ^ 3)

def gq (q : ((List Bool × List ℚ) × ℕ) × ℕ) : ℚ :=
  ratRound (q.1.1.2.getD (((msC q.1.1.1).take q.1.2).sum + q.2) 0) (qB q.1.1.1)

def blk (p : List Bool × List ℚ) : List (List ℚ) :=
  (List.range (msC p.1).length).map (fun i =>
    (List.range ((msC p.1).getD i 0)).map (fun σ => gq ((p, i), σ)))

def prt (B : List (List ℚ)) : List Bool :=
  B.flatMap (fun b => true :: (b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q) ++ [false])) ++ [false]

def Oo (p : List Bool × List ℚ) : List Bool := prt (blk p)

theorem range_map_ofFn {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem <;> simp

theorem blk_spec (Γ : ProperEqExtensive.EFG) (l : List ℚ) :
    blk (Γ.enc, l) = List.ofFn (fun i : Fin Γ.n => List.ofFn (fun σ : Fin (Γ.T i).m =>
      Ext.extOut Γ l i σ)) := by
  simp only [blk, msC_spec, List.length_ofFn, range_map_ofFn]
  congr 1
  funext i
  have hg : (List.ofFn fun j => (Γ.T j).m).getD i 0 = (Γ.T i).m := by
    simp [List.getD_eq_getElem?_getD]
  rw [hg]
  congr 1
  funext σ
  simp only [gq, msC_spec, off_eq, Ext.extOut, qB, Ext.qBound]

theorem prt_ofFn {n : ℕ} (m : Fin n → ℕ) (g : ∀ i, Fin (m i) → ℚ) :
    prt (List.ofFn (fun i => List.ofFn (g i))) =
      ProperEqExtensive.encList id (List.ofFn fun i => ProperEqExtensive.encRatVec (g i)) := by
  simp only [prt, ProperEqExtensive.encList, ProperEqExtensive.encRatVec, encRat_same, id,
    List.flatMap, List.map_ofFn]
  congr 3
  funext i
  simp [Function.comp_def, List.map_ofFn]

theorem Oo_spec (Γ : ProperEqExtensive.EFG) (l : List ℚ) :
    Oo (Γ.enc, l) = Γ.encProfile (Ext.extOut Γ l) := by
  rw [Oo, blk_spec, prt_ofFn]
  rfl

end ProperEqExtensive.PPADRed.EPO
end

section
namespace ProperEqExtensive.PPADRed.EPO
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

theorem qB_pt : ComputableInPolyTime qB Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun w : List Bool => (w.length + 10) ^ 3) Turing.MultiTapeTM.encBits encUnary := by
    fun_prop
  exact ComputableInPolyTime.binary_two_pow.comp h1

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

end ProperEqExtensive.PPADRed.EPO
end

section
namespace ProperEqExtensive
namespace ALG

abbrev Data := ℕ × List ℕ × List ℕ × List ℚ

def valS (us : List ℚ) (s : List Bool) : ℚ :=
  (((List.range us.length).filter (fun i => s.getD i false)).map (fun i => us.getD i 0)).sum

def bestOf (us : List ℚ) (S : List (List Bool)) (as : List ℕ) : ℕ :=
  (as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤ valS us (S.getD a []))))).getD 0

def Sstep (p : List ℚ × List (List ℕ) × List (List ℕ)) (S : List (List Bool)) :
    List (List Bool) :=
  (List.range p.1.length).map (fun τ => (List.range p.1.length).map (fun i =>
    i == τ || (p.2.2.getD τ []).any (fun j =>
      (S.getD (bestOf p.1 S (p.2.1.getD j [])) []).getD i false)))

def Astep (p : ℕ × List ℕ) (A : List (List Bool)) : List (List Bool) :=
  (List.range p.2.length).map (fun σ => (List.range p.2.length).map (fun i =>
    i == σ || (σ != p.1 && (A.getD (p.2.getD σ 0) []).getD i false)))

def Xstep (p : ℕ × List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ))) (X : List (List (Bool × ℕ))) :
    List (List (Bool × ℕ)) :=
  p.2.map (fun t => if t.1 == p.1 then [(false, 0)] else
    if t.2.2.1 then X.getD t.2.1 [] ++ t.2.2.2.2 else [(false, 2 * t.2.2.2.1)])

section
variable (d : Data)

def M : ℕ := d.2.2.2.length
def K : ℕ := d.2.1.length
def decOf (σ : ℕ) : ℕ := d.2.2.1.getD σ 0
def parOf (j : ℕ) : ℕ := d.2.1.getD j 0
def actsL : List (List ℕ) :=
  (List.range (K d)).map (fun j => (List.range (M d)).filter (fun a => decOf d a == j + 1))
def kidsJ : List (List ℕ) :=
  (List.range (M d)).map (fun τ => (List.range (K d)).filter (fun j => parOf d j == τ))
def pseqL : List ℕ :=
  (List.range (M d)).map (fun σ => if decOf d σ = 0 then σ else parOf d (decOf d σ - 1))

def Sf : List (List Bool) := (Sstep (d.2.2.2, actsL d, kidsJ d))^[M d] []
def Wv (τ : ℕ) : ℚ := valS d.2.2.2 ((Sf d).getD τ [])
def bestF (j : ℕ) : ℕ := bestOf d.2.2.2 (Sf d) ((actsL d).getD j [])
def Af : List (List Bool) := (Astep (d.1, pseqL d))^[M d] []
def anc (σ i : ℕ) : Bool := ((Af d).getD σ []).getD i false
def dv (i : ℕ) : ℚ := if decOf d i = 0 then 0 else Wv d (bestF d (decOf d i - 1)) - Wv d i
def Ust (σ : ℕ) : ℚ := Wv d d.1 - (((List.range (M d)).filter (anc d σ)).map (dv d)).sum
def hh (σ : ℕ) : ℕ := ((List.range (M d)).filter (fun i => anc d σ i && i != σ)).length
def ltK (τ σ : ℕ) : Bool :=
  decide (Ust d σ < Ust d τ) || (!decide (Ust d τ < Ust d σ) &&
    (decide (hh d τ < hh d σ) || (decide (hh d τ = hh d σ) && decide (τ < σ))))
def kk (σ : ℕ) : ℕ := ((List.range (M d)).filter (fun τ => ltK d τ σ)).length
def isBest (σ : ℕ) : Bool := decOf d σ != 0 && bestF d (decOf d σ - 1) == σ
def negs (σ : ℕ) : List (Bool × ℕ) :=
  (((actsL d).getD (decOf d σ - 1) []).filter (· != σ)).map (fun b => (true, 2 * kk d b))
def info : List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ)) :=
  (List.range (M d)).map (fun σ => (σ, (pseqL d).getD σ 0, isBest d σ, kk d σ, negs d σ))
def Xf : List (List (Bool × ℕ)) := (Xstep (d.1, info d))^[M d] []

end

def termQ (t : Bool × ℕ) : ℚ × ℕ := (if t.1 then -1 else 1, t.2)

def decN {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some j => j.val + 1

def dataOf (T : TFDP) (u : Fin T.m → ℚ) : Data :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => decN (T.dec σ)),
    List.ofFn u)

end ALG
end ProperEqExtensive
end

section
namespace ALGP
open Turing.MultiTapeTM
open ProperEqExtensive.ALG

abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
abbrev ES : List (List Bool) ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
abbrev EL : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList encUnary
abbrev ELL : List (List ℕ) ↪ List Bool := Turing.MultiTapeTM.encList EL
abbrev PS := List ℚ × List (List ℕ) × List (List ℕ)
abbrev EPS : PS ↪ List Bool := encPair EQ (encPair ELL ELL)
abbrev DE : Data ↪ List Bool := encPair encUnary (encPair EL (encPair EL EQ))
abbrev ET : Bool × ℕ ↪ List Bool := encPair encBool encUnary
abbrev ETL : List (Bool × ℕ) ↪ List Bool := Turing.MultiTapeTM.encList ET
abbrev EIt : ℕ × ℕ × Bool × ℕ × List (Bool × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBool (encPair encUnary ETL)))
abbrev EI : List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ)) ↪ List Bool := Turing.MultiTapeTM.encList EIt
abbrev EX : List (List (Bool × ℕ)) ↪ List Bool := Turing.MultiTapeTM.encList ETL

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

theorem isBest_pt : ComputableInPolyTime (fun p : Data × ℕ => isBest p.1 p.2) (encPair DE encUnary)
    encBool := by
  unfold isBest; fun_prop

@[fun_prop]
theorem isBest_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => isBest (d x) (i x)) e encBool := by
  have h1 := isBest_pt.comp (hd.prod hi)
  exact h1

theorem negs_pt : ComputableInPolyTime (fun p : Data × ℕ => negs p.1 p.2) (encPair DE encUnary)
    ETL := by
  unfold negs; fun_prop

@[fun_prop]
theorem negs_pt' {d : α → Data} {i : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => negs (d x) (i x)) e ETL := by
  have h1 := negs_pt.comp (hd.prod hi)
  exact h1

theorem info_pt : ComputableInPolyTime info DE EI := by
  unfold info; fun_prop

theorem Xstep_pt : ComputableInPolyTime
    (fun q : (ℕ × List (ℕ × ℕ × Bool × ℕ × List (Bool × ℕ))) × List (List (Bool × ℕ)) =>
      Xstep q.1 q.2) (encPair (encPair encUnary EI) EX) EX := by
  unfold Xstep; fun_prop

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

theorem info_facts (d : Data) : ∀ t ∈ info d, t.2.2.2.1 ≤ M d ∧ t.2.2.2.2.length ≤ M d ∧
    ∀ s ∈ t.2.2.2.2, s.2 ≤ 2 * M d := by
  intro t ht
  simp only [info, List.mem_map, List.mem_range] at ht
  obtain ⟨σ, _, rfl⟩ := ht
  refine ⟨kk_le d σ, ?_, ?_⟩
  · simp only [negs, List.length_map]
    exact (List.length_filter_le _ _).trans (acts_len d _)
  · intro s hs
    simp only [negs, List.mem_map] at hs
    obtain ⟨b, _, rfl⟩ := hs
    have := kk_le d b
    simp only; omega

theorem Xf_pt : ComputableInPolyTime Xf DE EX := by
  have hpar : ComputableInPolyTime (fun d : Data => (d.1, info d)) DE (encPair encUnary EI) := by
    have := info_pt
    fun_prop
  have hc : ComputableInPolyTime (fun d : Data => M d) DE encUnary := by unfold M; fun_prop
  have hsz : PolyBounded (fun d : Data => (DE d).length)
      (fun d => M d * (2 * ((M d * M d + 1) * (2 * (3 + 2 * M d) + 1)) + 1)) := by
    have hM : PolyBounded (fun d : Data => (DE d).length) (fun d => M d) :=
      PolyBounded.self.mono (fun d => M_le d)
    exact hM.mul (((PolyBounded.const 2).mul (((hM.mul hM).add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul ((PolyBounded.const 3).add ((PolyBounded.const 2).mul hM))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have key := ComputableTidilyInPolyTime.iterateWith_spec (encState := EX) hpar.tidy hc.tidy
    (init := fun _ => ([] : List (List (Bool × ℕ)))) (ComputableTidilyInPolyTime.const _) Xstep_pt.tidy
    (fun d i X => X.length ≤ M d ∧ ∀ l ∈ X, l.length ≤ i * M d + 1 ∧ ∀ t ∈ l, t.2 ≤ 2 * M d)
    (fun d => by simp) (fun d i X _ hX => by
      refine ⟨by simp [Xstep, info], ?_⟩
      intro l hl
      simp only [Xstep, List.mem_map] at hl
      obtain ⟨t, ht, rfl⟩ := hl
      obtain ⟨f1, f2, f3⟩ := info_facts d t ht
      split_ifs
      · simp
      · have hg : ((X.getD t.2.1 []).length ≤ i * M d + 1) ∧
            ∀ s ∈ X.getD t.2.1 [], s.2 ≤ 2 * M d := by
          rw [List.getD_eq_getElem?_getD]
          cases h : X[t.2.1]? with
          | none => simp
          | some l => exact hX.2 l (List.mem_of_getElem? h)
        refine ⟨?_, ?_⟩
        · rw [List.length_append]; nlinarith [hg.1]
        · intro s hs
          rcases List.mem_append.1 hs with hs | hs
          · exact hg.2 s hs
          · exact f3 s hs
      · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq]
        exact ⟨by omega, by omega⟩)
    hsz (fun d i X hi hX => by
      have hl : ∀ l ∈ X, (ETL l).length ≤ (M d * M d + 1) * (2 * (3 + 2 * M d) + 1) := by
        intro l hl
        have := encList_len_le ET l (3 + 2 * M d) (fun t ht => by
          have := (hX.2 l hl).2 t ht
          simp only [ET, encPair_apply, List.length_append, length_frame, encBool_apply,
            encUnary_apply, List.length_replicate, List.length_cons, List.length_nil]
          omega)
        refine this.trans (Nat.mul_le_mul_right _ ?_)
        have := (hX.2 l hl).1
        have : i * M d ≤ M d * M d := Nat.mul_le_mul_right _ hi
        omega
      have := encList_len_le ETL X _ hl
      exact this.trans (Nat.mul_le_mul_right _ hX.1))
  exact .of_tidy key.1

end

end ALGP
end

section
namespace ALGP
open Turing.MultiTapeTM
open ProperEqExtensive.ALG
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

def pA (w : List Bool) : List Bool := natR (natR w)
def pP1 (w : List Bool) : List ℕ × List Bool := tl natV natR (natR (pA w))
def pP2 (w : List Bool) : List ℕ × List Bool := tl optV optR (pP1 w).2
def pUs (w : List Bool) : List ℚ := (tl ratV ratR (pP2 w).2).1

def parseD (w : List Bool) : Data :=
  (min (pUs w).length (natV (pA w)), (pP1 w).1.map (fun p => min (pUs w).length p),
    (pP2 w).1.map (fun o => min ((pP1 w).1.length + 1) o), pUs w)

abbrev ELN : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat

theorem pA_pt : ComputableInPolyTime pA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  .of_tidy (by unfold pA; exact natR_tidy.comp natR_tidy)

theorem pP1_pt : ComputableInPolyTime pP1 Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt natV natR natV_tidy natR_tidy natR_le
  have h2 := h.comp (ComputableInPolyTime.of_tidy natR_tidy |>.comp pA_pt)
  exact h2

theorem pP2_pt : ComputableInPolyTime pP2 Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt optV optR optV_tidy optR_tidy optR_le
  have h2 := h.comp (ComputableInPolyTime.snd' pP1_pt)
  exact h2

theorem pUs_pt : ComputableInPolyTime pUs Turing.MultiTapeTM.encBits EQ := by
  have h := tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le
  have h2 := ComputableInPolyTime.fst' (h.comp (ComputableInPolyTime.snd' pP2_pt))
  exact h2

attribute [local irreducible] pA pP1 pP2 pUs natV tl

theorem parseD_pt : ComputableInPolyTime parseD Turing.MultiTapeTM.encBits DE := by
  have h1 := pA_pt
  have h2 := pP1_pt
  have h3 := pP2_pt
  have h4 := pUs_pt
  have h5 : ComputableInPolyTime (fun w => natV (pA w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := (ComputableInPolyTime.of_tidy natV_tidy).comp pA_pt
  unfold parseD
  fun_prop

theorem pnatV (n : ℕ) (r : List Bool) : natV (ProperEqExtensive.encNat n ++ r) = n := natV_spec n r
theorem pnatR (n : ℕ) (r : List Bool) : natR (ProperEqExtensive.encNat n ++ r) = r := natR_spec n r
theorem pratV (q : ℚ) (r : List Bool) : ratV (ProperEqExtensive.encRat q ++ r) = q := ratV_spec q r
theorem pratR (q : ℚ) (r : List Bool) : ratR (ProperEqExtensive.encRat q ++ r) = r := ratR_spec q r

theorem parseD_spec (T : ProperEqExtensive.TFDP) (u : Fin T.m → ℚ) :
    parseD (T.enc ++ ProperEqExtensive.encRatVec u) = dataOf T u := by
  have hU : tl ratV ratR (ProperEqExtensive.encList ProperEqExtensive.encRat (List.ofFn u)) =
      (List.ofFn u, []) := by
    simpa using tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR (List.ofFn u) []
  simp only [ProperEqExtensive.TFDP.enc, ProperEqExtensive.encRatVec, List.append_assoc, parseD,
    pUs, pP2, pP1, pA, pnatR, pnatV,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR,
    tl_spec optV optR ProperEqExtensive.encOptNat optG optV_spec optR_spec, hU, List.map_id,
    List.length_ofFn, List.map_ofFn, dataOf]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Nat.min_eq_right T.root.2.le
  · simp only
    congr 1
    funext j
    exact Nat.min_eq_right (T.parent j).2.le
  · simp only
    congr 1
    funext σ
    simp only [Function.comp]
    cases T.dec σ with
    | none => simp [optG, decN]
    | some j => simp [optG, decN]

def termB (t : Bool × ℕ) : List Bool :=
  true :: ((if t.1 then ProperEqExtensive.encRat (-1) else ProperEqExtensive.encRat 1) ++
    ProperEqExtensive.encNat t.2)
def rowB (l : List (Bool × ℕ)) : List Bool := l.flatMap termB ++ [false]
def outB (X : List (List (Bool × ℕ))) : List Bool := X.flatMap (fun l => true :: rowB l) ++ [false]

theorem outB_eq (X : List (List (Bool × ℕ))) :
    outB X = ProperEqExtensive.encList ProperEqExtensive.encPolyTerms (X.map (List.map termQ)) := by
  simp only [outB, rowB, ProperEqExtensive.encList, ProperEqExtensive.encPolyTerms, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro l _
  congr 2
  apply List.flatMap_congr
  intro t _
  rcases t with ⟨_ | _, n⟩ <;> simp [termB, termQ]

theorem nat_tp : ComputableTidilyInPolyTime ProperEqExtensive.encNat Turing.MultiTapeTM.encNat
    Turing.MultiTapeTM.encBits :=
  ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame fun _ => rfl)

theorem termB_pt : ComputableInPolyTime termB ET Turing.MultiTapeTM.encBits := by
  have h1 : ComputableInPolyTime (fun t : Bool × ℕ => ProperEqExtensive.encNat t.2) ET
      Turing.MultiTapeTM.encBits :=
    .of_tidy (nat_tp.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.snd _ _)))
  unfold termB
  fun_prop

theorem rowB_pt : ComputableInPolyTime rowB ETL Turing.MultiTapeTM.encBits := by
  have h := termB_pt
  have h2 : ComputableInPolyTime (fun l : List (Bool × ℕ) => l.flatMap termB) ETL
      Turing.MultiTapeTM.encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ t => termB t)
      ComputableInPolyTime.id' (by fun_prop)
  unfold rowB
  fun_prop

theorem outB_pt : ComputableInPolyTime outB EX Turing.MultiTapeTM.encBits := by
  have h := rowB_pt
  have h2 : ComputableInPolyTime (fun X : List (List (Bool × ℕ)) => X.flatMap (fun l => true :: rowB l)) EX
      Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ l => true :: rowB l)
      ComputableInPolyTime.id'
    fun_prop
  unfold outB
  fun_prop

def algA (w : List Bool) : List Bool := outB (Xf (parseD w))

theorem algA_pt : ComputableInPolyTime algA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h := outB_pt.comp (Xf_pt.comp parseD_pt)
  exact h

end ALGP
end

section
open Classical

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega

theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)

theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)

theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih

theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this

def face (σ : Fin T.m) : Set (Fin T.m → ℝ) := {x | x ∈ T.seqPoly ∧ x σ = 1}

theorem l41a_ustar_eq (u : Fin T.m → ℝ) (σ : Fin T.m) :
    T.ustar u σ = sSup ((fun x => ip u x) '' face T σ) := rfl

theorem l41a_ip_le (u : Fin T.m → ℝ) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x ≤ ∑ k, |u k| := by
  unfold ip
  apply Finset.sum_le_sum
  intro k _
  have h0 := hx.2.2 k
  have h1 := l41a_le_one T hx k
  calc u k * x k ≤ |u k * x k| := le_abs_self _
    _ = |u k| * x k := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |u k| * 1 := by gcongr
    _ = |u k| := mul_one _

theorem l41a_bdd (u : Fin T.m → ℝ) (σ : Fin T.m) :
    BddAbove ((fun x => ip u x) '' face T σ) := by
  refine ⟨∑ k, |u k|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact l41a_ip_le T u hx.1

noncomputable def l41a_x (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  match h : T.dec τ with
  | none => 1
  | some j => if τ = a j then l41a_x a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_x_none (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m}
    (h : T.dec τ = none) : l41a_x T a w τ = 1 := by
  rw [l41a_x]; split <;> simp_all

theorem l41a_x_some (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : l41a_x T a w τ =
      if τ = a j then l41a_x T a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ := by
  rw [l41a_x]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

theorem l41a_x_root (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) : l41a_x T a w T.root = 1 :=
  l41a_x_none T a w ((T.dec_eq_none_iff _).2 rfl)

theorem l41a_x_flow (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (j : Fin T.k) : l41a_x T a w (T.parent j) = ∑ σ ∈ T.acts j, l41a_x T a w σ := by
  rw [← Finset.add_sum_erase _ _ (ha j)]
  rw [l41a_x_some T a w ((l41a_mem_acts T).1 (ha j)), if_pos rfl]
  have : ∀ b ∈ (T.acts j).erase (a j), l41a_x T a w b = w b := by
    intro b hb
    rw [l41a_x_some T a w ((l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb)),
      if_neg (Finset.ne_of_mem_erase hb)]
  rw [Finset.sum_congr rfl this]
  ring

theorem l41a_x_mem (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (hnn : ∀ τ, 0 ≤ l41a_x T a w τ) : l41a_x T a w ∈ T.seqPoly :=
  ⟨l41a_x_root T a w, l41a_x_flow T a ha w, hnn⟩

theorem l41a_pure_nonneg (c : Fin T.k → Fin T.m) (τ : Fin T.m) : 0 ≤ l41a_x T c 0 τ := by
  match h : T.dec τ with
  | none => rw [l41a_x_none T c 0 h]; norm_num
  | some j =>
    rw [l41a_x_some T c 0 h]
    split_ifs
    · simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact l41a_pure_nonneg c (T.parent j)
    · simp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def l41a_choice (σ : Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ b ∈ T.acts j, T.Anc b σ then h.choose else (T.actions_nonempty j).choose

theorem l41a_choice_mem (σ : Fin T.m) (j : Fin T.k) : l41a_choice T σ j ∈ T.acts j := by
  unfold l41a_choice
  split_ifs with h
  · exact h.choose_spec.1
  · exact (l41a_mem_acts T).2 (T.actions_nonempty j).choose_spec

theorem l41a_pure_path (σ τ : Fin T.m) (hτ : T.Anc τ σ) : l41a_x T (l41a_choice T σ) 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    have hex : ∃ b ∈ T.acts j, T.Anc b σ := ⟨τ, hτa, hτ⟩
    have hc : τ = l41a_choice T σ j := by
      unfold l41a_choice
      rw [dif_pos hex]
      exact l41a_act_unique T hτa hex.choose_spec.1 hτ hex.choose_spec.2
    rw [if_pos hc]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact l41a_pure_path σ (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_face_nonempty (σ : Fin T.m) : (face T σ).Nonempty :=
  ⟨l41a_x T (l41a_choice T σ) 0,
    l41a_x_mem T _ (l41a_choice_mem T σ) 0 (l41a_pure_nonneg T _),
    l41a_pure_path T σ σ Relation.ReflTransGen.refl⟩

theorem l41a_face_sub {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    face T b ⊆ face T (T.parent j) := by
  rintro x ⟨hx, hxb⟩
  refine ⟨hx, le_antisymm (l41a_le_one T hx _) ?_⟩
  rw [← hxb]
  exact l41a_le_parent T hx ((l41a_mem_acts T).1 hb)

theorem l41a_ustar_le_parent (u : Fin T.m → ℝ) {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    T.ustar u b ≤ T.ustar u (T.parent j) := by
  rw [l41a_ustar_eq, l41a_ustar_eq]
  exact csSup_le_csSup (l41a_bdd T u _) ((l41a_face_nonempty T b).image _)
    (Set.image_mono (l41a_face_sub T hb))

noncomputable def l41a_cond (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then x τ / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else x τ

noncomputable def l41a_fac (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then 1 / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else 1

theorem l41a_cond_eq (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) :
    l41a_cond T j a x τ = l41a_fac T j a x τ * x τ := by
  unfold l41a_cond l41a_fac
  split_ifs <;> ring

theorem l41a_cond_mem {j : Fin T.k} {a : Fin T.m} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (ha : a ∈ T.acts j) (hxa : 0 < x a) :
    l41a_cond T j a x ∈ face T a := by
  have hnotS : ∀ τ, T.dec τ = none → ¬ ∃ b ∈ T.acts j, T.Anc b τ := by
    rintro τ hτ ⟨b, hb, hbτ⟩
    have h1 := l41a_anc_root' T ((T.dec_eq_none_iff τ).1 hτ ▸ hbτ)
    have h2 := (l41a_mem_acts T).1 hb
    rw [h1, (T.dec_eq_none_iff _).2 rfl] at h2
    cases h2
  have hnotA : ¬ T.Anc a T.root := by
    intro h
    have := l41a_anc_root' T h
    rw [this] at ha
    have := (l41a_mem_acts T).1 ha
    rw [(T.dec_eq_none_iff _).2 rfl] at this
    cases this
  have hrefl : T.Anc a a := Relation.ReflTransGen.refl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold l41a_cond
    rw [if_neg hnotA, if_neg (hnotS _ ((T.dec_eq_none_iff _).2 rfl))]
    exact hx.1
  · intro j'
    by_cases hj : j' = j
    · subst hj
      have hpA : ¬ T.Anc a (T.parent j') := l41a_not_anc_parent T ha
      have hpS : ¬ ∃ b ∈ T.acts j', T.Anc b (T.parent j') := by
        rintro ⟨b, hb, h⟩; exact l41a_not_anc_parent T hb h
      have lhs : l41a_cond T j' a x (T.parent j') = 1 := by
        unfold l41a_cond; rw [if_neg hpA, if_neg hpS, hp]
      rw [lhs, Finset.sum_eq_single a]
      · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']
      · intro b hb hba
        unfold l41a_cond
        have : ¬ T.Anc a b := by
          intro h
          rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
          · exact hba h.symm
          · exact hpA h
        rw [if_neg this, if_pos ⟨b, hb, Relation.ReflTransGen.refl⟩]
      · intro h; exact absurd ha h
    · have hfac : ∀ σ ∈ T.acts j', l41a_fac T j a x σ = l41a_fac T j a x (T.parent j') := by
        intro σ hσ
        have hd := (l41a_mem_acts T).1 hσ
        have e1 : T.Anc a σ ↔ T.Anc a (T.parent j') := by
          rw [l41a_anc_child T hd]
          constructor
          · rintro (h | h)
            · subst h
              have := (l41a_mem_acts T).1 ha
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact h
          · exact Or.inr
        have e2 : (∃ b ∈ T.acts j, T.Anc b σ) ↔ ∃ b ∈ T.acts j, T.Anc b (T.parent j') := by
          constructor
          · rintro ⟨b, hb, h⟩
            rcases (l41a_anc_child T hd).1 h with h | h
            · subst h
              have := (l41a_mem_acts T).1 hb
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact ⟨b, hb, h⟩
          · rintro ⟨b, hb, h⟩
            exact ⟨b, hb, (l41a_anc_child T hd).2 (Or.inr h)⟩
        unfold l41a_fac
        simp only [e1, e2]
      rw [l41a_cond_eq, Finset.sum_congr rfl (fun σ hσ => by rw [l41a_cond_eq, hfac σ hσ]),
        ← Finset.mul_sum, ← hx.2.1 j']
  · intro τ
    rw [l41a_cond_eq]
    have h0 := hx.2.2 τ
    unfold l41a_fac
    split_ifs
    · exact mul_nonneg (by positivity) h0
    · simp
    · simpa using h0
  · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']

theorem l41a_decomp {j : Fin T.k} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (τ : Fin T.m) :
    x τ = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ := by
  by_cases hS : ∃ b ∈ T.acts j, T.Anc b τ
  · obtain ⟨b, hb, hbτ⟩ := hS
    have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a),
        x a * l41a_cond T j a x τ = if b = a then x τ else 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      by_cases hab : b = a
      · subst hab
        rw [if_pos hbτ, if_pos rfl]
        have := ha.2.ne'
        field_simp
      · have : ¬ T.Anc a τ := fun h => hab (l41a_act_unique T hb ha.1 hbτ h)
        rw [if_neg this, if_pos ⟨b, hb, hbτ⟩, if_neg hab, mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_filter, not_and] at h
      have h1 : x b = 0 := le_antisymm (not_lt.1 (h hb)) (hx.2.2 b)
      exact le_antisymm (h1 ▸ l41a_le_anc T hx hbτ) (hx.2.2 τ)
  · have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ = x a * x τ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      rw [if_neg (fun h => hS ⟨a, ha.1, h⟩), if_neg hS]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
      rw [Finset.sum_filter, ← hp, hx.2.1 j]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.1 h) (hx.2.2 a)).symm
    rw [hsum, one_mul]

theorem l41a_ip_le_max (u : Fin T.m → ℝ) (j : Fin T.k) {x : Fin T.m → ℝ} (hx : x ∈ face T (T.parent j)) :
    ip u x ≤ (T.acts j).sup' (let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩)
      (T.ustar u) := by
  set M := (T.acts j).sup' _ (T.ustar u)
  have hdec : ip u x = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x) := by
    unfold ip
    rw [Finset.sum_congr rfl (fun τ _ => by rw [l41a_decomp T hx.1 hx.2 τ])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun τ _ => by ring))
  rw [hdec]
  have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
    rw [Finset.sum_filter, ← hx.2, hx.1.2.1 j]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (hx.1.2.2 a)).symm
  calc ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x)
      ≤ ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * M := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.mem_filter] at ha
        apply mul_le_mul_of_nonneg_left _ ha.2.le
        calc ip u (l41a_cond T j a x) ≤ T.ustar u a := by
              rw [l41a_ustar_eq]
              exact le_csSup (l41a_bdd T u a) ⟨_, l41a_cond_mem T hx.1 hx.2 ha.1 ha.2, rfl⟩
          _ ≤ M := Finset.le_sup' _ ha.1
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem l41a_ustar_best (u : Fin T.m → ℝ) (j : Fin T.k) :
    ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) := by
  have hne : (T.acts j).Nonempty :=
    let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩
  obtain ⟨a, ha, hM⟩ := Finset.exists_mem_eq_sup' hne (T.ustar u)
  refine ⟨a, ha, le_antisymm (l41a_ustar_le_parent T u ha) ?_⟩
  rw [l41a_ustar_eq T u (T.parent j)]
  apply csSup_le ((l41a_face_nonempty T _).image _)
  rintro _ ⟨x, hx, rfl⟩
  have := l41a_ip_le_max T u j hx
  rw [← hM]
  convert this using 2

end L41a
end ProperEqExtensive

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

noncomputable def l41a_hd (a : Fin T.k → Fin T.m) (τ : Fin T.m) : Fin T.m :=
  match h : T.dec τ with
  | none => τ
  | some j => if τ = a j then l41a_hd a (T.parent j) else τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_hd_none (a : Fin T.k → Fin T.m) {τ : Fin T.m} (h : T.dec τ = none) :
    l41a_hd T a τ = τ := by
  rw [l41a_hd]; split <;> simp_all

theorem l41a_hd_some (a : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k} (h : T.dec τ = some j) :
    l41a_hd T a τ = if τ = a j then l41a_hd T a (T.parent j) else τ := by
  rw [l41a_hd]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

def l41a_lt (v : Fin T.m → ℝ) (τ σ : Fin T.m) : Prop :=
  v σ < v τ ∨ (v σ = v τ ∧ (T.depth τ < T.depth σ ∨ (T.depth τ = T.depth σ ∧ τ < σ)))

theorem l41a_lt_irrefl (v : Fin T.m → ℝ) (τ : Fin T.m) : ¬ l41a_lt T v τ τ := by
  unfold l41a_lt
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

theorem l41a_lt_trans (v : Fin T.m → ℝ) {a b c : Fin T.m} (h1 : l41a_lt T v a b)
    (h2 : l41a_lt T v b c) : l41a_lt T v a c := by
  unfold l41a_lt at *
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right
    refine ⟨by linarith, ?_⟩
    rcases h1 with h1 | ⟨d1, h1⟩ <;> rcases h2 with h2 | ⟨d2, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, lt_trans h1 h2⟩

theorem l41a_lt_total (v : Fin T.m → ℝ) {τ σ : Fin T.m} (hne : τ ≠ σ) :
    l41a_lt T v τ σ ∨ l41a_lt T v σ τ := by
  unfold l41a_lt
  rcases lt_trichotomy (v σ) (v τ) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (T.depth τ) (T.depth σ) with d | d | d
    · exact Or.inl (Or.inr ⟨h, Or.inl d⟩)
    · rcases lt_trichotomy τ σ with e | e | e
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨d, e⟩⟩)
      · exact absurd e hne
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨d.symm, e⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl d⟩)
  · exact Or.inr (Or.inl h)

noncomputable def l41a_kk (v : Fin T.m → ℝ) (σ : Fin T.m) : ℕ :=
  (Finset.univ.filter (fun τ => l41a_lt T v τ σ)).card

theorem l41a_kk_lt (v : Fin T.m → ℝ) {τ σ : Fin T.m} (h : l41a_lt T v τ σ) :
    l41a_kk T v τ < l41a_kk T v σ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨τ, by simp [h], by simp [l41a_lt_irrefl]⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact l41a_lt_trans T v hb h

theorem l41a_kk_inj (v : Fin T.m → ℝ) {τ σ : Fin T.m} (h : l41a_kk T v τ = l41a_kk T v σ) :
    τ = σ := by
  by_contra hne
  rcases l41a_lt_total T v hne with h1 | h1
  · have := l41a_kk_lt T v h1; omega
  · have := l41a_kk_lt T v h1; omega

theorem l41a_kk_lt_m (v : Fin T.m → ℝ) (σ : Fin T.m) : l41a_kk T v σ < T.m := by
  unfold l41a_kk
  calc _ < (Finset.univ : Finset (Fin T.m)).card :=
        Finset.card_lt_card ((Finset.filter_ssubset (p := fun τ => l41a_lt T v τ σ)).2 ⟨σ, Finset.mem_univ _, l41a_lt_irrefl T v σ⟩)
    _ = T.m := by simp

theorem l41a_v_le_root (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j))
    (τ : Fin T.m) : v τ ≤ v T.root := by
  match h : T.dec τ with
  | none => rw [(T.dec_eq_none_iff τ).1 h]
  | some j =>
    exact (hv j τ ((l41a_mem_acts T).2 h)).trans (l41a_v_le_root v hv (T.parent j))
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_kk_root (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j)) :
    l41a_kk T v T.root = 0 := by
  unfold l41a_kk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ h
  have h1 := l41a_v_le_root T v hv τ
  unfold l41a_lt at h
  rcases h with h | ⟨_, h | ⟨d, h⟩⟩
  · linarith
  · by_cases hτ : τ = T.root
    · subst hτ; exact lt_irrefl _ h
    · have := l41a_depth_root_lt T hτ; omega
  · have hτ : τ ≠ T.root := ne_of_lt h
    have := l41a_depth_root_lt T hτ; omega

theorem l41a_inv (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j))
    (a : Fin T.k → Fin T.m) (hav : ∀ j, v (a j) = v (T.parent j)) (r : ℝ) (τ : Fin T.m) :
    ∃ S : Finset (Fin T.m),
      l41a_x T a (fun b => r ^ l41a_kk T v b) τ =
        r ^ l41a_kk T v (l41a_hd T a τ) - ∑ b ∈ S, r ^ l41a_kk T v b ∧
      (∀ b ∈ S, l41a_kk T v (l41a_hd T a τ) < l41a_kk T v b) ∧
      (∀ b ∈ S, ∃ j, T.dec b = some j ∧ T.depth (T.parent j) < T.depth τ) ∧
      v (l41a_hd T a τ) = v τ ∧ T.depth (l41a_hd T a τ) ≤ T.depth τ := by
  match h : T.dec τ with
  | none =>
    have hτ := (T.dec_eq_none_iff τ).1 h
    refine ⟨∅, ?_, by simp, by simp, ?_, ?_⟩
    · rw [l41a_x_none T a _ h, l41a_hd_none T a h, hτ, l41a_kk_root T v hv]; simp
    · rw [l41a_hd_none T a h]
    · rw [l41a_hd_none T a h]
  | some j =>
    rw [l41a_x_some T a _ h, l41a_hd_some T a h]
    by_cases hτ : τ = a j
    · rw [if_pos hτ, if_pos hτ]
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := l41a_inv v hv a hav r (T.parent j)
      have hlt := T.depth_lt τ j h
      have hdisj : Disjoint S ((T.acts j).erase τ) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        obtain ⟨j', hj', hd'⟩ := h3 b hb1
        have := (l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb2)
        rw [hj'] at this
        cases this
        exact lt_irrefl _ hd'
      refine ⟨S ∪ (T.acts j).erase τ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_union hdisj, h1]; ring
      · intro b hb
        rcases Finset.mem_union.1 hb with hb | hb
        · exact h2 b hb
        · apply l41a_kk_lt
          have hbj := Finset.mem_of_mem_erase hb
          have hvb := hv j b hbj
          have hdb := T.depth_lt b j ((l41a_mem_acts T).1 hbj)
          unfold l41a_lt
          rcases (hvb.trans_eq h4.symm).lt_or_eq with e | e
          · exact Or.inl e
          · exact Or.inr ⟨e, Or.inl (by omega)⟩
      · intro b hb
        rcases Finset.mem_union.1 hb with hb | hb
        · obtain ⟨j', hj', hd'⟩ := h3 b hb
          exact ⟨j', hj', by omega⟩
        · exact ⟨j, (l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb), hlt⟩
      · rw [h4, hτ, hav j]
      · omega
    · rw [if_neg hτ, if_neg hτ]
      exact ⟨∅, by simp, by simp, by simp, rfl, le_refl _⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (K m : ℕ) :
    ∑ i ∈ Finset.Ico (K + 1) m, r ^ i ≤ r ^ K / 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have : ∑ k ∈ Finset.range (m - (K + 1)), r ^ (K + 1 + k) =
      r ^ (K + 1) * ∑ k ∈ Finset.range (m - (K + 1)), r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => pow_add _ _ _)
  rw [this]
  have hg : ∑ k ∈ Finset.range (m - (K + 1)), r ^ k ≤ 3 / 2 := by
    have hr1 : r ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    rw [geom_sum_eq hr1, div_le_iff_of_neg (by linarith)]
    have hpow : 0 ≤ r ^ (m - (K + 1)) := pow_nonneg h0 _
    nlinarith
  have hK := pow_nonneg h0 K
  calc r ^ (K + 1) * ∑ k ∈ Finset.range (m - (K + 1)), r ^ k ≤ r ^ (K + 1) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hg (pow_nonneg h0 _)
    _ ≤ r ^ K / 2 := by rw [pow_succ]; nlinarith

theorem l41a_sumS (v : Fin T.m → ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (K : ℕ)
    (S : Finset (Fin T.m)) (hS : ∀ b ∈ S, K < l41a_kk T v b) :
    ∑ b ∈ S, r ^ l41a_kk T v b ≤ r ^ K / 2 := by
  rw [← Finset.sum_image (f := fun i => r ^ i) (fun x _ y _ h => l41a_kk_inj T v h)]
  calc ∑ i ∈ S.image (l41a_kk T v), r ^ i ≤ ∑ i ∈ Finset.Ico (K + 1) T.m, r ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
          exact Finset.mem_Ico.2 ⟨hS b hb, l41a_kk_lt_m T v b⟩
        · intro _ _ _; exact pow_nonneg h0 _
    _ ≤ r ^ K / 2 := l41a_geom h0 h1 K T.m

theorem l41a_main (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 2 / 3) :
    ∃ x, T.IsSeqProperBR u ε x ∧ ∀ σ, (ε / 2) ^ T.m ≤ x σ := by
  have hv : ∀ j, ∀ b ∈ T.acts j, T.ustar u b ≤ T.ustar u (T.parent j) :=
    fun j b hb => l41a_ustar_le_parent T u hb
  choose a ha hav using l41a_ustar_best T u
  have hr0 : 0 < ε / 2 := by positivity
  have hr1 : ε / 2 ≤ 1 / 3 := by linarith
  have bounds : ∀ τ,
      (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a τ) / 2 ≤
        l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ ∧
      l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ ≤
        (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a τ) ∧
      T.ustar u (l41a_hd T a τ) = T.ustar u τ := by
    intro τ
    obtain ⟨S, h1, h2, _, h4, _⟩ := l41a_inv T (T.ustar u) hv a hav (ε / 2) τ
    have hs := l41a_sumS T (T.ustar u) hr0.le hr1 _ S h2
    have hs0 : 0 ≤ ∑ b ∈ S, (ε / 2) ^ l41a_kk T (T.ustar u) b :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hr0.le _)
    exact ⟨by rw [h1]; linarith, by rw [h1]; linarith, h4⟩
  have hpos : ∀ τ, 0 < l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ :=
    fun τ => lt_of_lt_of_le (by positivity) (bounds τ).1
  refine ⟨l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b),
    ⟨l41a_x_mem T a ha _ (fun τ => (hpos τ).le), hpos, ?_⟩, ?_⟩
  · intro σ σ' hlt
    obtain ⟨_, b2, b3⟩ := bounds σ
    obtain ⟨c1, _, c3⟩ := bounds σ'
    have hk : l41a_kk T (T.ustar u) (l41a_hd T a σ') < l41a_kk T (T.ustar u) (l41a_hd T a σ) :=
      l41a_kk_lt T _ (Or.inl (by rw [b3, c3]; exact hlt))
    calc _ ≤ (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) := b2
      _ ≤ (ε / 2) ^ (l41a_kk T (T.ustar u) (l41a_hd T a σ') + 1) :=
          pow_le_pow_of_le_one hr0.le (by linarith) hk
      _ = (ε / 2) * (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ') := by ring
      _ ≤ (ε / 2) * (2 * l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) σ') := by
          gcongr; linarith
      _ = _ := by ring
  · intro σ
    obtain ⟨b1, _, _⟩ := bounds σ
    have hK := l41a_kk_lt_m T (T.ustar u) (l41a_hd T a σ)
    have hp := pow_nonneg hr0.le (l41a_kk T (T.ustar u) (l41a_hd T a σ))
    calc (ε / 2) ^ T.m ≤ (ε / 2) ^ (l41a_kk T (T.ustar u) (l41a_hd T a σ) + 1) :=
          pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
      _ = (ε / 2) * (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) := by ring
      _ ≤ (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) / 2 := by nlinarith
      _ ≤ _ := b1

end L41a
end ProperEqExtensive

open ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

variable (T : TFDP)

noncomputable def alg_dl (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (τ : Fin T.m) : ℝ :=
  match T.dec τ with
  | none => 0
  | some j => W (b j) - W τ

theorem alg_dl_none (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m}
    (h : T.dec τ = none) : alg_dl T W b τ = 0 := by
  unfold alg_dl; rw [h]

theorem alg_dl_some (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : alg_dl T W b τ = W (b j) - W τ := by
  unfold alg_dl; rw [h]

theorem alg_sum_dec (g : Fin T.k → Fin T.m → ℝ) :
    ∑ a, (match T.dec a with | none => 0 | some j => g j a) = ∑ j, ∑ a ∈ T.acts j, g j a := by
  rw [← Finset.sum_fiberwise Finset.univ T.dec, Fintype.sum_option]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a => T.dec a = none),
      (match T.dec a with | none => 0 | some j => g j a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : Finset.univ.filter (fun a => T.dec a = some j) = T.acts j := by
    ext a; simp [TFDP.acts]
  rw [hs]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [(l41a_mem_acts T).1 ha]

theorem alg_ip_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x = W T.root - ∑ τ, x τ * alg_dl T W b τ := by
  have hsplit : ip u x = ∑ a, W a * x a - ∑ j, W (b j) * x (T.parent j) := by
    unfold ip
    have e : ∀ τ, u τ * x τ = W τ * x τ -
        (∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j)) * x τ := by
      intro τ
      have := hbell τ
      rw [show u τ = W τ - ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) by linarith]
      ring
    rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ T.parent (fun j => W (b j) * x (T.parent j))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]
  have hflow : ∑ j, W (b j) * x (T.parent j) =
      ∑ a, (match T.dec a with | none => 0 | some j => W (b j) * x a) := by
    rw [alg_sum_dec T (fun j a => W (b j) * x a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx.2.1 j, Finset.mul_sum]
  rw [hsplit, hflow, ← Finset.sum_sub_distrib]
  have hpt : ∀ a, W a * x a - (match T.dec a with | none => 0 | some j => W (b j) * x a) =
      (if a = T.root then W T.root else 0) - x a * alg_dl T W b a := by
    intro a
    match h : T.dec a with
    | none =>
      have ha := (T.dec_eq_none_iff a).1 h
      subst ha
      rw [alg_dl_none T W b h, if_pos rfl, hx.1]; ring
    | some j =>
      have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at h; cases h
      rw [alg_dl_some T W b h, if_neg ha]; ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem alg_dl_nonneg (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j)) (τ : Fin T.m) : 0 ≤ alg_dl T W b τ := by
  match h : T.dec τ with
  | none => rw [alg_dl_none T W b h]
  | some j =>
    rw [alg_dl_some T W b h]
    have := hmax j τ ((l41a_mem_acts T).2 h)
    linarith

theorem alg_pure_path (σ : Fin T.m) (c : Fin T.k → Fin T.m)
    (hc : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a) (τ : Fin T.m) (hτ : T.Anc τ σ) :
    l41a_x T c 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    rw [if_pos (hc j τ hτa hτ).symm]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact alg_pure_path σ c hc (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def alg_c (σ : Fin T.m) (b : Fin T.k → Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else b j

theorem alg_ustar_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j))
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) :
    T.ustar u σ = W T.root - ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
  have hdl := alg_dl_nonneg T W b hmax
  apply le_antisymm
  · rw [l41a_ustar_eq]
    apply csSup_le ((l41a_face_nonempty T σ).image _)
    rintro _ ⟨x, hx, rfl⟩
    show ip u x ≤ _
    rw [alg_ip_eq T u W b hbell hx.1]
    have h1 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ := by
      refine Finset.sum_congr rfl (fun τ hτ => ?_)
      have hA := (Finset.mem_filter.1 hτ).2
      have : x τ = 1 := le_antisymm (l41a_le_one T hx.1 τ) (hx.2 ▸ l41a_le_anc T hx.1 hA)
      rw [this, one_mul]
    have h2 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ ≤
        ∑ τ, x τ * alg_dl T W b τ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ => mul_nonneg (hx.1.2.2 τ) (hdl τ))
    linarith
  · have hcs : ∀ j a, a ∈ T.acts j → T.Anc a σ → alg_c T σ b j = a := by
      intro j a ha hA
      have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
      unfold alg_c
      rw [dif_pos hex]
      exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
    have hcm : ∀ j, alg_c T σ b j ∈ T.acts j := by
      intro j
      unfold alg_c
      split_ifs with h
      · exact h.choose_spec.1
      · exact hb j
    set z := l41a_x T (alg_c T σ b) 0 with hz
    have hzmem : z ∈ T.seqPoly := l41a_x_mem T _ hcm 0 (l41a_pure_nonneg T _)
    have hzσ : z σ = 1 := alg_pure_path T σ _ hcs σ Relation.ReflTransGen.refl
    have hle : ip u z ≤ T.ustar u σ := by
      rw [l41a_ustar_eq]
      exact le_csSup (l41a_bdd T u σ) ⟨z, ⟨hzmem, hzσ⟩, rfl⟩
    rw [alg_ip_eq T u W b hbell hzmem] at hle
    have hsum : ∑ τ, z τ * alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs with hA
      · rw [hz, alg_pure_path T σ _ hcs τ hA, one_mul]
      · match h : T.dec τ with
        | none => rw [alg_dl_none T W b h, mul_zero]
        | some j =>
          rw [hz, l41a_x_some T _ 0 h]
          split_ifs with hτ
          · have : alg_dl T W b τ = 0 := by
              rw [alg_dl_some T W b h]
              have hc : alg_c T σ b j = b j := by
                unfold alg_c
                rw [dif_neg]
                rintro ⟨a, ha, hAa⟩
                have := hcs j a ha hAa
                exact hA (by rw [hτ, this]; exact hAa)
              rw [hτ, hc]; ring
            rw [this, mul_zero]
          · simp
    linarith

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

theorem alg_getD_map_range {β : Type} (m : ℕ) (f : ℕ → β) (d : β) (τ : ℕ) :
    ((List.range m).map f).getD τ d = if τ < m then f τ else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem alg_sum_filter_range {R : Type} [AddCommMonoid R] (m : ℕ) (p : ℕ → Bool) (f : ℕ → R) :
    (((List.range m).filter p).map f).sum = ∑ i : Fin m, if p i then f i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    by_cases hp : p m <;> simp [hp]

theorem alg_len_filter_range (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = (Finset.univ.filter (fun i : Fin m => p i = true)).card := by
  have h := alg_sum_filter_range (R := ℕ) m p (fun _ => 1)
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  rw [h, Finset.card_filter]

theorem alg_find_congr (l : List ℕ) (p q : ℕ → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    simp only [List.find?_cons, ha]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem alg_any_congr {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem alg_bestOf_spec (us : List ℚ) (S : List (List Bool)) (as : List ℕ) (h : as ≠ []) :
    bestOf us S as ∈ as ∧
      ∀ b ∈ as, valS us (S.getD b []) ≤ valS us (S.getD (bestOf us S as) []) := by
  obtain ⟨a, ha, hmax⟩ := as.toFinset.exists_max_image (fun b => valS us (S.getD b []))
    (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil as h; exact ⟨x, by simpa using hx⟩)
  rw [List.mem_toFinset] at ha
  unfold bestOf
  cases hf : as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤
      valS us (S.getD a [])))) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf a ha
    apply this
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro b hb
    exact hmax b (by simpa using hb)
  | some c =>
    have hc := List.find?_some hf
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    exact ⟨List.mem_of_find?_eq_some hf, hc⟩

theorem alg_bestOf_congr (us : List ℚ) (S S' : List (List Bool)) (as : List ℕ)
    (h : ∀ a ∈ as, S.getD a [] = S'.getD a []) : bestOf us S as = bestOf us S' as := by
  unfold bestOf
  rw [alg_find_congr as _ _ (fun x hx => ?_)]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro H b hb; rw [← h b hb, ← h x hx]; exact H b hb
  · intro H b hb; rw [h b hb, h x hx]; exact H b hb

theorem alg_decN_zero {k : ℕ} (o : Option (Fin k)) : decN o = 0 ↔ o = none := by
  cases o <;> simp [decN]

theorem alg_decN_succ {k : ℕ} (o : Option (Fin k)) (j : Fin k) :
    decN o = j.val + 1 ↔ o = some j := by
  cases o with
  | none => simp [decN]
  | some i => simp [decN, Fin.ext_iff]

section
variable (T : TFDP) (u : Fin T.m → ℚ)

theorem alg_M : M (dataOf T u) = T.m := by simp [M, dataOf]
theorem alg_K : K (dataOf T u) = T.k := by simp [K, dataOf]
theorem alg_len_us : (dataOf T u).2.2.2.length = T.m := by simp [dataOf]

theorem alg_decOf (σ : ℕ) (h : σ < T.m) : decOf (dataOf T u) σ = decN (T.dec ⟨σ, h⟩) := by
  simp [decOf, dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_parOf (j : ℕ) (h : j < T.k) : parOf (dataOf T u) j = T.parent ⟨j, h⟩ := by
  simp [parOf, dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_us (i : ℕ) (h : i < T.m) : (dataOf T u).2.2.2.getD i 0 = u ⟨i, h⟩ := by
  simp [dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_mem_acts (j : Fin T.k) (a : ℕ) :
    a ∈ (actsL (dataOf T u)).getD j [] ↔ ∃ h : a < T.m, T.dec ⟨a, h⟩ = some j := by
  rw [actsL, alg_getD_map_range, if_pos (by rw [alg_K]; exact j.2)]
  simp only [List.mem_filter, List.mem_range, alg_M, beq_iff_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, (alg_decN_succ _ j).1 (by rw [← alg_decOf T u a h]; exact e)⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [alg_decOf T u a h]; exact (alg_decN_succ _ j).2 e⟩

theorem alg_acts_ne (j : Fin T.k) : (actsL (dataOf T u)).getD j [] ≠ [] := by
  obtain ⟨σ, hσ⟩ := T.actions_nonempty j
  intro h
  have := (alg_mem_acts T u j σ).2 ⟨σ.2, by simpa using hσ⟩
  rw [h] at this
  simp at this

theorem alg_mem_kids (τ : Fin T.m) (j : ℕ) :
    j ∈ (kidsJ (dataOf T u)).getD τ [] ↔ ∃ h : j < T.k, T.parent ⟨j, h⟩ = τ := by
  rw [kidsJ, alg_getD_map_range, if_pos (by rw [alg_M]; exact τ.2)]
  simp only [List.mem_filter, List.mem_range, alg_K, beq_iff_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, Fin.ext (by rw [← alg_parOf T u j h]; exact e)⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [alg_parOf T u j h, e]⟩

theorem alg_valS (s : List Bool) :
    valS (dataOf T u).2.2.2 s = ∑ i : Fin T.m, if s.getD i false then u i else 0 := by
  unfold valS
  rw [alg_sum_filter_range]
  have e1 : ∀ i : Fin T.m, (if s.getD i false then u i else 0) =
      (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0) i := by
    intro i
    simp only
    split_ifs
    · rw [alg_us T u i i.2]
    · rfl
  rw [Finset.sum_congr rfl (fun i _ => e1 i)]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0),
    alg_len_us]

end

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

section
variable (T : TFDP) (u : Fin T.m → ℚ)

def alg_S (n : ℕ) : List (List Bool) :=
  (Sstep ((dataOf T u).2.2.2, actsL (dataOf T u), kidsJ (dataOf T u)))^[n] []

def alg_bN (n j : ℕ) : ℕ :=
  bestOf (dataOf T u).2.2.2 (alg_S T u n) ((actsL (dataOf T u)).getD j [])

theorem alg_bN_spec (n : ℕ) (j : Fin T.k) :
    ∃ h : alg_bN T u n j < T.m, T.dec ⟨alg_bN T u n j, h⟩ = some j :=
  (alg_mem_acts T u j _).1 (alg_bestOf_spec _ _ _ (alg_acts_ne T u j)).1

def alg_bF (n : ℕ) (j : Fin T.k) : Fin T.m := ⟨alg_bN T u n j, (alg_bN_spec T u n j).1⟩

theorem alg_bF_dec (n : ℕ) (j : Fin T.k) : T.dec (alg_bF T u n j) = some j :=
  (alg_bN_spec T u n j).2

theorem alg_bF_max (n : ℕ) (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    valS (dataOf T u).2.2.2 ((alg_S T u n).getD a []) ≤
      valS (dataOf T u).2.2.2 ((alg_S T u n).getD (alg_bF T u n j) []) :=
  (alg_bestOf_spec _ _ _ (alg_acts_ne T u j)).2 a ((alg_mem_acts T u j a).2 ⟨a.2, ha⟩)

theorem alg_Sstep_getD (S : List (List Bool)) (τ : Fin T.m) :
    (Sstep ((dataOf T u).2.2.2, actsL (dataOf T u), kidsJ (dataOf T u)) S).getD τ [] =
      (List.range T.m).map (fun i => i == (τ : ℕ) ||
        ((kidsJ (dataOf T u)).getD τ []).any (fun j =>
          (S.getD (bestOf (dataOf T u).2.2.2 S ((actsL (dataOf T u)).getD j [])) []).getD i
            false)) := by
  unfold Sstep
  simp only
  rw [alg_len_us, alg_getD_map_range, if_pos τ.2]

theorem alg_S_succ_getD (n : ℕ) (τ : Fin T.m) :
    (alg_S T u (n + 1)).getD τ [] =
      (List.range T.m).map (fun i => i == (τ : ℕ) ||
        ((kidsJ (dataOf T u)).getD τ []).any (fun j =>
          ((alg_S T u n).getD (alg_bN T u n j) []).getD i false)) := by
  rw [alg_S, Function.iterate_succ_apply', ← alg_S, alg_Sstep_getD]
  rfl

theorem alg_S_bit (n : ℕ) (τ : Fin T.m) (i : ℕ) :
    ((alg_S T u (n + 1)).getD τ []).getD i false = true ↔
      ∃ hi : i < T.m, ((⟨i, hi⟩ : Fin T.m) = τ ∨ ∃ j : Fin T.k, T.parent j = τ ∧
        ((alg_S T u n).getD (alg_bF T u n j) []).getD i false = true) := by
  rw [alg_S_succ_getD, alg_getD_map_range]
  by_cases hi : i < T.m
  · rw [if_pos hi]
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨hi, Or.inl (Fin.ext h)⟩
      · obtain ⟨hjk, hp⟩ := (alg_mem_kids T u τ j).1 hj
        exact ⟨hi, Or.inr ⟨⟨j, hjk⟩, hp, h⟩⟩
    · rintro ⟨_, h | ⟨j, hj, h⟩⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr ⟨j, (alg_mem_kids T u τ j).2 ⟨j.2, hj⟩, h⟩
  · rw [if_neg hi]
    simp [hi]

theorem alg_S_anc (n : ℕ) (τ : Fin T.m) (i : ℕ)
    (h : ((alg_S T u n).getD τ []).getD i false = true) : ∃ hi : i < T.m, T.Anc τ ⟨i, hi⟩ := by
  induction n generalizing τ i with
  | zero => simp [alg_S] at h
  | succ n ih =>
    obtain ⟨hi, h | ⟨j, hj, h⟩⟩ := (alg_S_bit T u n τ i).1 h
    · exact ⟨hi, by rw [h]; exact Relation.ReflTransGen.refl⟩
    · obtain ⟨hi', hA⟩ := ih _ i h
      refine ⟨hi', Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, alg_bF_dec T u n j, hj⟩) hA⟩

theorem alg_S_val (n : ℕ) (τ : Fin T.m) :
    valS (dataOf T u).2.2.2 ((alg_S T u (n + 1)).getD τ []) = u τ +
      ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
        valS (dataOf T u).2.2.2 ((alg_S T u n).getD (alg_bF T u n j) []) := by
  simp only [alg_valS]
  simp_rw [← Finset.sum_filter]
  set F : Fin T.k → Finset (Fin T.m) := fun j => Finset.univ.filter
    (fun i : Fin T.m => ((alg_S T u n).getD (alg_bF T u n j) []).getD i false = true) with hF
  have hset : Finset.univ.filter (fun i : Fin T.m => ((alg_S T u (n + 1)).getD τ []).getD i false = true) =
      insert τ ((Finset.univ.filter (fun j => T.parent j = τ)).biUnion F) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
      hF]
    rw [alg_S_bit]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨i.2, Or.inl (by rw [h])⟩
      · exact ⟨i.2, Or.inr h⟩
  have hnot : τ ∉ (Finset.univ.filter (fun j => T.parent j = τ)).biUnion F := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hF]
    rintro ⟨j, hj, h⟩
    obtain ⟨_, hA⟩ := alg_S_anc T u n _ _ h
    apply l41a_not_anc_parent T ((l41a_mem_acts T).2 (alg_bF_dec T u n j))
    rw [hj]; exact hA
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j => T.parent j = τ))) F := by
    intro j hj j' hj' hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, hA1⟩ := alg_S_anc T u n _ _ h1
    obtain ⟨_, hA2⟩ := alg_S_anc T u n _ _ h2
    have key : ∀ a b : Fin T.k, T.parent a = τ → T.parent b = τ → a ≠ b →
        ¬ T.Anc (alg_bF T u n a) (alg_bF T u n b) := by
      intro a b ha hb hab hA
      rcases (l41a_anc_child T (alg_bF_dec T u n b)).1 hA with e | e
      · apply hab
        have := alg_bF_dec T u n a
        rw [e, alg_bF_dec T u n b] at this
        exact (Option.some_inj.1 this).symm
      · rw [hb, ← ha] at e
        exact l41a_not_anc_parent T ((l41a_mem_acts T).2 (alg_bF_dec T u n a)) e
    rcases l41a_anc_total T hA1 hA2 with e | e
    · exact key j j' hj hj' hne e
    · exact key j' j hj' hj (Ne.symm hne) e
  rw [hset, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]

noncomputable def alg_h (τ : Fin T.m) : ℕ := (Finset.univ.filter (fun i => T.Anc i τ ∧ i ≠ τ)).card

theorem alg_h_lt (τ : Fin T.m) : alg_h T τ < T.m := by
  unfold alg_h
  calc _ < (Finset.univ : Finset (Fin T.m)).card :=
        Finset.card_lt_card ((Finset.filter_ssubset).2 ⟨τ, Finset.mem_univ _, by simp⟩)
    _ = T.m := by simp

theorem alg_h_child {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    alg_h T σ = alg_h T (T.parent j) + 1 := by
  have hσ : σ ∈ T.acts j := (l41a_mem_acts T).2 h
  have e1 : Finset.univ.filter (fun i => T.Anc i σ ∧ i ≠ σ) =
      Finset.univ.filter (fun i => T.Anc i (T.parent j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [l41a_anc_child T h]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, ?_⟩
      rintro rfl
      exact l41a_not_anc_parent T hσ h1
  have e2 : Finset.univ.filter (fun i => T.Anc i (T.parent j)) =
      insert (T.parent j) (Finset.univ.filter (fun i => T.Anc i (T.parent j) ∧ i ≠ T.parent j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h1
      by_cases e : i = T.parent j
      · exact Or.inl e
      · exact Or.inr ⟨h1, e⟩
    · rintro (e | ⟨h1, _⟩)
      · rw [e]; exact Relation.ReflTransGen.refl
      · exact h1
  unfold alg_h
  rw [e1, e2, Finset.card_insert_of_notMem (by simp)]

theorem alg_h_root : alg_h T T.root = 0 := by
  unfold alg_h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨h1, h2⟩
  exact h2 (l41a_anc_root' T h1)

theorem alg_S_stab (n : ℕ) (τ : Fin T.m) (h : T.m ≤ alg_h T τ + n) :
    (alg_S T u (n + 1)).getD τ [] = (alg_S T u n).getD τ [] := by
  induction n generalizing τ with
  | zero => have := alg_h_lt T τ; omega
  | succ n ih =>
    have hag : ∀ j : Fin T.k, T.parent j = τ → ∀ a : Fin T.m, T.dec a = some j →
        (alg_S T u (n + 1)).getD a [] = (alg_S T u n).getD a [] := by
      intro j hj a ha
      apply ih
      rw [alg_h_child T ha, hj]; omega
    rw [alg_S_succ_getD, alg_S_succ_getD]
    congr 1
    funext i
    congr 1
    apply alg_any_congr
    intro j hj
    obtain ⟨hjk, hp⟩ := (alg_mem_kids T u τ j).1 hj
    have hb : alg_bN T u (n + 1) j = alg_bN T u n j := by
      unfold alg_bN
      apply alg_bestOf_congr
      intro a ha
      obtain ⟨ha', hd⟩ := (alg_mem_acts T u ⟨j, hjk⟩ a).1 ha
      exact hag ⟨j, hjk⟩ hp ⟨a, ha'⟩ hd
    rw [hb]
    have := hag ⟨j, hjk⟩ hp (alg_bF T u n ⟨j, hjk⟩) (alg_bF_dec T u n _)
    exact congrArg (fun l => l.getD i false) this

theorem alg_Sf : Sf (dataOf T u) = alg_S T u T.m := by
  unfold Sf alg_S; rw [alg_M]

theorem alg_bestF (j : Fin T.k) : bestF (dataOf T u) j = alg_bF T u T.m j := by
  unfold bestF; rw [alg_Sf]; rfl

theorem alg_bell (τ : Fin T.m) :
    Wv (dataOf T u) τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
      Wv (dataOf T u) (alg_bF T u T.m j) := by
  unfold Wv
  rw [alg_Sf, ← alg_S_stab T u T.m τ (by omega), alg_S_val]

theorem alg_Wmax (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    Wv (dataOf T u) a ≤ Wv (dataOf T u) (alg_bF T u T.m j) := by
  unfold Wv; rw [alg_Sf]; exact alg_bF_max T u T.m j a ha

end

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

section
variable (T : TFDP) (u : Fin T.m → ℚ)

def alg_A (n : ℕ) : List (List Bool) :=
  (Astep ((dataOf T u).1, pseqL (dataOf T u)))^[n] []

theorem alg_pseq (σ : Fin T.m) : (pseqL (dataOf T u)).getD σ 0 = (T.pseq σ : ℕ) := by
  rw [pseqL, alg_getD_map_range, if_pos (by rw [alg_M]; exact σ.2), alg_decOf T u σ σ.2]
  cases h : T.dec σ with
  | none => simp [decN, TFDP.pseq, h]
  | some j => simp [decN, TFDP.pseq, h, alg_parOf T u j j.2]

theorem alg_A_bit (n : ℕ) (σ : Fin T.m) (i : ℕ) :
    ((alg_A T u (n + 1)).getD σ []).getD i false = true ↔
      ∃ hi : i < T.m, ((⟨i, hi⟩ : Fin T.m) = σ ∨
        (σ ≠ T.root ∧ ((alg_A T u n).getD (T.pseq σ) []).getD i false = true)) := by
  rw [alg_A, Function.iterate_succ_apply', ← alg_A]
  unfold Astep
  simp only [pseqL, List.length_map, List.length_range, alg_M]
  rw [alg_getD_map_range, if_pos σ.2]
  have hp := alg_pseq T u σ
  simp only [pseqL, alg_M] at hp
  rw [hp, alg_getD_map_range]
  by_cases hi : i < T.m
  · rw [if_pos hi]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    have e : (σ : ℕ) = (dataOf T u).1 ↔ σ = T.root := by
      rw [Fin.ext_iff]; rfl
    rw [e]
    constructor
    · rintro (h | h)
      · exact ⟨hi, Or.inl (Fin.ext h)⟩
      · exact ⟨hi, Or.inr h⟩
    · rintro ⟨_, h | h⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr h
  · rw [if_neg hi]; simp [hi]

theorem alg_A_spec (n : ℕ) (σ : Fin T.m) (h : alg_h T σ < n) (i : Fin T.m) :
    ((alg_A T u n).getD σ []).getD i false = true ↔ T.Anc i σ := by
  induction n generalizing σ with
  | zero => omega
  | succ n ih =>
    rw [alg_A_bit]
    simp only [i.2, exists_true_left, Fin.eta]
    cases hd : T.dec σ with
    | none =>
      have hr := (T.dec_eq_none_iff σ).1 hd
      subst hr
      constructor
      · rintro (e | ⟨e, _⟩)
        · rw [e]; exact Relation.ReflTransGen.refl
        · exact absurd rfl e
      · intro hA; exact Or.inl (l41a_anc_root' T hA)
    | some j =>
      have hne : σ ≠ T.root := fun e => by rw [(T.dec_eq_none_iff σ).2 e] at hd; cases hd
      have hps : T.pseq σ = T.parent j := by simp [TFDP.pseq, hd]
      rw [hps, ih (T.parent j) (by rw [alg_h_child T hd] at h; omega), l41a_anc_child T hd]
      constructor
      · rintro (e | ⟨_, e⟩)
        · exact Or.inl e
        · exact Or.inr e
      · rintro (e | e)
        · exact Or.inl e
        · exact Or.inr ⟨hne, e⟩

theorem alg_Af : Af (dataOf T u) = alg_A T u T.m := by
  unfold Af alg_A; rw [alg_M]

theorem alg_anc (σ i : Fin T.m) : anc (dataOf T u) σ i = true ↔ T.Anc i σ := by
  unfold anc; rw [alg_Af]; exact alg_A_spec T u T.m σ (alg_h_lt T σ) i

noncomputable def alg_W (τ : Fin T.m) : ℝ := (Wv (dataOf T u) τ : ℝ)

theorem alg_dv (τ : Fin T.m) :
    (dv (dataOf T u) τ : ℝ) = alg_dl T (alg_W T u) (alg_bF T u T.m) τ := by
  unfold dv
  rw [alg_decOf T u τ τ.2]
  cases h : T.dec τ with
  | none => simp [decN, alg_dl_none T _ _ h]
  | some j =>
    simp only [decN, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [alg_dl_some T _ _ h, alg_bestF]
    unfold alg_W
    push_cast; rfl

theorem alg_ustar (σ : Fin T.m) :
    T.ustar (ratVec u) σ = alg_W T u T.root -
      ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T (alg_W T u) (alg_bF T u T.m) τ := by
  apply alg_ustar_eq
  · intro j; exact (l41a_mem_acts T).2 (alg_bF_dec T u T.m j)
  · intro j a ha
    unfold alg_W
    exact_mod_cast alg_Wmax T u j a ((l41a_mem_acts T).1 ha)
  · intro τ
    unfold alg_W
    rw [alg_bell T u τ]
    push_cast
    rfl

theorem alg_Ust (σ : Fin T.m) : (Ust (dataOf T u) σ : ℝ) = T.ustar (ratVec u) σ := by
  rw [alg_ustar]
  unfold Ust
  rw [alg_M, alg_sum_filter_range]
  push_cast
  rw [Finset.sum_filter]
  have e : ((dataOf T u).1) = (T.root : ℕ) := rfl
  rw [e]
  unfold alg_W
  congr 1
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  by_cases hA : T.Anc τ σ
  · rw [if_pos ((alg_anc T u σ τ).2 hA), if_pos hA]
    push_cast
    exact alg_dv T u τ
  · rw [if_neg (fun h => hA ((alg_anc T u σ τ).1 h)), if_neg hA]
    simp

theorem alg_hh (σ : Fin T.m) : hh (dataOf T u) σ = alg_h T σ := by
  unfold hh alg_h
  rw [alg_M, alg_len_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, alg_anc, Fin.val_inj]

noncomputable abbrev alg_T' : TFDP :=
  { T with depth := alg_h T, depth_lt := fun σ j h => by rw [alg_h_child T h]; omega }

theorem alg_lt_iff (x y : ℚ) (a b c e : ℕ) :
    (decide (x < y) || (!decide (y < x) && (decide (a < b) || (decide (a = b) && decide (c < e))))) =
      true ↔ ((x : ℝ) < y ∨ ((x : ℝ) = y ∧ (a < b ∨ (a = b ∧ c < e)))) := by
  rw [Rat.cast_lt, Rat.cast_inj]
  rcases lt_trichotomy x y with h | h | h
  · simp [h]
  · simp [h]
  · have h1 : ¬ x < y := not_lt.2 h.le
    have h2 : x ≠ y := h.ne'
    simp [h1, h2, h]

theorem alg_kk (σ : Fin T.m) :
    kk (dataOf T u) σ = l41a_kk (alg_T' T) (T.ustar (ratVec u)) σ := by
  unfold kk l41a_kk
  rw [alg_M, alg_len_filter_range]
  congr 1
  apply Finset.filter_congr
  intro τ _
  unfold ltK l41a_lt
  rw [← alg_Ust, ← alg_Ust, alg_hh, alg_hh]
  exact alg_lt_iff _ _ _ _ _ _

end

end ALG
end ProperEqExtensive
end

section
namespace ProperEqExtensive.PPADRed.RP
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec

abbrev ELN : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat
abbrev EPN : ℕ × List ℕ × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair ELN ELN)
abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
abbrev EL : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList encUnary
abbrev PD := ℕ × List ℕ × List ℕ
abbrev TMr := List ℚ × List ℕ
abbrev Ctx := List PD × List TMr × List ℚ × ℕ
abbrev EPD : PD ↪ List Bool := encPair encUnary (encPair EL EL)
abbrev ETM : TMr ↪ List Bool := encPair EQ EL
abbrev ECtx : Ctx ↪ List Bool :=
  encPair (Turing.MultiTapeTM.encList EPD) (encPair (Turing.MultiTapeTM.encList ETM) (encPair EQ encUnary))

def vA (w : List Bool) : List Bool := natR (natR w)
def vP (w : List Bool) : List ℕ × List Bool := EPO.tl natV natR (natR (vA w))
def vD (w : List Bool) : List ℕ × List Bool := EPO.tl EPO.optV EPO.optR (vP w).2
def valT (w : List Bool) : ℕ × List ℕ × List ℕ := (natV (vA w), (vP w).1, (vD w).1)

def vQ (w : List Bool) : List ℚ × List Bool := EPO.tl ratV ratR w
def vS (w : List Bool) : List ℕ × List Bool := EPO.tl natV natR (vQ w).2
def valTm (w : List Bool) : List ℚ × List ℕ := ((vQ w).1, (vS w).1)
def skipTm (w : List Bool) : List Bool := (vS w).2

def pPl (w : List Bool) : List PD × List Bool := EPO.tl valT EPO.skipT (natR w)
def pTm (w : List Bool) : List TMr := (EPO.tl valTm skipTm (pPl w).2).1
def pZ (zw : List Bool) : List ℚ := (EPO.tl ratV ratR zw).1

def clipP (q : PD) : PD :=
  (min q.2.2.length q.1, q.2.1.map (fun p => min q.2.2.length p),
    q.2.2.map (fun o => min (q.2.1.length + 1) o))
def clipT (L : ℕ) (t : TMr) : TMr := (t.1, t.2.map (fun s => min L s))

def ctx (p : List Bool × List Bool) : Ctx :=
  ((pPl p.1).1.map clipP, (pTm p.1).map (clipT p.1.length), pZ p.2, (p.1.length + 10) ^ 6)

def tEnc (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : List Bool :=
  encRatVec t.pay ++ encList encNat (List.ofFn fun i => (t.seq i : ℕ))

def tImg (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : TMr := (List.ofFn t.pay, List.ofFn (fun l => (t.seq l : ℕ)))

def pdImg (T : TFDP) : PD :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => ALG.decN (T.dec σ)))

def CG (Γ : EFG) {N : ℕ} (z : Fin N → ℚ) : Ctx :=
  (List.ofFn (fun i => pdImg (Γ.T i)), Γ.terms.map (tImg Γ), List.ofFn z, (Γ.enc.length + 10) ^ 6)

theorem pratV (q : ℚ) (r : List Bool) : ratV (ProperEqExtensive.encRat q ++ r) = q := ratV_spec q r
theorem pratR (q : ℚ) (r : List Bool) : ratR (ProperEqExtensive.encRat q ++ r) = r := ratR_spec q r

theorem valT_spec (T : TFDP) (r : List Bool) : valT (T.enc ++ r) = pdImg T := by
  simp only [TFDP.enc, List.append_assoc, valT, vD, vP, vA, EPO.pnatR, EPO.pnatV,
    EPO.tl_spec natV natR ProperEqExtensive.encNat id EPO.pnatV EPO.pnatR,
    EPO.tl_spec EPO.optV EPO.optR ProperEqExtensive.encOptNat EPO.optG EPO.optV_spec EPO.optR_spec,
    List.map_id, List.map_ofFn, pdImg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  congr 1
  funext σ
  simp only [Function.comp]
  cases T.dec σ <;> simp [EPO.optG, ALG.decN]

theorem tl_T_skip (T : TFDP) (r : List Bool) : EPO.skipT (T.enc ++ r) = r := EPO.skipT_spec T r

theorem valTm_spec (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (r : List Bool) :
    valTm (tEnc Γ t ++ r) = tImg Γ t := by
  simp only [tEnc, encRatVec, List.append_assoc, valTm, vS, vQ,
    EPO.tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR,
    EPO.tl_spec natV natR ProperEqExtensive.encNat id EPO.pnatV EPO.pnatR, List.map_id, tImg]

theorem skipTm_spec (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (r : List Bool) :
    skipTm (tEnc Γ t ++ r) = r := by
  simp only [tEnc, encRatVec, List.append_assoc, skipTm, vS, vQ,
    EPO.tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR,
    EPO.tl_spec natV natR ProperEqExtensive.encNat id EPO.pnatV EPO.pnatR]

theorem pPl_spec (Γ : EFG) :
    pPl Γ.enc = (List.ofFn (fun i => pdImg (Γ.T i)), encList (tEnc Γ) Γ.terms) := by
  have h : Γ.enc = encNat Γ.n ++ (encList TFDP.enc (List.ofFn Γ.T) ++ encList (tEnc Γ) Γ.terms) := by
    rw [← EPO.encList_id_ofFn]; unfold EFG.enc; rw [List.append_assoc]; rfl
  rw [pPl, h, EPO.pnatR, EPO.tl_spec valT EPO.skipT TFDP.enc pdImg valT_spec tl_T_skip, List.map_ofFn]
  rfl

theorem pTm_spec (Γ : EFG) : pTm Γ.enc = Γ.terms.map (tImg Γ) := by
  rw [pTm, pPl_spec]
  have := EPO.tl_spec valTm skipTm (tEnc Γ) (tImg Γ) (valTm_spec Γ) (skipTm_spec Γ) Γ.terms []
  rw [List.append_nil] at this
  simp only [this]

theorem pZ_spec {N : ℕ} (z : Fin N → ℚ) : pZ (encRatVec z) = List.ofFn z := by
  have := EPO.tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR (List.ofFn z) []
  rw [List.append_nil] at this
  simp only [pZ, encRatVec, this, List.map_id]

theorem clipP_img (T : TFDP) : clipP (pdImg T) = pdImg T := by
  simp only [clipP, pdImg, List.length_ofFn, List.map_ofFn]
  refine Prod.ext (Nat.min_eq_right T.root.2.le) (Prod.ext ?_ ?_)
  · simp only
    congr 1; funext j
    exact Nat.min_eq_right (T.parent j).2.le
  · simp only
    congr 1; funext σ
    simp only [Function.comp]
    apply Nat.min_eq_right
    cases T.dec σ with
    | none => simp [ALG.decN]
    | some j => simp [ALG.decN]

theorem seq_le_enc (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (l : Fin Γ.n) : (t.seq l : ℕ) ≤ Γ.enc.length :=
  (t.seq l).2.le.trans (EPO.m_le_enc Γ l)

theorem clipT_img (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : clipT Γ.enc.length (tImg Γ t) = tImg Γ t := by
  simp only [clipT, tImg, List.map_ofFn]
  refine Prod.ext rfl ?_
  simp only
  congr 1; funext l
  simp only [Function.comp]
  exact Nat.min_eq_right (seq_le_enc Γ t l)

theorem ctx_spec (Γ : EFG) {N : ℕ} (z : Fin N → ℚ) : ctx (Γ.enc, encRatVec z) = CG Γ z := by
  simp only [ctx, pPl_spec, pTm_spec, pZ_spec, CG, List.map_ofFn, List.map_map]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only; congr 1; funext i; exact clipP_img _
  · simp only; congr 1; funext t; exact clipT_img Γ t

theorem vA_pt : ComputableInPolyTime vA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  .of_tidy (by unfold vA; exact natR_tidy.comp natR_tidy)

theorem vP_pt : ComputableInPolyTime vP Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt natV natR natV_tidy natR_tidy natR_le
  exact h.comp (ComputableInPolyTime.of_tidy natR_tidy |>.comp vA_pt)

theorem vD_pt : ComputableInPolyTime vD Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt EPO.optV EPO.optR EPO.optV_tidy EPO.optR_tidy EPO.optR_le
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
  EPO.tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le

theorem vS_pt : ComputableInPolyTime vS Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt natV natR natV_tidy natR_tidy natR_le
  exact h.comp (ComputableInPolyTime.snd' vQ_pt)

theorem valTm_pt : ComputableInPolyTime valTm Turing.MultiTapeTM.encBits (encPair EQ ELN) :=
  (ComputableInPolyTime.fst' vQ_pt).prod (ComputableInPolyTime.fst' vS_pt)

theorem skipTm_pt : ComputableInPolyTime skipTm Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.snd' vS_pt

theorem skipTm_le (w : List Bool) : (skipTm w).length ≤ w.length := by
  unfold skipTm vS vQ
  exact (EPO.tl_le _ _ natR_le _).trans (EPO.tl_le _ _ ratR_le _)

theorem pPl_pt : ComputableInPolyTime pPl Turing.MultiTapeTM.encBits
    (encPair (Turing.MultiTapeTM.encList EPN) Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt valT EPO.skipT valT_pt.tidy EPO.skipT_pt EPO.skipT_le
  exact h.comp (ComputableInPolyTime.of_tidy natR_tidy)

theorem pTm_pt : ComputableInPolyTime pTm Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList (encPair EQ ELN)) := by
  have h := EPO.tl_pt valTm skipTm valTm_pt.tidy skipTm_pt.tidy skipTm_le
  exact ComputableInPolyTime.fst' (h.comp (ComputableInPolyTime.snd' pPl_pt))

theorem pZ_pt : ComputableInPolyTime pZ Turing.MultiTapeTM.encBits EQ := by
  have h := EPO.tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le
  exact ComputableInPolyTime.fst' h

theorem clipP_pt : ComputableInPolyTime clipP EPN EPD := by
  unfold clipP
  fun_prop

theorem clipT_pt : ComputableInPolyTime (fun p : ℕ × (List ℚ × List ℕ) => clipT p.1 p.2)
    (encPair encUnary (encPair EQ ELN)) ETM := by
  unfold clipT
  fun_prop

theorem ctx_pt : ComputableInPolyTime ctx (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) ECtx := by
  have h1 := pPl_pt
  have h2 := pTm_pt
  have h3 := pZ_pt
  have h4 := clipP_pt
  have h5 := clipT_pt
  have a1 : ComputableInPolyTime (fun p : List Bool × List Bool => (pPl p.1).1.map clipP)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (Turing.MultiTapeTM.encList EPD) :=
    ComputableInPolyTime.mapWithInput (f := fun _ q => clipP q)
      (ComputableInPolyTime.fst' (h1.comp (ComputableInPolyTime.fst _ _)))
      (h4.comp (ComputableInPolyTime.snd _ _))
  have a2 : ComputableInPolyTime (fun p : List Bool × List Bool => (pTm p.1).map (clipT p.1.length))
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (Turing.MultiTapeTM.encList ETM) := by
    have hl : ComputableInPolyTime (fun q : (List Bool × List Bool) × (List ℚ × List ℕ) => q.1.1.length)
        (encPair (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (encPair EQ ELN)) encUnary :=
      (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.length_bits).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.mapWithInput (f := fun p q => clipT p.1.length q)
      (h2.comp (ComputableInPolyTime.fst _ _)) (h5.comp (hl.prod (ComputableInPolyTime.snd _ _)))
  have a3 : ComputableInPolyTime (fun p : List Bool × List Bool => (p.1.length + 10) ^ 6)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) encUnary := by fun_prop
  unfold ctx
  exact a1.prod (a2.prod ((h3.comp (ComputableInPolyTime.snd _ _)).prod a3))

end ProperEqExtensive.PPADRed.RP
end

section
namespace ProperEqExtensive.PPADRed.RP
open Turing.MultiTapeTM
open ProperEqExtensive.ALG (Data anc actsL decOf parOf bestF M)

def usum (l : List ℕ) : ℕ := (l.flatMap (fun a => List.replicate a true)).length

def chk (d : Data) (cL : ℕ → ℕ) (τ : ℕ) : Bool :=
  (List.range (M d)).all (fun t => !(anc d τ t) || decOf d t == 0 || t == cL (decOf d t - 1))

def a0 (d : Data) (j : ℕ) : ℕ := (((actsL d).getD j []).head?).getD d.1
def pc (d : Data) (σ j : ℕ) : ℕ := (((actsL d).getD j []).find? (fun a => anc d σ a)).getD (bestF d j)
def rqB (d : Data) (τ : ℕ) : Bool := chk d (a0 d) τ
def sB (d : Data) (σ τ : ℕ) : Bool := chk d (pc d σ) τ

def nP (c : Ctx) : ℕ := c.1.length
def pdOf (c : Ctx) (l : ℕ) : PD := c.1.getD l (0, [], [])
def mOf (c : Ctx) (l : ℕ) : ℕ := (pdOf c l).2.2.length
def d0 (c : Ctx) (l : ℕ) : Data :=
  ((pdOf c l).1, (pdOf c l).2.1, (pdOf c l).2.2, List.replicate (mOf c l) 0)
def rq (c : Ctx) (t : TMr) (l : ℕ) : Bool := rqB (d0 c l) (t.2.getD l 0)
def pex (c : Ctx) (t : TMr) (i j : ℕ) : ℚ :=
  if (List.range (nP c)).all (fun l => l == i || l == j || rq c t l) then 1 else 0
def offOf (c : Ctx) (i : ℕ) : ℕ := usum ((c.1.map (fun q => q.2.2.length)).take i)
def dimOf (c : Ctx) : ℕ := usum (c.1.map (fun q => q.2.2.length))
def tmsI (c : Ctx) (i σ : ℕ) : List TMr := c.2.1.filter (fun t => t.2.getD i 0 == σ)
def ucst (c : Ctx) (i σ : ℕ) : ℚ :=
  ((tmsI c i σ).map (fun t => -((nP c : ℚ) - 2) * t.1.getD i 0 * pex c t i i)).sum
def zAt (c : Ctx) (x : ℕ) : ℚ := c.2.2.1.getD (1 + x) 0
def lt1 (c : Ctx) (t : TMr) (i : ℕ) : ℚ :=
  (((List.range (nP c)).filter (fun j => j != i)).map
    (fun j => t.1.getD i 0 * pex c t i j * zAt c (offOf c j + t.2.getD j 0))).sum
def ulin (c : Ctx) (i σ : ℕ) : ℚ := ((tmsI c i σ).map (fun t => lt1 c t i)).sum
def ct1 (c : Ctx) (t : TMr) (i x : ℕ) : ℚ :=
  (((List.range (nP c)).filter (fun j => j != i && offOf c j + t.2.getD j 0 == x)).map
    (fun j => t.1.getD i 0 * pex c t i j)).sum
def coefC (c : Ctx) (i σ x : ℕ) : ℚ := ((tmsI c i σ).map (fun t => ct1 c t i x)).sum
def uvec (c : Ctx) (i : ℕ) : List ℚ := (List.range (mOf c i)).map (fun σ => ucst c i σ + ulin c i σ)
def dI (c : Ctx) (i : ℕ) : Data := ((pdOf c i).1, (pdOf c i).2.1, (pdOf c i).2.2, uvec c i)
def eps (c : Ctx) : ℚ := 1 / 2 ^ c.2.2.2
def sq (c : Ctx) (i σ τ : ℕ) : ℚ := if sB (dI c i) σ τ then 1 else 0
def vV (c : Ctx) (i σ : ℕ) : ℚ :=
  ((List.range (mOf c i)).map (fun τ => (uvec c i).getD τ 0 * sq c i σ τ)).sum
def uE (c : Ctx) (i σ1 σ2 x : ℕ) : ℚ :=
  ((List.range (mOf c i)).map (fun τ => (sq c i σ1 τ - sq c i σ2 τ) * coefC c i τ x)).sum
def uC (c : Ctx) (i σ1 σ2 : ℕ) : ℚ :=
  -((List.range (mOf c i)).map (fun τ => (sq c i σ1 τ - sq c i σ2 τ) * ucst c i τ)).sum
def uRow (c : Ctx) (i σ1 σ2 : ℕ) : List ℚ × ℚ :=
  ((List.range (dimOf c)).map (fun x => uE c i σ1 σ2 x), uC c i σ1 σ2)
def zR (c : Ctx) : List ℚ × ℚ := (List.replicate (dimOf c) 0, 0)
def ind (a b : ℕ) : ℚ := if a == b then 1 else 0
def eV (c : Ctx) (y : ℕ) (s : ℚ) : List ℚ := (List.range (dimOf c)).map (fun x => s * ind x y)
def eqE (c : Ctx) (i j x : ℕ) : ℚ :=
  ind x (offOf c i + parOf (dI c i) j) -
    (((actsL (dI c i)).getD j []).map (fun a => ind x (offOf c i + a))).sum
def eqL (c : Ctx) (i j : ℕ) : List ℚ := (List.range (dimOf c)).map (fun x => eqE c i j x)
def rat3 (c : Ctx) (i σ σ' : ℕ) : List ℚ × ℚ :=
  ((List.range (dimOf c)).map (fun x => ind x (offOf c i + σ) + eps c * -ind x (offOf c i + σ')), 0)

def P1 (c : Ctx) (i : ℕ) : List (List ℚ × ℚ) :=
  [(eV c (offOf c i + (pdOf c i).1) 1, 1), (eV c (offOf c i + (pdOf c i).1) (-1), -1)]
def P2 (c : Ctx) (i : ℕ) : List (List ℚ × ℚ) :=
  (List.range (pdOf c i).2.1.length).flatMap (fun j =>
    [(eqL c i j, 0), ((eqL c i j).map (fun a => -a), 0)])
def P3 (c : Ctx) (i : ℕ) : List (List ℚ × ℚ) :=
  (List.range (mOf c i)).map (fun σ =>
    (eV c (offOf c i + σ) (-1), -(1 / 2 ^ (mOf c i * (c.2.2.2 + 1)))))
def P4 (c : Ctx) (i : ℕ) : List (List ℚ × ℚ) :=
  (List.range (mOf c i)).map (fun σ =>
    if decOf (dI c i) σ == 0 then zR c else uRow c i σ (bestF (dI c i) (decOf (dI c i) σ - 1)))
def tri (c : Ctx) (i σ σ' : ℕ) : List (List ℚ × ℚ) :=
  [if decide (vV c i σ ≤ vV c i σ') then uRow c i σ σ' else zR c,
   if decide (vV c i σ' ≤ vV c i σ) then uRow c i σ' σ else zR c,
   if decide (vV c i σ < vV c i σ') then rat3 c i σ σ' else zR c]
def P5 (c : Ctx) (i : ℕ) : List (List ℚ × ℚ) :=
  (List.range (mOf c i)).flatMap (fun σ => (List.range (mOf c i)).flatMap (fun σ' => tri c i σ σ'))
def pRows (c : Ctx) (i : ℕ) : List (List ℚ × ℚ) := P1 c i ++ P2 c i ++ P3 c i ++ P4 c i ++ P5 c i
def rowsC (c : Ctx) : List (List ℚ × ℚ) := (List.range (nP c)).flatMap (pRows c)
def Rf (p : List Bool × List Bool) : List (List ℚ × ℚ) × List ℚ :=
  (rowsC (ctx p), List.replicate (dimOf (ctx p)) 0)

end ProperEqExtensive.PPADRed.RP
end

section
namespace ProperEqExtensive.PPADRed.RP
open Turing.MultiTapeTM
open ProperEqExtensive.ALG (Data anc actsL decOf parOf bestF M)

abbrev DE : Data ↪ List Bool := ALGP.DE
abbrev ER : List ℚ × ℚ ↪ List Bool := encPair EQ Encoding.encRat
abbrev ERL : List (List ℚ × ℚ) ↪ List Bool := Turing.MultiTapeTM.encList ER

section
variable {α : Type} {e : α ↪ List Bool}

theorem usum_pt : ComputableInPolyTime usum EL encUnary := by
  unfold usum; fun_prop

@[fun_prop]
theorem usum_pt' {f : α → List ℕ} (hf : ComputableInPolyTime f e EL) :
    ComputableInPolyTime (fun x => usum (f x)) e encUnary := usum_pt.comp hf

theorem a0_pt : ComputableInPolyTime (fun p : Data × ℕ => a0 p.1 p.2) (encPair DE encUnary) encUnary := by
  have hl : ComputableInPolyTime (fun p : Data × ℕ => (actsL p.1).getD p.2 []) (encPair DE encUnary) EL := by
    fun_prop
  have hh := (ComputableTidilyInPolyTime.head? encUnary (encL := EL)).comp hl.tidy
  have hd : ComputableInPolyTime (fun p : Data × ℕ => p.1.1) (encPair DE encUnary) encUnary := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.optionGetDWithInput hh hd.tidy)

@[fun_prop]
theorem a0_pt' {d : α → Data} {j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => a0 (d x) (j x)) e encUnary := by
  have h1 := a0_pt.comp (hd.prod hj)
  exact h1

theorem pc_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => pc p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encUnary := by
  have hf : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ =>
      ((actsL p.1.1).getD p.2 []).find? (fun a => anc p.1.1 p.1.2 a))
      (encPair (encPair DE encUnary) encUnary) (encOption encUnary) := by fun_prop
  have hb : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => bestF p.1.1 p.2)
      (encPair (encPair DE encUnary) encUnary) encUnary := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.optionGetDWithInput hf.tidy hb.tidy)

@[fun_prop]
theorem pc_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => pc (d x) (i x) (j x)) e encUnary := by
  have h1 := pc_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem rqB_pt : ComputableInPolyTime (fun p : Data × ℕ => rqB p.1 p.2) (encPair DE encUnary) encBool := by
  unfold rqB chk; fun_prop

@[fun_prop]
theorem rqB_pt' {d : α → Data} {j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => rqB (d x) (j x)) e encBool := by
  have h1 := rqB_pt.comp (hd.prod hj)
  exact h1

theorem sB_pt : ComputableInPolyTime (fun p : (Data × ℕ) × ℕ => sB p.1.1 p.1.2 p.2)
    (encPair (encPair DE encUnary) encUnary) encBool := by
  unfold sB chk; fun_prop

@[fun_prop]
theorem sB_pt' {d : α → Data} {i j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => sB (d x) (i x) (j x)) e encBool := by
  have h1 := sB_pt.comp ((hd.prod hi).prod hj)
  exact h1

theorem pdOf_pt : ComputableInPolyTime (fun p : Ctx × ℕ => pdOf p.1 p.2) (encPair ECtx encUnary) EPD := by
  unfold pdOf; fun_prop

@[fun_prop]
theorem pdOf_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => pdOf (c x) (j x)) e EPD := by
  have h1 := pdOf_pt.comp (hc.prod hj)
  exact h1

@[fun_prop]
theorem mOf_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => mOf (c x) (j x)) e encUnary := by
  unfold mOf; fun_prop

@[fun_prop]
theorem nP_pt' {c : α → Ctx} (hc : ComputableInPolyTime c e ECtx) :
    ComputableInPolyTime (fun x => nP (c x)) e encUnary := by
  unfold nP; fun_prop

@[fun_prop]
theorem d0_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => d0 (c x) (j x)) e DE := by
  unfold d0; fun_prop

theorem rq_pt : ComputableInPolyTime (fun p : (Ctx × TMr) × ℕ => rq p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx ETM) encUnary) encBool := by
  unfold rq; fun_prop

@[fun_prop]
theorem rq_pt' {c : α → Ctx} {t : α → TMr} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (ht : ComputableInPolyTime t e ETM) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rq (c x) (t x) (j x)) e encBool := by
  have h1 := rq_pt.comp ((hc.prod ht).prod hj)
  exact h1

theorem pex_pt : ComputableInPolyTime (fun p : ((Ctx × TMr) × ℕ) × ℕ => pex p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx ETM) encUnary) encUnary) Encoding.encRat := by
  unfold pex; fun_prop

@[fun_prop]
theorem pex_pt' {c : α → Ctx} {t : α → TMr} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (ht : ComputableInPolyTime t e ETM) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => pex (c x) (t x) (i x) (j x)) e Encoding.encRat := by
  have h1 := pex_pt.comp (((hc.prod ht).prod hi).prod hj)
  exact h1

@[fun_prop]
theorem offOf_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => offOf (c x) (j x)) e encUnary := by
  have hm : ComputableInPolyTime (fun x => (c x).1.map (fun q => q.2.2.length)) e EL := by fun_prop
  have ht : ComputableInPolyTime (fun x => ((c x).1.map (fun q => q.2.2.length)).take (j x)) e EL :=
    .of_tidy ((ComputableTidilyInPolyTime.takeUnary encUnary).comp (hm.tidy.prod hj.tidy))
  unfold offOf
  exact usum_pt' ht

@[fun_prop]
theorem dimOf_pt' {c : α → Ctx} (hc : ComputableInPolyTime c e ECtx) :
    ComputableInPolyTime (fun x => dimOf (c x)) e encUnary := by
  unfold dimOf; fun_prop

@[fun_prop]
theorem tmsI_pt' {c : α → Ctx} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => tmsI (c x) (i x) (j x)) e (Turing.MultiTapeTM.encList ETM) := by
  unfold tmsI; fun_prop

theorem nq_pt : ComputableInPolyTime (fun c : Ctx => -((nP c : ℚ) - 2)) ECtx Encoding.encRat := by
  have h : ComputableInPolyTime (fun c : Ctx => nP c) ECtx Turing.MultiTapeTM.encNat :=
    ComputableInPolyTime.unary_to_binary.comp (nP_pt' ComputableInPolyTime.id')
  fun_prop

theorem ucst_pt : ComputableInPolyTime (fun p : (Ctx × ℕ) × ℕ => ucst p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx encUnary) encUnary) Encoding.encRat := by
  have h := nq_pt
  unfold ucst; fun_prop

@[fun_prop]
theorem ucst_pt' {c : α → Ctx} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ucst (c x) (i x) (j x)) e Encoding.encRat := by
  have h1 := ucst_pt.comp ((hc.prod hi).prod hj)
  exact h1

@[fun_prop]
theorem zAt_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => zAt (c x) (j x)) e Encoding.encRat := by
  unfold zAt; fun_prop

theorem lt1_pt : ComputableInPolyTime (fun p : (Ctx × TMr) × ℕ => lt1 p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx ETM) encUnary) Encoding.encRat := by
  unfold lt1; fun_prop

@[fun_prop]
theorem lt1_pt' {c : α → Ctx} {t : α → TMr} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (ht : ComputableInPolyTime t e ETM) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => lt1 (c x) (t x) (j x)) e Encoding.encRat := by
  have h1 := lt1_pt.comp ((hc.prod ht).prod hj)
  exact h1

theorem ulin_pt : ComputableInPolyTime (fun p : (Ctx × ℕ) × ℕ => ulin p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx encUnary) encUnary) Encoding.encRat := by
  unfold ulin; fun_prop

@[fun_prop]
theorem ulin_pt' {c : α → Ctx} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ulin (c x) (i x) (j x)) e Encoding.encRat := by
  have h1 := ulin_pt.comp ((hc.prod hi).prod hj)
  exact h1

theorem ct1_pt : ComputableInPolyTime (fun p : ((Ctx × TMr) × ℕ) × ℕ => ct1 p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx ETM) encUnary) encUnary) Encoding.encRat := by
  unfold ct1; fun_prop

@[fun_prop]
theorem ct1_pt' {c : α → Ctx} {t : α → TMr} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (ht : ComputableInPolyTime t e ETM) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ct1 (c x) (t x) (i x) (j x)) e Encoding.encRat := by
  have h1 := ct1_pt.comp (((hc.prod ht).prod hi).prod hj)
  exact h1

theorem coefC_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => coefC p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) Encoding.encRat := by
  unfold coefC; fun_prop

@[fun_prop]
theorem coefC_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => coefC (c x) (i x) (j x) (k x)) e Encoding.encRat := by
  have h1 := coefC_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

theorem uvec_pt : ComputableInPolyTime (fun p : Ctx × ℕ => uvec p.1 p.2) (encPair ECtx encUnary) EQ := by
  unfold uvec; fun_prop

@[fun_prop]
theorem uvec_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => uvec (c x) (j x)) e EQ := by
  have h1 := uvec_pt.comp (hc.prod hj)
  exact h1

theorem dI_pt : ComputableInPolyTime (fun p : Ctx × ℕ => dI p.1 p.2) (encPair ECtx encUnary) DE := by
  unfold dI; fun_prop

@[fun_prop]
theorem dI_pt' {c : α → Ctx} {j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => dI (c x) (j x)) e DE := by
  have h1 := dI_pt.comp (hc.prod hj)
  exact h1

theorem sq_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => sq p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) Encoding.encRat := by
  unfold sq; fun_prop

@[fun_prop]
theorem sq_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => sq (c x) (i x) (j x) (k x)) e Encoding.encRat := by
  have h1 := sq_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

theorem vV_pt : ComputableInPolyTime (fun p : (Ctx × ℕ) × ℕ => vV p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx encUnary) encUnary) Encoding.encRat := by
  unfold vV; fun_prop

@[fun_prop]
theorem vV_pt' {c : α → Ctx} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => vV (c x) (i x) (j x)) e Encoding.encRat := by
  have h1 := vV_pt.comp ((hc.prod hi).prod hj)
  exact h1

theorem uE_pt : ComputableInPolyTime (fun p : (((Ctx × ℕ) × ℕ) × ℕ) × ℕ => uE p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) encUnary) Encoding.encRat := by
  unfold uE; fun_prop

@[fun_prop]
theorem uE_pt' {c : α → Ctx} {i j k l : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) (hl : ComputableInPolyTime l e encUnary) :
    ComputableInPolyTime (fun x => uE (c x) (i x) (j x) (k x) (l x)) e Encoding.encRat := by
  have h1 := uE_pt.comp ((((hc.prod hi).prod hj).prod hk).prod hl)
  exact h1

theorem uC_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => uC p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) Encoding.encRat := by
  unfold uC; fun_prop

@[fun_prop]
theorem uC_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => uC (c x) (i x) (j x) (k x)) e Encoding.encRat := by
  have h1 := uC_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

theorem uRow_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => uRow p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) ER := by
  unfold uRow; fun_prop

@[fun_prop]
theorem uRow_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => uRow (c x) (i x) (j x) (k x)) e ER := by
  have h1 := uRow_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

@[fun_prop]
theorem zR_pt' {c : α → Ctx} (hc : ComputableInPolyTime c e ECtx) :
    ComputableInPolyTime (fun x => zR (c x)) e ER := by
  unfold zR; fun_prop

theorem ind_pt : ComputableInPolyTime (fun p : ℕ × ℕ => ind p.1 p.2) (encPair encUnary encUnary)
    Encoding.encRat := by
  unfold ind; fun_prop

@[fun_prop]
theorem ind_pt' {i j : α → ℕ} (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ind (i x) (j x)) e Encoding.encRat := by
  have h1 := ind_pt.comp (hi.prod hj)
  exact h1

@[fun_prop]
theorem eps_pt' {c : α → Ctx} (hc : ComputableInPolyTime c e ECtx) :
    ComputableInPolyTime (fun x => eps (c x)) e Encoding.encRat := by
  unfold eps; fun_prop

theorem eV_pt : ComputableInPolyTime (fun p : (Ctx × ℕ) × ℚ => eV p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx encUnary) Encoding.encRat) EQ := by
  unfold eV; fun_prop

@[fun_prop]
theorem eV_pt' {c : α → Ctx} {i : α → ℕ} {q : α → ℚ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hq : ComputableInPolyTime q e Encoding.encRat) :
    ComputableInPolyTime (fun x => eV (c x) (i x) (q x)) e EQ := by
  have h1 := eV_pt.comp ((hc.prod hi).prod hq)
  exact h1

@[fun_prop]
theorem parOf_pt' {d : α → Data} {j : α → ℕ} (hd : ComputableInPolyTime d e DE)
    (hj : ComputableInPolyTime j e encUnary) : ComputableInPolyTime (fun x => parOf (d x) (j x)) e encUnary := by
  unfold parOf; fun_prop

theorem eqE_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => eqE p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) Encoding.encRat := by
  unfold eqE; fun_prop

@[fun_prop]
theorem eqE_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => eqE (c x) (i x) (j x) (k x)) e Encoding.encRat := by
  have h1 := eqE_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

theorem eqL_pt : ComputableInPolyTime (fun p : (Ctx × ℕ) × ℕ => eqL p.1.1 p.1.2 p.2)
    (encPair (encPair ECtx encUnary) encUnary) EQ := by
  unfold eqL; fun_prop

@[fun_prop]
theorem eqL_pt' {c : α → Ctx} {i j : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => eqL (c x) (i x) (j x)) e EQ := by
  have h1 := eqL_pt.comp ((hc.prod hi).prod hj)
  exact h1

theorem rat3_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => rat3 p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) ER := by
  unfold rat3; fun_prop

@[fun_prop]
theorem rat3_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => rat3 (c x) (i x) (j x) (k x)) e ER := by
  have h1 := rat3_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

theorem tri_pt : ComputableInPolyTime (fun p : ((Ctx × ℕ) × ℕ) × ℕ => tri p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair ECtx encUnary) encUnary) encUnary) ERL := by
  unfold tri; fun_prop

@[fun_prop]
theorem tri_pt' {c : α → Ctx} {i j k : α → ℕ} (hc : ComputableInPolyTime c e ECtx)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => tri (c x) (i x) (j x) (k x)) e ERL := by
  have h1 := tri_pt.comp (((hc.prod hi).prod hj).prod hk)
  exact h1

theorem P1_pt : ComputableInPolyTime (fun p : Ctx × ℕ => P1 p.1 p.2) (encPair ECtx encUnary) ERL := by
  unfold P1; fun_prop

theorem P2_pt : ComputableInPolyTime (fun p : Ctx × ℕ => P2 p.1 p.2) (encPair ECtx encUnary) ERL := by
  unfold P2; fun_prop

theorem P3_pt : ComputableInPolyTime (fun p : Ctx × ℕ => P3 p.1 p.2) (encPair ECtx encUnary) ERL := by
  unfold P3; fun_prop

theorem P4_pt : ComputableInPolyTime (fun p : Ctx × ℕ => P4 p.1 p.2) (encPair ECtx encUnary) ERL := by
  unfold P4; fun_prop

theorem P5_pt : ComputableInPolyTime (fun p : Ctx × ℕ => P5 p.1 p.2) (encPair ECtx encUnary) ERL := by
  unfold P5; fun_prop

theorem pRows_pt : ComputableInPolyTime (fun p : Ctx × ℕ => pRows p.1 p.2) (encPair ECtx encUnary) ERL := by
  have h1 := P1_pt
  have h2 := P2_pt
  have h3 := P3_pt
  have h4 := P4_pt
  have h5 := P5_pt
  unfold pRows
  exact .of_tidy (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' h1.tidy h2.tidy)
      h3.tidy) h4.tidy) h5.tidy)

theorem rowsC_pt : ComputableInPolyTime rowsC ECtx ERL := by
  have h := pRows_pt
  unfold rowsC; fun_prop

theorem Rf_pt : ComputableInPolyTime Rf (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (encPair ERL EQ) := by
  have h1 := ctx_pt
  have h2 := rowsC_pt
  unfold Rf; fun_prop

end

end ProperEqExtensive.PPADRed.RP
end

section
namespace ProperEqExtensive.PPADRed.RP
open ProperEqExtensive.ALG (Data anc actsL decOf parOf bestF M dataOf decN)
open ProperEqExtensive.L41a

theorem usum_eq (l : List ℕ) : usum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [usum, List.flatMap_cons, List.length_append, List.length_replicate, List.sum_cons] at ih ⊢
    omega

theorem sum_filter_map {β : Type} (l : List β) (p : β → Bool) (f : β → ℚ) :
    ((l.filter p).map f).sum = (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem sum_flatMap' {β γ : Type} (l : List β) (g : β → List γ) (f : γ → ℚ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem range_eq_map (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  have := EPO.range_map_ofFn n id
  simp only [List.map_id] at this
  rw [this, List.ofFn_eq_map]
  rfl

theorem sum_range_fin (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [EPO.range_map_ofFn, List.sum_ofFn]

theorem sum_finRange_filter {n : ℕ} (p : Fin n → Bool) (f : Fin n → ℚ) :
    (((List.finRange n).filter p).map f).sum = ∑ i, if p i then f i else 0 := by
  rw [sum_filter_map, Fin.sum_univ_def]

section tree
variable (T : TFDP) (u : Fin T.m → ℚ)

theorem actsL_eq (j : Fin T.k) : (actsL (dataOf T u)).getD j [] = (Ext.actL T j).map Fin.val := by
  rw [ALG.actsL, ALG.alg_getD_map_range, if_pos (by rw [ALG.alg_K]; exact j.2), ALG.alg_M, Ext.actL,
    range_eq_map, List.filter_map]
  congr 2
  funext σ
  rw [Function.comp_apply, ALG.alg_decOf T u σ σ.2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
    ALG.alg_decN_succ]

theorem a0_eq (j : Fin T.k) : a0 (dataOf T u) j = (Ext.act0 T j : ℕ) := by
  rw [a0, actsL_eq, Ext.act0, ← List.headD_eq_head?_getD]
  exact List.headD_map

theorem mem_actL (j : Fin T.k) (a : Fin T.m) : a ∈ Ext.actL T j ↔ a ∈ T.acts j := by
  simp [Ext.actL, l41a_mem_acts]

theorem chk_spec (c : Fin T.k → Fin T.m) (cL : ℕ → ℕ) (hc : ∀ j : Fin T.k, cL j = c j) (τ : Fin T.m) :
    chk (dataOf T u) cL τ = true ↔ ∀ τ', T.Anc τ' τ → ∀ j, T.dec τ' = some j → τ' = c j := by
  unfold chk
  rw [List.all_eq_true]
  constructor
  · intro h τ' ha j hj
    have h1 := h τ' (by simp [ALG.alg_M])
    have h2 := (ALG.alg_anc T u τ τ').2 ha
    rw [h2, ALG.alg_decOf T u τ' τ'.2] at h1
    simp only [Fin.eta, hj, decN, Nat.add_sub_cancel, hc] at h1
    simp at h1
    exact Fin.ext h1
  · intro h t ht
    have htm : t < T.m := by simpa [ALG.alg_M] using ht
    set τ' : Fin T.m := ⟨t, htm⟩ with hτ'
    have ht' : t = (τ' : ℕ) := rfl
    rw [ht']
    by_cases ha : T.Anc τ' τ
    · rw [(ALG.alg_anc T u τ τ').2 ha, ALG.alg_decOf T u τ' τ'.2]
      simp only [Fin.eta]
      cases hd : T.dec τ' with
      | none => simp [decN]
      | some j =>
        simp only [decN, Nat.add_sub_cancel, hc, h τ' ha j hd]
        simp
    · have : anc (dataOf T u) τ τ' = false := by
        cases h' : anc (dataOf T u) τ τ'
        · rfl
        · exact absurd ((ALG.alg_anc T u τ τ').1 h') ha
      simp [this]

theorem refStrat_eq (τ : Fin T.m) : Ext.refStrat T τ = if rqB (dataOf T u) τ then 1 else 0 := by
  have key := chk_spec T u (Ext.act0 T) (a0 (dataOf T u)) (a0_eq T u) τ
  simp only [Ext.refStrat, Ext.pureOf]
  rw [show rqB (dataOf T u) τ = chk (dataOf T u) (a0 (dataOf T u)) τ from rfl]
  by_cases h : chk (dataOf T u) (a0 (dataOf T u)) τ = true
  · rw [if_pos (key.1 h), if_pos h]
  · rw [if_neg (fun h' => h (key.2 h')), if_neg h]

theorem bestF_lt (j : Fin T.k) : bestF (dataOf T u) j < T.m := by
  rw [ALG.alg_bestF]; exact (ALG.alg_bF T u T.m j).2

theorem bestAct_eq (j : Fin T.k) : ((Ext.bestAct T u j : Fin T.m) : ℕ) = bestF (dataOf T u) j := by
  have h1 : Ext.bestF (Ext.dataOf T u) j = bestF (dataOf T u) j := rfl
  unfold Ext.bestAct
  rw [dif_pos (by rw [h1]; exact bestF_lt T u j)]
  exact h1

theorem pc_eq (σ : Fin T.m) (j : Fin T.k) :
    pc (dataOf T u) σ j = (Ext.pathChoice T (Ext.bestAct T u) σ j : ℕ) := by
  unfold pc Ext.pathChoice
  rw [actsL_eq, List.find?_map]
  by_cases h : ∃ a ∈ T.acts j, T.Anc a σ
  · rw [dif_pos h]
    obtain ⟨hm, ha⟩ := h.choose_spec
    cases hx : (Ext.actL T j).find? ((fun a => anc (dataOf T u) σ a) ∘ Fin.val) with
    | none =>
      exfalso
      have := List.find?_eq_none.1 hx h.choose ((mem_actL T j _).2 hm)
      simp [Function.comp, (ALG.alg_anc T u σ h.choose).2 ha] at this
    | some x =>
      have hx1 := List.find?_some hx
      have hx2 := List.mem_of_find?_eq_some hx
      simp only [Function.comp] at hx1
      have hxa := (ALG.alg_anc T u σ x).1 hx1
      have := l41a_act_unique T ((mem_actL T j x).1 hx2) hm hxa ha
      simp [this]
  · rw [dif_neg h]
    have : (Ext.actL T j).find? ((fun a => anc (dataOf T u) σ a) ∘ Fin.val) = none := by
      rw [List.find?_eq_none]
      intro x hx hx1
      simp only [Function.comp] at hx1
      exact h ⟨x, (mem_actL T j x).1 hx, (ALG.alg_anc T u σ x).1 hx1⟩
    rw [this]
    simp [bestAct_eq]

theorem frz_eq (σ τ : Fin T.m) :
    Ext.frz T (Ext.bestAct T u) σ τ = if sB (dataOf T u) σ τ then 1 else 0 := by
  have key := chk_spec T u (Ext.pathChoice T (Ext.bestAct T u) σ) (pc (dataOf T u) σ)
    (pc_eq T u σ) τ
  simp only [Ext.frz, Ext.pureOf]
  rw [show sB (dataOf T u) σ τ = chk (dataOf T u) (pc (dataOf T u) σ) τ from rfl]
  by_cases h : chk (dataOf T u) (pc (dataOf T u) σ) τ = true
  · rw [if_pos (key.1 h), if_pos h]
  · rw [if_neg (fun h' => h (key.2 h')), if_neg h]

end tree

section ctx
variable (Γ : EFG) {N : ℕ} (z : Fin N → ℚ)

theorem nP_CG : nP (CG Γ z) = Γ.n := by simp [nP, CG]

theorem pdOf_CG (l : Fin Γ.n) : pdOf (CG Γ z) l = pdImg (Γ.T l) := by
  simp [pdOf, CG, List.getD_eq_getElem?_getD]

theorem mOf_CG (l : Fin Γ.n) : mOf (CG Γ z) l = (Γ.T l).m := by
  simp [mOf, pdOf_CG, pdImg]

theorem d0_CG (l : Fin Γ.n) : d0 (CG Γ z) l = dataOf (Γ.T l) (fun _ => 0) := by
  simp only [d0, mOf_CG, pdOf_CG, pdImg, dataOf, List.ofFn_const]

theorem ms_CG : (CG Γ z).1.map (fun q => q.2.2.length) = List.ofFn (fun i => (Γ.T i).m) := by
  simp [CG, pdImg, List.map_ofFn, Function.comp_def]

theorem offOf_CG (i : Fin Γ.n) : offOf (CG Γ z) i = Γ.off i := by
  rw [offOf, usum_eq, ms_CG, EPO.off_eq]

theorem dimOf_CG : dimOf (CG Γ z) = Γ.dim := by
  rw [dimOf, usum_eq, ms_CG, List.sum_ofFn]; rfl

theorem eps_CG : eps (CG Γ z) = ppadEps Γ := rfl

theorem pay_img (t : EFGTerm Γ.n Γ.T) (i : Fin Γ.n) : (tImg Γ t).1.getD i 0 = t.pay i := by
  simp [tImg, List.getD_eq_getElem?_getD]

theorem seq_img (t : EFGTerm Γ.n Γ.T) (i : Fin Γ.n) : (tImg Γ t).2.getD i 0 = (t.seq i : ℕ) := by
  simp [tImg, List.getD_eq_getElem?_getD]

theorem rq_CG (t : EFGTerm Γ.n Γ.T) (l : Fin Γ.n) :
    Ext.refStrat (Γ.T l) (t.seq l) = if rq (CG Γ z) (tImg Γ t) l then 1 else 0 := by
  rw [refStrat_eq (Γ.T l) (fun _ => 0), rq, d0_CG, seq_img]

theorem pex_CG (t : EFGTerm Γ.n Γ.T) (i j : Fin Γ.n) :
    pex (CG Γ z) (tImg Γ t) i j =
      ∏ l ∈ (Finset.univ.erase i).erase j, Ext.refStrat (Γ.T l) (t.seq l) := by
  rw [Finset.prod_congr rfl (fun l _ => rq_CG Γ z t l), Finset.prod_boole, pex, nP_CG]
  have key : ((List.range Γ.n).all (fun l => l == (i : ℕ) || l == (j : ℕ) ||
      rq (CG Γ z) (tImg Γ t) l)) = true ↔
      ∀ l ∈ (Finset.univ.erase i).erase j, rq (CG Γ z) (tImg Γ t) l = true := by
    rw [List.all_eq_true]
    constructor
    · intro h l hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      have := h l (List.mem_range.2 l.2)
      have h1 : ((l : ℕ) == (i : ℕ)) = false := by simp [Fin.val_ne_iff.2 hl.2]
      have h2 : ((l : ℕ) == (j : ℕ)) = false := by simp [Fin.val_ne_iff.2 hl.1]
      simpa [h1, h2] using this
    · intro h l hl
      have hl' := List.mem_range.1 hl
      by_cases h1 : l = (i : ℕ)
      · simp [h1]
      · by_cases h2 : l = (j : ℕ)
        · simp [h2]
        · have := h ⟨l, hl'⟩ (by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun e => h2 (by rw [← e]), fun e => h1 (by rw [← e])⟩)
          simp [this]
  by_cases hA : ∀ l ∈ (Finset.univ.erase i).erase j, rq (CG Γ z) (tImg Γ t) l = true
  · rw [if_pos (key.2 hA), if_pos hA]
  · rw [if_neg (fun h => hA (key.1 h)), if_neg hA]

theorem pex_CG_ii (t : EFGTerm Γ.n Γ.T) (i : Fin Γ.n) :
    pex (CG Γ z) (tImg Γ t) i i = ∏ l ∈ Finset.univ.erase i, Ext.refStrat (Γ.T l) (t.seq l) := by
  rw [pex_CG]
  congr 1
  simp

theorem tmsI_CG (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    tmsI (CG Γ z) i σ = (Γ.terms.filter (fun t => t.seq i = σ)).map (tImg Γ) := by
  unfold tmsI
  simp only [CG]
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro t _
  simp only [Function.comp, seq_img]
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff]

theorem ucst_CG (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ucst (CG Γ z) i σ = Ext.utConst Γ i σ := by
  rw [ucst, tmsI_CG, List.map_map, Ext.utConst]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, nP_CG, pex_CG_ii, pay_img]

theorem zAt_CG (j : Fin Γ.n) (τ : Fin (Γ.T j).m) :
    zAt (CG Γ z) (Γ.off j + τ) = Ext.zProf Γ z j τ := by
  unfold zAt Ext.zProf
  simp only [CG]
  rw [List.getD_eq_getElem?_getD, ← add_assoc]
  by_cases h : 1 + Γ.off j + τ < N
  · rw [dif_pos h]; simp [h]
  · rw [dif_neg h]; simp [h]

theorem lt1_CG (t : EFGTerm Γ.n Γ.T) (i : Fin Γ.n) :
    lt1 (CG Γ z) (tImg Γ t) i = ∑ j : Fin Γ.n, if j ≠ i then t.pay i *
      (∏ l ∈ (Finset.univ.erase i).erase j, Ext.refStrat (Γ.T l) (t.seq l)) *
        Ext.zProf Γ z j (t.seq j) else 0 := by
  rw [lt1, nP_CG, sum_filter_map, sum_range_fin]
  congr 1
  funext j
  simp only [bne_iff_ne, ne_eq, Fin.val_inj, pay_img, seq_img, pex_CG, offOf_CG, zAt_CG]

theorem uval_CG (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    ucst (CG Γ z) i σ + ulin (CG Γ z) i σ = Ext.utVec Γ (Ext.zProf Γ z) i σ := by
  rw [ucst_CG, Ext.utVec, Ext.utTerms, sum_flatMap']
  congr 1
  rw [ulin, tmsI_CG, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, lt1_CG, List.map_map]
  rw [sum_finRange_filter]
  simp

theorem coefC_CG (i : Fin Γ.n) (σ : Fin (Γ.T i).m) (x : ℕ) :
    coefC (CG Γ z) i σ x = (((Ext.utTerms Γ i σ).filter
      (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = x)).map Prod.fst).sum := by
  rw [sum_filter_map, Ext.utTerms, sum_flatMap', coefC, tmsI_CG, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, ct1, List.map_map, nP_CG]
  rw [sum_filter_map, sum_range_fin, sum_finRange_filter]
  congr 1
  funext j
  simp only [pay_img, seq_img, pex_CG, offOf_CG]
  by_cases h1 : j = i
  · simp [h1]
  · by_cases h2 : Γ.off j + (t.seq j : ℕ) = x
    · simp [h1, h2, Fin.val_ne_iff.2 h1]
    · simp [h1, h2, Fin.val_ne_iff.2 h1]

theorem uvec_CG (i : Fin Γ.n) : uvec (CG Γ z) i = List.ofFn (Ext.utVec Γ (Ext.zProf Γ z) i) := by
  rw [uvec, mOf_CG, EPO.range_map_ofFn]
  congr 1
  funext σ
  exact uval_CG Γ z i σ

theorem dI_CG (i : Fin Γ.n) : dI (CG Γ z) i = dataOf (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i) := by
  simp only [dI, pdOf_CG, pdImg, uvec_CG, dataOf]

end ctx

end ProperEqExtensive.PPADRed.RP
end

section
namespace ProperEqExtensive.PPADRed.RP
open ProperEqExtensive.ALG (Data anc actsL decOf parOf bestF M dataOf decN)

section
variable (Γ : EFG) {N : ℕ} (z : Fin N → ℚ)

noncomputable def toL (r : Ext.RowT Γ) : List ℚ × ℚ :=
  (List.ofFn (Ext.evalRow (ppadEps Γ) r).1, (Ext.evalRow (ppadEps Γ) r).2)

theorem ofFn_dim (f : ℕ → ℚ) :
    (List.range (dimOf (CG Γ z))).map f = List.ofFn (fun x : Fin Γ.dim => f x) := by
  rw [dimOf_CG, EPO.range_map_ofFn]

theorem eV_CG (y : ℕ) (s : ℚ) : eV (CG Γ z) y s = List.ofFn (fun x : Fin Γ.dim => s * ind x y) := by
  rw [eV, ofFn_dim]

theorem unitR_ind (i : Fin Γ.n) (σ : Fin (Γ.T i).m) (x : Fin Γ.dim) :
    Ext.unitR Γ i σ x = ind x (Γ.off i + σ) := by
  simp [Ext.unitR, ind]

theorem pow_id (m E : ℕ) : 0 + -((1 : ℚ) / 2) ^ m * (1 / 2 ^ E) ^ m = -(1 / 2 ^ (m * (E + 1))) := by
  rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, zero_add, neg_mul, one_div_mul_one_div, ← pow_add]
  congr 3
  ring

theorem zR_CG : zR (CG Γ z) = toL Γ (Ext.zeroRow Γ) := by
  simp [zR, toL, Ext.evalRow, Ext.zeroRow, dimOf_CG, List.ofFn_const]

theorem P1_CG (i : Fin Γ.n) : P1 (CG Γ z) i =
    ([(Ext.unitR Γ i (Γ.T i).root, 0, 1, 0, 0), (-Ext.unitR Γ i (Γ.T i).root, 0, -1, 0, 0)] :
      List (Ext.RowT Γ)).map (toL Γ) := by
  simp [P1, eV_CG, offOf_CG, pdOf_CG, pdImg, toL, Ext.evalRow, unitR_ind]

theorem actsum (T : TFDP) (j : Fin T.k) (f : Fin T.m → ℚ) :
    ((Ext.actL T j).map f).sum = ∑ a ∈ T.acts j, f a := by
  rw [Ext.actL, sum_finRange_filter, TFDP.acts, Finset.sum_filter]
  simp

theorem eqE_CG (i : Fin Γ.n) (j : Fin (Γ.T i).k) (x : Fin Γ.dim) :
    eqE (CG Γ z) i j x =
      (Ext.unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, Ext.unitR Γ i a) x := by
  rw [eqE, dI_CG, ALG.alg_parOf _ _ j j.2, actsL_eq, List.map_map, offOf_CG, Pi.sub_apply,
    Finset.sum_apply]
  simp only [Fin.eta, unitR_ind]
  rw [← actsum]
  rfl

theorem eqL_CG (i : Fin Γ.n) (j : Fin (Γ.T i).k) :
    eqL (CG Γ z) i j = List.ofFn (fun x : Fin Γ.dim =>
      (Ext.unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, Ext.unitR Γ i a) x) := by
  rw [eqL, ofFn_dim]
  congr 1
  funext x
  exact eqE_CG Γ z i j x

theorem P2_CG (i : Fin Γ.n) : P2 (CG Γ z) i =
    ((List.finRange (Γ.T i).k).flatMap (fun j =>
      ([(Ext.unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, Ext.unitR Γ i a, 0, 0, 0, 0),
       (-(Ext.unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, Ext.unitR Γ i a), 0, 0, 0, 0)] :
        List (Ext.RowT Γ)))).map (toL Γ) := by
  rw [P2, pdOf_CG, pdImg, List.length_ofFn, range_eq_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext j
  simp [eqL_CG, toL, Ext.evalRow, List.map_ofFn, Function.comp_def]

theorem P3_CG (i : Fin Γ.n) : P3 (CG Γ z) i =
    ((List.finRange (Γ.T i).m).map (fun σ =>
      ((-Ext.unitR Γ i σ, 0, 0, -(1 / 2) ^ (Γ.T i).m, (Γ.T i).m) : Ext.RowT Γ))).map (toL Γ) := by
  rw [P3, mOf_CG, range_eq_map, List.map_map, List.map_map]
  congr 1
  funext σ
  simp only [Function.comp, toL, Ext.evalRow, eV_CG, offOf_CG]
  refine Prod.ext ?_ ?_
  · simp [unitR_ind]
  · simp only
    rw [ppadEps, ← pow_id]
    simp [CG]

theorem sq_CG (i : Fin Γ.n) (σ τ : Fin (Γ.T i).m) :
    sq (CG Γ z) i σ τ = Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i)) σ τ := by
  rw [sq, dI_CG, frz_eq]

theorem uRow_CG (i : Fin Γ.n) (σ1 σ2 : Fin (Γ.T i).m) :
    uRow (CG Γ z) i σ1 σ2 = toL Γ (Ext.utRow Γ i
      (Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i)) σ1 -
        Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i)) σ2)) := by
  simp only [uRow, toL, Ext.evalRow, Ext.utRow, ofFn_dim, uE, uC, mOf_CG, sum_range_fin, sq_CG,
    coefC_CG, ucst_CG, Pi.sub_apply, Pi.zero_apply, mul_zero, add_zero, zero_mul]

theorem P4_CG (i : Fin Γ.n) (g : Fin (Γ.T i).m → Ext.RowT Γ)
    (hg1 : ∀ σ, (Γ.T i).dec σ = none → g σ = Ext.zeroRow Γ)
    (hg2 : ∀ σ j, (Γ.T i).dec σ = some j → g σ = Ext.utRow Γ i
          (Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i)) σ -
            Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i))
              (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i) j))) :
    P4 (CG Γ z) i = ((List.finRange (Γ.T i).m).map g).map (toL Γ) := by
  rw [P4, mOf_CG, range_eq_map, List.map_map, List.map_map]
  congr 1
  funext σ
  simp only [Function.comp]
  rw [dI_CG, ALG.alg_decOf _ _ σ σ.2]
  simp only [Fin.eta]
  cases h : (Γ.T i).dec σ with
  | none => simp [decN, zR_CG, hg1 σ h]
  | some j =>
    simp only [decN, Nat.add_sub_cancel, beq_iff_eq, Nat.add_one_ne_zero, if_false]
    rw [← bestAct_eq, uRow_CG, hg2 σ j h]

theorem vV_CG (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    vV (CG Γ z) i σ = ∑ τ, Ext.utVec Γ (Ext.zProf Γ z) i τ *
      Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) (Ext.utVec Γ (Ext.zProf Γ z) i)) σ τ := by
  rw [vV, mOf_CG, sum_range_fin]
  congr 1
  funext τ
  rw [sq_CG, uvec_CG]
  simp [List.getD_eq_getElem?_getD]

theorem rat3_CG (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) :
    rat3 (CG Γ z) i σ σ' = toL Γ ((Ext.unitR Γ i σ, -Ext.unitR Γ i σ', 0, 0, 0) : Ext.RowT Γ) := by
  simp [rat3, toL, Ext.evalRow, ofFn_dim, offOf_CG, unitR_ind, eps_CG]

theorem P5_CG (i : Fin Γ.n) : P5 (CG Γ z) i =
    ((List.finRange (Γ.T i).m).flatMap (fun σ => (List.finRange (Γ.T i).m).flatMap (fun σ' =>
      let u := Ext.utVec Γ (Ext.zProf Γ z) i
      let s := Ext.frz (Γ.T i) (Ext.bestAct (Γ.T i) u)
      let val : Fin (Γ.T i).m → ℚ := fun σ => ∑ τ, u τ * s σ τ
      ([if val σ ≤ val σ' then Ext.utRow Γ i (s σ - s σ') else Ext.zeroRow Γ,
       if val σ' ≤ val σ then Ext.utRow Γ i (s σ' - s σ) else Ext.zeroRow Γ,
       if val σ < val σ' then (Ext.unitR Γ i σ, -Ext.unitR Γ i σ', 0, 0, 0) else Ext.zeroRow Γ] :
        List (Ext.RowT Γ))))).map (toL Γ) := by
  rw [P5, mOf_CG, range_eq_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext σ
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext σ'
  simp only [tri, vV_CG, decide_eq_true_eq, List.map_cons, List.map_nil, apply_ite (toL Γ), uRow_CG,
    zR_CG, rat3_CG]

theorem pRows_CG (i : Fin Γ.n) :
    pRows (CG Γ z) i = (Ext.playerRows Γ (Ext.zProf Γ z) i).map (toL Γ) := by
  rw [pRows, P1_CG, P2_CG, P3_CG, P5_CG]
  simp only [Ext.playerRows, List.map_append]
  congr 1
  congr 1
  exact P4_CG Γ z i _ (fun σ h => by simp [h]) (fun σ j h => by simp [h])

theorem rowsC_CG : rowsC (CG Γ z) =
    (Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)).map (fun r => (List.ofFn r.1, r.2)) := by
  rw [Ext.extRows, List.map_map, Ext.extRowsT, List.map_flatMap, rowsC, nP_CG, range_eq_map,
    List.flatMap_map]
  congr 1
  funext i
  exact pRows_CG Γ z i

end

theorem rows_main : ∃ R : List Bool × List Bool → List (List ℚ × ℚ) × List ℚ,
    Turing.MultiTapeTM.ComputableInPolyTime R
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encList Encoding.encRat) Encoding.encRat))
        (Turing.MultiTapeTM.encList Encoding.encRat)) ∧
    ∀ (Γ : EFG) (N : ℕ) (z : Fin N → ℚ), R (Γ.enc, encRatVec z) =
      ((Ext.extRows Γ (Ext.zProf Γ z) (ppadEps Γ)).map (fun r => (List.ofFn r.1, r.2)),
        List.ofFn (fun _ : Fin Γ.dim => (0 : ℚ))) := by
  refine ⟨Rf, Rf_pt, fun Γ N z => ?_⟩
  rw [Rf, ctx_spec, rowsC_CG, dimOf_CG, List.ofFn_const]

end ProperEqExtensive.PPADRed.RP
end

open ProperEqExtensive in
theorem solution : ∃ R : List Bool × List Bool → List (List ℚ × ℚ) × List ℚ, Turing.MultiTapeTM.ComputableInPolyTime R (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Encoding.encRat) Encoding.encRat)) (Turing.MultiTapeTM.encList Encoding.encRat)) ∧ ∀ (Γ : EFG) (N : ℕ) (z : Fin N → ℚ), R (Γ.enc, encRatVec z) = ((ProperEqExtensive.PPADRed.Ext.extRows Γ (ProperEqExtensive.PPADRed.Ext.zProf Γ z) (ProperEqExtensive.PPADRed.ppadEps Γ)).map (fun r => (List.ofFn r.1, r.2)), List.ofFn (fun _ : Fin Γ.dim => (0 : ℚ))) :=
  ProperEqExtensive.PPADRed.RP.rows_main
