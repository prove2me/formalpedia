-- Prove2me | solution 1 for ThreeSumFuture.moderate_colored_occupancy
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:34:45.478986+00:00
-- url     : https://prove2.me/submissions/f3c348b1-f938-45bb-b2f5-63f43e4c1af9

import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_23.hex_f1.Def_Submission_ThreeSum_ColorParameters
import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_94.hex_eb.Thm_ThreeSum_LightColorClasses_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_8c.hex_0e.Thm_ThreeSum_LightHistogram_count_succ
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_f3.hex_64.Thm_ThreeSum_LightColorClasses_time_bound
import Theorems.hex_6a.hex_1a.Thm_ThreeSum_ColorClassLists_mem_classList
import Theorems.hex_c5.hex_4f.Thm_ThreeSum_ColorClassLists_mem_negClassList
import Theorems.hex_bf.hex_d6.Thm_ThreeSum_ColorClassLists_length_classList_le
import Theorems.hex_9c.hex_b1.Thm_ThreeSum_Coloring_mem_values
import Theorems.hex_d2.hex_4c.Thm_ThreeSum_Coloring_mem_negValues
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_49.hex_a0.Thm_Light_fill_meets
import Theorems.hex_76.hex_83.Thm_Light_Ends_forMem
import Theorems.hex_78.hex_84.Thm_Light_Ends_storeLast
import Theorems.hex_90.hex_15.Thm_Light_Ends_pieceLast
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_97.hex_3f.Thm_Light_Ends_whileBlock
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/- The baseline Light operational rules and histogram loop are from Anthropic (Apache-2.0). The three verified fixed libraries implement coloring, exponentiation and Karatsuba. The new program relocates them, normalizes signed arrays, computes exact physical pair occupancy, writes all targets and bits, and proves the full colored bound. -/

set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
attribute [local simp] Light.toNat_natCast_add_natCast

namespace ThreeSumFuture.DenseRegistryTools
open Light ThreeSum LightHistogram
variable {lim : Limits} {P : Program} {d : ℕ}

theorem blockSequence {σ T s₁ s₂} {Q : State → Prop} (T₁ T₂ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q := by
  obtain ⟨σ', c₁, he₁, hc₁, σ'', c₂, he₂, hc₂, hq⟩ := h
  exact ⟨σ'', _, .seq he₁ he₂, by omega, hq⟩

theorem blockIf {σ T c s₁ s₂} {Q : State → Prop} (T' : ℕ) (hs : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q)
    (hT : c.cost + 1 + T' ≤ T) : Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hv : c.Holds σ
  · obtain ⟨σ', k, he, hk, hq⟩ := h₁ hv
    exact ⟨σ', _, .iteTrue hs hv he, by omega, hq⟩
  · obtain ⟨σ', k, he, hk, hq⟩ := h₂ hv
    exact ⟨σ', _, .iteFalse hs hv he, by omega, hq⟩

theorem safeBlock : ∀ {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}, s.BlockSafe lim σ →
    s.blockCost ≤ T → Q (s.after σ) → Ends lim P d s σ T Q
  | .skip, _, _, _, _, _, h => Ends.skip h
  | .set _ _, _, _, _, hs, hT, h => Ends.set hs hT h
  | .store _ _, _, _, _, hs, hT, h => Ends.store hs.1 hs.2.1 hs.2.2 hT h
  | .seq s t, _, _, _, hs, hT, h =>
    blockSequence s.blockCost t.blockCost
      (safeBlock hs.1 le_rfl (safeBlock hs.2 le_rfl h)) hT
  | .ite c s t, σ, _, _, hs, hT, h =>
    blockIf (max s.blockCost t.blockCost) hs.1
      (fun hc => safeBlock (hs.2.1 hc) (le_max_left _ _)
        (by simpa only [Stmt.after, if_pos hc] using h))
      (fun hc => safeBlock (hs.2.2 hc) (le_max_right _ _)
        (by simpa only [Stmt.after, if_neg hc] using h))
      hT
  | .while _ _, _, _, _, hs, _, _ => hs.elim
  | .call _ _ _, _, _, _, hs, _, _ => hs.elim

theorem histogram_le (x : ℕ → ℕ) (t n : ℕ) : LightHistogram.count x t n≤n :=
  (Finset.card_filter_le _ _).trans (by simp)

-- These two estimates are the coefficient semantics and time recurrence of
-- the baseline Karatsuba implementation (Wang and the original authors).
theorem listCoeff (a : List ℤ) (n : ℕ) :
    (Karatsuba.asPolynomial a).coeff n = a.getD n 0 := by
  induction a generalizing n with
  | nil => simp [Karatsuba.asPolynomial]
  | cons b bs ih =>
    cases n with
    | zero => simp [Karatsuba.asPolynomial]
    | succ n =>
      rw [Karatsuba.asPolynomial,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,ih]
      simp

theorem karaTime (k : ℕ) : LightKaratsuba.time k + 2500*2^k≤2530*3^k := by
  induction k with
  | zero => norm_num [LightKaratsuba.time]
  | succ k ih => simp only [LightKaratsuba.time,pow_succ]; nlinarith


theorem countLoop {μ : ℕ → ℤ} {loc : ℕ → ℤ} {src dst n p : ℕ}
    (key : ℕ → ℕ) (hsrc : loc 0 = src) (hdst : loc 1 = dst) (hlen : loc 2 = n)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hS : src + n ≤ lim.space) (hD : dst + p ≤ lim.space)
    (hsep : Apart src n dst p)
    (hkeys : ∀ i < n, μ (src + i) = key i)
    (hkeyLt : ∀ i < n, key i < p)
    (hzero : ∀ r < p, μ (dst + r) = 0) :
    Ends lim P d countBody ⟨loc, μ⟩ (countTime n) fun σ' =>
      (∀ r < p, σ'.mem (dst + r) = count key r n) ∧
        SameOutside μ σ'.mem dst p := by
  let Inv := fun i (μ' : ℕ → ℤ) =>
    (∀ r < p, μ' (dst + r) = count key r i) ∧ SameOutside μ μ' dst p
  unfold countBody
  apply Ends.forMem Inv n 16 (hn := by omega)
    (hT := by unfold countTime; (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact ⟨by simpa only [count_zero, Nat.cast_zero] using hzero, fun _ _ => rfl⟩
  · intro i μ' hi hI
    obtain ⟨hcnt, hsame⟩ := hI
    have hki := hkeyLt i hi
    have hread : μ' (src + i) = key i :=
      (hsame _ (by omega)).trans (hkeys i hi)
    have hcell := hcnt (key i) hki
    have hcount := histogram_le key (key i) i
    have hq0 : (0 : ℤ) ≤ count key (key i) i := Int.natCast_nonneg _
    have hqle : (count key (key i) i : ℤ) < n := by exact_mod_cast hcount.trans_lt hi
    have ha : (v 1 +' M (v 0 +' v 4)).val ⟨Function.update loc 4 (i : ℤ), μ'⟩ =
        ((dst + key i : ℕ) : ℤ) := by (simp [Limits.Addr, abs_le, -abs_mul, hsrc, hdst, hread] <;> omega)
    have hv : (M (v 1 +' M (v 0 +' v 4)) +' k 1).val
        ⟨Function.update loc 4 (i : ℤ), μ'⟩ = ((count key (key i) i + 1 : ℕ) : ℤ) := by
      (simp [Limits.Addr, abs_le, -abs_mul, hsrc, hdst, hread, hcell] <;> omega)
    refine Ends.storeLast ?_ (by (simp [Limits.Addr, abs_le, -abs_mul, hsrc, hdst, hread, hcell] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    change Function.update loc 4 (i : ℤ) = Function.update loc 4 (i : ℤ) ∧
      Inv (i + 1) (Function.update μ' ((v 1 +' M (v 0 +' v 4)).val
        ⟨Function.update loc 4 (i : ℤ), μ'⟩).toNat
        ((M (v 1 +' M (v 0 +' v 4)) +' k 1).val ⟨Function.update loc 4 (i : ℤ), μ'⟩))
    rw [ha, hv, Int.toNat_natCast]
    refine ⟨rfl, ?_, ?_⟩
    · intro r hr
      rw [count_succ]
      by_cases heq : key i = r
      · subst r
        simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), hcnt r hr]
        simp [heq]
    · intro a ha
      rw [Function.update_of_ne (by omega)]
      exact hsame a ha
  · intro μ' hI
    exact hI
  · intro i μ' hi hI
    simp [hlen]

theorem histogramProc {pHist pFill : ℕ}
    (hp : P[pHist]? = some (histogramBody pFill))
    (hfill : P[pFill]? = some fillBody)
    {μ : ℕ → ℤ} {src dst n p : ℕ} (key : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hS : src + n ≤ lim.space) (hD : dst + p ≤ lim.space)
    (hsep : Apart src n dst p)
    (hkeys : ∀ i < n, μ (src + i) = key i)
    (hkeyLt : ∀ i < n, key i < p) :
    Meets lim P pHist d [(src : ℤ), dst, n, p] μ (histogramTime n p) fun _ μ' =>
      (∀ r < p, μ' (dst + r) = count key r n) ∧ SameOutside μ μ' dst p := by
  apply Meets.of_body hp
  unfold histogramBody histogramTime
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen (fill_meets hfill (μ := μ) (x := 0) hw hD) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro res μ₁ ⟨hfilled, hkept⟩; try with_unfolding_none refine Ends.skip ?_)
  have hread : ∀ i < n, μ₁ (src + i) = key i := by
    intro i hi
    exact (hkept _ (by omega)).trans (hkeys i hi)
  have hzero : ∀ r < p, μ₁ (dst + r) = 0 := by
    intro r hr
    exact (hfilled r (by simpa using hr)).trans (List.getElem_replicate ..)
  apply Ends.pieceLast (countLoop key (by simp) (by simp) (by simp)
    hw hS hD hsep hread hkeyLt hzero)
  · intro σ' hpost
    exact ⟨hpost.1, fun a ha => (hpost.2 a ha).trans (hkept a ha)⟩

end ThreeSumFuture.DenseRegistryTools

namespace ThreeSumFuture.DenseLibraryLifts
open Light ThreeSum

/-- Reindex a verified finite Light library into arbitrary occupied slots.
The simulation preserves the starting state, final state, depth and exact
step count. The statement follows the baseline's constant-offset relocation. -/
def renameCalls (φ : ℕ → ℕ) : Stmt → Stmt
  | .skip => .skip
  | .set x e => .set x e
  | .store a e => .store a e
  | .seq s t => .seq (renameCalls φ s) (renameCalls φ t)
  | .ite c s t => .ite c (renameCalls φ s) (renameCalls φ t)
  | .while c s => .while c (renameCalls φ s)
  | .call p args x => .call (φ p) args x

def Embedded (base full : Program) (φ : ℕ → ℕ) : Prop :=
  ∀ i s, base[i]?=some s → full[φ i]?=some (renameCalls φ s)

theorem exec {base full : Program} {φ : ℕ → ℕ} {lim : Limits} {d cost : ℕ}
    {s : Stmt} {a b : State} (h : Exec lim base d s a b cost) (em : Embedded base full φ) :
    Exec lim full d (renameCalls φ s) a b cost := by
  induction h with
  | skip => exact .skip
  | set h => exact .set h
  | store h₁ h₂ h₃ => exact .store h₁ h₂ h₃
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue h₁ h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse h₁ h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse h₁ h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue h₁ h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih => exact .call h₁ (em _ _ h₂) h₃ ih

theorem meets {base full : Program} {φ : ℕ → ℕ} {lim : Limits} {d p T : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim base p d args μ T R) (em : Embedded base full φ) :
    Meets lim full (φ p) d args μ T R := by
  obtain ⟨s,hs,out,c,run,hc,post⟩ := h
  exact ⟨_,em _ _ hs,out,c,exec run em,hc,post⟩

def mkIndex (xs : List ℕ) (i : ℕ) := xs.getD i 0

theorem mulEmbed {P : Program} {m h l f : ℕ} (procs : LightKaratsuba.Procs P m h l f) :
    Embedded LightKaratsuba.program P (mkIndex [m,h,l,f]) := by
  intro i s hs
  match i with
  | 0 => obtain rfl : _=s := Option.some.inj hs; exact procs.self
  | 1 => obtain rfl : _=s := Option.some.inj hs; exact procs.half
  | 2 => obtain rfl : _=s := Option.some.inj hs; exact procs.linear
  | 3 => obtain rfl : _=s := Option.some.inj hs; exact procs.fill
  | j+4 => simp [LightKaratsuba.program] at hs

theorem colorEmbed {P : Program} {m : ℕ} (C : LightColorClasses.Procs P m) :
    Embedded LightColorClasses.program P (mkIndex [m,C.pColors,C.pPowers,C.pColor,C.pErase,C.pFilter]) := by
  intro i s hs
  match i with
  | 0 => obtain rfl : _=s := Option.some.inj hs; exact C.main
  | 1 => obtain rfl : _=s := Option.some.inj hs; exact C.colors
  | 2 => obtain rfl : _=s := Option.some.inj hs; exact C.powers
  | 3 => obtain rfl : _=s := Option.some.inj hs; exact C.color
  | 4 => obtain rfl : _=s := Option.some.inj hs; exact C.erase
  | 5 => obtain rfl : _=s := Option.some.inj hs; exact C.filter
  | j+6 => simp [LightColorClasses.program] at hs

theorem powerEmbed {P : Program} {m : ℕ} (found : P[m]?=some LightNatPower.body) :
    Embedded LightNatPower.program P (mkIndex [m]) := by
  intro i s hs
  match i with
  | 0 => obtain rfl : _=s := Option.some.inj hs; exact found
  | j+1 => simp [LightNatPower.program] at hs

end ThreeSumFuture.DenseLibraryLifts

namespace ThreeSumFuture.DenseRegistrySemantics
def occ (x y z : List ℤ) (a b : ℕ) (out : ℕ → ℤ) : Prop :=
  ∀ j : Fin z.length, out (a+j.val)=z.get j ∧ (out (b+j.val)=0 ∨ out (b+j.val)=1) ∧
    (out (b+j.val)=1 ↔ ∃ u∈x, ∃ v∈y, u+v=z.get j)
end ThreeSumFuture.DenseRegistrySemantics

namespace ThreeSumFuture.DenseReadback
open Light

private def Written (μ : ℕ → ℤ) (dst n : ℕ) (f : ℕ → ℤ) (i : ℕ) (ν : ℕ → ℤ) :=
  (∀ j < i, ν (dst+j)=f j) ∧ SameOutside μ ν dst n

private theorem initial (μ : ℕ → ℤ) (dst n : ℕ) (f : ℕ → ℤ) : Written μ dst n f 0 μ :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩

private theorem advance {μ ν : ℕ → ℤ} {dst n j : ℕ} (f : ℕ → ℤ) (hj : j<n)
    (w : Written μ dst n f j ν) :
    Written μ dst n f (j+1) (Function.update ν (dst+j) (f j)) := by
  refine ⟨?_,w.2.update ⟨by omega,by omega⟩ _⟩
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|rfl
  · rw [Function.update_of_ne (by omega)]
    exact w.1 _ h
  · simp

def shift : Stmt :=
  .for 4 (v 2) (.store (v 1 +' v 4) (M (v 0 +' v 4) +' v 3))

theorem shift_meets {lim : Limits} {P : Program} {entry depth : ℕ} (main : P[entry]?=some shift)
    (μ : ℕ → ℤ) (x : ℕ → ℤ) (src dst n : ℕ) (bias : ℤ)
    (separate : Apart src n dst n) (hs : src+n≤lim.space) (hd : dst+n≤lim.space)
    (hw : (lim.space:ℤ)≤lim.word) (read : ∀ j<n, μ (src+j)=x j)
    (bound : ∀ j<n, |x j+bias|≤lim.word) :
    Meets lim P entry depth [src,dst,n,bias] μ (40*n+10)
      (fun _ ν => (∀ j<n, ν (dst+j)=x j+bias) ∧ SameOutside μ ν dst n) := by
  apply Meets.of_body main
  unfold shift
  apply Ends.forMem (Written μ dst n (fun j => x j+bias)) n 22 (hn:=by omega) (hT:=by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact initial ..
  · intro j ν hj w
    have rd : ν (src+j)=x j :=
      (w.2 _ (by unfold Outside; rcases separate with h|h <;> omega)).trans (read j hj)
    have mag := abs_le.mp (bound j hj)
    apply ThreeSumFuture.DenseRegistryTools.safeBlock
    · (simp [Limits.Addr, abs_le, -abs_mul, rd] <;> omega)
    · (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    · simpa [rd] using (advance (fun j => x j+bias) hj w)
  · intro ν w; exact w
  · intros; simp

def gatherBody : Stmt :=
  .ite (k 0 <' M (v 3 +' (M (v 0 +' v 5) +' v 4)))
    (.store (v 1 +' v 5) (k 1)) (.store (v 1 +' v 5) (k 0))

def gather : Stmt := .for 5 (v 2) gatherBody

theorem gather_meets {lim : Limits} {P : Program} {entry depth : ℕ} (main : P[entry]?=some gather)
    (μ : ℕ → ℤ) (key : ℕ → ℕ) (src dst n tab cap : ℕ) (bias : ℤ)
    (sepSrc : Apart src n dst n) (sepTab : Apart tab cap dst n)
    (hs : src+n≤lim.space) (hd : dst+n≤lim.space) (ht : tab+cap≤lim.space)
    (hw : (lim.space:ℤ)≤lim.word) (one : (1:ℤ)≤lim.word)
    (read : ∀ j<n, μ (src+j)+bias=(key j:ℤ)) (fits : ∀ j<n, key j<cap) :
    Meets lim P entry depth [src,dst,n,tab,bias] μ (50*n+10) (fun _ ν =>
      (∀ j<n, ν (dst+j)=(if 0<μ (tab+key j) then 1 else 0 : ℤ)) ∧
        SameOutside μ ν dst n) := by
  let f (j : ℕ) : ℤ := if 0<μ (tab+key j) then 1 else 0
  apply Meets.of_body main
  unfold gather
  apply Ends.forMem (Written μ dst n f) n 32 (hn:=by omega) (hT:=by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact initial ..
  · intro j ν hj w
    have rd : ν (src+j)=μ (src+j) := w.2 _ (by unfold Outside; rcases sepSrc with h|h <;> omega)
    have ad := read j hj
    have small := fits j hj
    have cell : ν (tab+key j)=μ (tab+key j) := w.2 _ (by unfold Outside; rcases sepTab with h|h <;> omega)
    unfold gatherBody
    apply ThreeSumFuture.DenseRegistryTools.safeBlock
    · (simp [Limits.Addr, abs_le, -abs_mul, rd,ad,cell] <;> omega)
    · (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    · by_cases h : 0<μ (tab+key j)
      · simpa [rd,ad,cell,h,f] using (advance f hj w)
      · simpa [rd,ad,cell,h,f] using (advance f hj w)
  · intro ν w; exact w
  · intros; simp

end ThreeSumFuture.DenseReadback

namespace ThreeSumFuture.DensePairProducer
open Light ThreeSum
open scoped BigOperators

set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

/-- A and B are raw arrays of nonnegative integer keys, with no ordering or
distinctness condition. The output is the dense multiplicity table. The two
histograms occupy the next two windows, followed by Karatsuba scratch. -/
def body (hist mul : ℕ) : Stmt :=
  .call hist [v 0, v 5 +' k 2 *' v 4, v 1, v 4] 6 ;;
  .call hist [v 2, v 5 +' k 3 *' v 4, v 3, v 4] 6 ;;
  .call mul [v 4, v 5 +' k 2 *' v 4, v 5 +' k 3 *' v 4,
    v 5, v 5 +' k 4 *' v 4] 6

def frequencies (x : ℕ → ℕ) (n L : ℕ) : List ℤ :=
  List.ofFn fun i : Fin L => ((LightHistogram.count x i n : ℕ) : ℤ)

theorem frequencies_get (x : ℕ → ℕ) (n L j : ℕ) (hx : ∀ i<n, x i<L) :
    (frequencies x n L).getD j 0 = (LightHistogram.count x j n : ℤ) := by
  by_cases hj : j<L
  · rw [List.getD_eq_getElem _ _ (by simpa [frequencies] using hj)]
    simp [frequencies]
  · rw [List.getD_eq_default _ _ (by simp [frequencies]; omega)]
    have empty : ((Finset.range n).filter fun i => x i=j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨lt,eq⟩ := Finset.mem_filter.mp hi
      have := hx i (Finset.mem_range.mp lt)
      omega
    simp [LightHistogram.count,empty]

theorem count_pos (x : ℕ → ℕ) (n t : ℕ) :
    0<LightHistogram.count x t n ↔ ∃ i<n, x i=t := by
  simp [LightHistogram.count,Finset.card_pos,Finset.Nonempty]

theorem product_pos (x y : ℕ → ℕ) (nx ny L t : ℕ)
    (hx : ∀ i<nx, x i<L) (hy : ∀ j<ny, y j<L) :
    0<(Karatsuba.asPolynomial (frequencies x nx L)*
      Karatsuba.asPolynomial (frequencies y ny L)).coeff t ↔
      ∃ i<nx, ∃ j<ny, x i+y j=t := by
  rw [Polynomial.coeff_mul]
  simp only [ThreeSumFuture.DenseRegistryTools.listCoeff,frequencies_get x nx L _ hx,
    frequencies_get y ny L _ hy]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => mul_nonneg (by positivity) (by positivity))]
  constructor
  · rintro ⟨⟨a,b⟩,hs,hmul⟩
    have hab : a+b=t := Finset.mem_antidiagonal.mp hs
    have hprod : 0<LightHistogram.count x a nx * LightHistogram.count y b ny := by exact_mod_cast hmul
    have hp : 0<LightHistogram.count x a nx := by
      by_cases h : LightHistogram.count x a nx=0
      · simp [h] at hprod
      · omega
    have hq : 0<LightHistogram.count y b ny := by
      by_cases h : LightHistogram.count y b ny=0
      · simp [h] at hprod
      · omega
    obtain ⟨i,hi,ha⟩ := (count_pos x nx a).mp hp
    obtain ⟨j,hj,hb⟩ := (count_pos y ny b).mp hq
    exact ⟨i,hi,j,hj,by simpa only [ha,hb] using hab⟩
  · rintro ⟨i,hi,j,hj,h⟩
    refine ⟨(x i,y j),Finset.mem_antidiagonal.mpr h,?_⟩
    have hp := (count_pos x nx (x i)).mpr ⟨i,hi,rfl⟩
    have hq := (count_pos y ny (y j)).mpr ⟨j,hj,rfl⟩
    exact_mod_cast Nat.mul_pos hp hq

theorem run {P : Program} {entry hist mul half linear fill d : ℕ} {lim : Limits}
    (self : P[entry]?=some (body hist mul))
    (histOK : P[hist]?=some (LightHistogram.histogramBody fill))
    (procs : LightKaratsuba.Procs P mul half linear fill)
    (μ : ℕ → ℤ) (x y : ℕ → ℕ) (sx nx sy ny k dst : ℕ)
    (hsrcX : sx+nx≤dst) (hsrcY : sy+ny≤dst)
    (hX : ∀ i<nx, μ (sx+i)=(x i:ℤ)) (hY : ∀ j<ny, μ (sy+j)=(y j:ℤ))
    (hx : ∀ i<nx, x i<2^k) (hy : ∀ j<ny, y j<2^k)
    (hspace : dst+12*2^k≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (hword : (LightKaratsuba.wordBound (2^k) (max nx ny):ℤ)≤lim.word)
    (hd : d+k+2≤lim.depth) :
    Meets lim P entry d [sx,nx,sy,ny,2^k,dst] μ
      (LightHistogram.histogramTime nx (2^k)+LightHistogram.histogramTime ny (2^k)+
        LightKaratsuba.time k+300)
      (fun _ ν => Kept μ ν dst ∧ ∀ t<2*2^k,
        (0<ν (dst+t) ↔ ∃ i<nx, ∃ j<ny, x i+y j=t)) := by
  let L := 2^k
  change Meets lim P entry d _ μ
    (LightHistogram.histogramTime nx L+LightHistogram.histogramTime ny L+
      LightKaratsuba.time k+300) _
  rw [show (2:ℤ)^k=(L:ℤ) by simp [L]]
  have hL : 0<L := Nat.two_pow_pos k
  have fit : dst+12*L≤lim.space := hspace
  have depthCalls : d+1<lim.depth := by omega
  have four : (4:ℤ)≤lim.word := by omega
  have runX := ThreeSumFuture.DenseRegistryTools.histogramProc (d:=d+1) (μ:=μ) (src:=sx) (dst:=dst+2*L)
    (n:=nx) (p:=L) histOK procs.fill x hw depthCalls (by omega) (by omega)
    (Or.inl (by omega)) hX hx
  apply Meets.of_body self
  unfold body
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen runX ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro unused ν₁ ⟨readX,keepX⟩; try with_unfolding_none refine Ends.skip ?_)
  have yReads (j : ℕ) (hj : j<ny) : ν₁ (sy+j)=(y j:ℤ) :=
    (keepX _ (Or.inl (by omega))).trans (hY j hj)
  have runY := ThreeSumFuture.DenseRegistryTools.histogramProc (d:=d+1) (μ:=ν₁) (src:=sy) (dst:=dst+3*L)
    (n:=ny) (p:=L) histOK procs.fill y hw depthCalls (by omega) (by omega)
    (Or.inl (by omega)) yReads hy
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen runY ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro unused₂ ν₂ ⟨readY,keepY⟩; try with_unfolding_none refine Ends.skip ?_)
  let A := frequencies x nx L
  let B := frequencies y ny L
  have lenA : A.length=2^k := by simp [A,frequencies,L]
  have lenB : B.length=2^k := by simp [B,frequencies,L]
  have segA : Seg ν₂ (dst+2*L) A := by
    intro j hj
    have hj' : j<L := by simpa [A,frequencies] using hj
    rw [keepY _ (Or.inl (by omega)),readX j hj']
    simp [A,frequencies]
  have segB : Seg ν₂ (dst+3*L) B := by
    intro j hj
    have hj' : j<L := by simpa [B,frequencies] using hj
    rw [readY j hj']
    simp [B,frequencies]
  have coeffA : Karatsuba.CoeffBound A ((max nx ny:ℕ):ℤ) := by
    intro j
    rw [show A=frequencies x nx L from rfl,frequencies_get _ _ _ _ hx,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ThreeSumFuture.DenseRegistryTools.histogram_le x j nx).trans (Nat.le_max_left nx ny)
  have coeffB : Karatsuba.CoeffBound B ((max nx ny:ℕ):ℤ) := by
    intro j
    rw [show B=frequencies y ny L from rfl,frequencies_get _ _ _ _ hy,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ThreeSumFuture.DenseRegistryTools.histogram_le y j ny).trans (Nat.le_max_right nx ny)
  have calcProd := LightKaratsuba.program_meets (out:=dst) (work:=dst+4*L)
    hw lenA lenB segA segB coeffA coeffB (by change dst+2*L+L≤dst+4*L; omega)
    (by change dst+3*L+L≤dst+4*L; omega) (by change dst+2*L≤dst+4*L; omega)
    (by change dst+4*L+8*L≤lim.space; omega) hword (d+1) (by omega)
  have calcProd := DenseLibraryLifts.meets calcProd (DenseLibraryLifts.mulEmbed procs)
  rw [show (2:ℤ)^k=(L:ℤ) by simp [L]] at calcProd
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen calcProd ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro unused₃ ν₃ ⟨prod,keepProd⟩; try with_unfolding_none refine Ends.skip ?_)
  constructor
  · intro j hj
    exact (keepProd _ ⟨by omega,Or.inl (by omega)⟩).trans
      ((keepY _ (Or.inl (by omega))).trans (keepX _ (Or.inl (by omega))))
  · intro t ht
    change (0<ν₃ (dst+t)) ↔ _
    rw [prod t ht]
    exact product_pos x y nx ny L t hx hy

end ThreeSumFuture.DensePairProducer

namespace ThreeSumFuture.SignedDensePipeline
open Light ThreeSum

set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

def body (shift dense gather : ℕ) : Stmt :=
  .call shift [v 0,v 10,v 1,v 6] 11 ;;
  .call shift [v 2,v 10 +' v 1,v 3,v 6] 11 ;;
  .call dense [v 10,v 1,v 10 +' v 1,v 3,v 7,v 10 +' v 1 +' v 3] 11 ;;
  .call shift [v 4,v 8,v 5,k 0] 11 ;;
  .call gather [v 8,v 9,v 5,v 10 +' v 1 +' v 3,k 2 *' v 6] 11 ;;
  .set 0 (v 5)

def time (nx ny nz k : ℕ) :=
  40*(nx+ny)+90*nz+LightHistogram.histogramTime nx (2^k)+
    LightHistogram.histogramTime ny (2^k)+LightKaratsuba.time k+1000

theorem run {P : Program} {entry shift dense gather hist mul half linear fill d : ℕ} {lim : Limits}
    (self : P[entry]?=some (body shift dense gather))
    (sh : P[shift]?=some DenseReadback.shift) (ga : P[gather]?=some DenseReadback.gather)
    (dns : P[dense]?=some (DensePairProducer.body hist mul))
    (histOK : P[hist]?=some (LightHistogram.histogramBody fill))
    (procs : LightKaratsuba.Procs P mul half linear fill)
    (μ : ℕ → ℤ) (x y z : ℕ → ℤ)
    (sx nx sy ny sz nz U k zout cout work keep : ℕ)
    (inX : ∀ i<nx, μ (sx+i)=x i) (inY : ∀ i<ny, μ (sy+i)=y i)
    (inZ : ∀ i<nz, μ (sz+i)=z i)
    (bx : ∀ i<nx, |x i|≤(U:ℤ)) (byy : ∀ i<ny, |y i|≤(U:ℤ))
    (bz : ∀ i<nz, |z i|≤(U:ℤ))
    (sX : sx+nx≤work) (sY : sy+ny≤work) (sZ : sz+nz≤work)
    (sOutZ : zout+nz≤work) (sOutC : cout+nz≤work)
    (apartZ : Apart sz nz zout nz) (apartC : Apart zout nz cout nz)
    (keepZ : keep≤zout) (keepC : keep≤cout) (width : 2*U<2^k)
    (space : work+nx+ny+12*2^k≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (large : (LightKaratsuba.wordBound (2^k) (max nx ny):ℤ)≤lim.word)
    (depth : d+k+3≤lim.depth) :
    Meets lim P entry d [sx,nx,sy,ny,sz,nz,U,((2^k:ℕ):ℤ),zout,cout,work] μ (time nx ny nz k)
      (fun m ν => m=(nz:ℤ) ∧ Kept μ ν keep ∧ ∀ j<nz,
        ν (zout+j)=z j ∧ (ν (cout+j)=0 ∨ ν (cout+j)=1) ∧
          (ν (cout+j)=1 ↔ ∃ i<nx, ∃ h<ny, x i+y h=z j)) := by
  let L := 2^k
  change Meets lim P entry d [sx,nx,sy,ny,sz,nz,U,(L:ℤ),zout,cout,work] μ _ _
  let D := work+nx+ny
  let A (i : ℕ) := (x i+(U:ℤ)).toNat
  let B (i : ℕ) := (y i+(U:ℤ)).toNat
  let Z (i : ℕ) := (z i+2*(U:ℤ)).toNat
  have fit : D+12*L≤lim.space := space
  have Lpos : 0<L := Nat.two_pow_pos k
  have small : 2*U<L := width
  have ax (i : ℕ) (hi : i<nx) : x i+(U:ℤ)=(A i:ℤ) := by
    have b := abs_le.mp (bx i hi)
    simp only [A,Int.toNat_of_nonneg (by omega : 0≤x i+(U:ℤ))]
  have ay (i : ℕ) (hi : i<ny) : y i+(U:ℤ)=(B i:ℤ) := by
    have b := abs_le.mp (byy i hi)
    simp only [B,Int.toNat_of_nonneg (by omega : 0≤y i+(U:ℤ))]
  have az (i : ℕ) (hi : i<nz) : z i+2*(U:ℤ)=(Z i:ℤ) := by
    have b := abs_le.mp (bz i hi)
    simp only [Z,Int.toNat_of_nonneg (by omega : 0≤z i+2*(U:ℤ))]
  have rangeA (i : ℕ) (hi : i<nx) : A i<L := by
    have b := abs_le.mp (bx i hi); have := ax i hi; omega
  have rangeB (i : ℕ) (hi : i<ny) : B i<L := by
    have b := abs_le.mp (byy i hi); have := ay i hi; omega
  have rangeZ (i : ℕ) (hi : i<nz) : Z i<2*L := by
    have b := abs_le.mp (bz i hi); have := az i hi; omega
  have boundsA (i : ℕ) (hi : i<nx) : |x i+(U:ℤ)|≤lim.word := by
    rw [ax i hi,abs_of_nonneg (Nat.cast_nonneg _)]; have := rangeA i hi; omega
  have boundsB (i : ℕ) (hi : i<ny) : |y i+(U:ℤ)|≤lim.word := by
    rw [ay i hi,abs_of_nonneg (Nat.cast_nonneg _)]; have := rangeB i hi; omega
  have runA := DenseReadback.shift_meets (depth:=d+1) sh μ x sx work nx U
    (Or.inl sX) (by omega) (by dsimp [D] at fit; omega) hw inX boundsA
  apply Meets.of_body self
  unfold body time
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen runA ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r₁ μ₁ ⟨builtA,unchangedA⟩; try with_unfolding_none refine Ends.skip ?_)
  have yRead (j : ℕ) (hj : j<ny) : μ₁ (sy+j)=y j :=
    (unchangedA _ (Or.inl (by omega))).trans (inY j hj)
  have runB := DenseReadback.shift_meets (depth:=d+1) sh μ₁ y sy (work+nx) ny U
    (Or.inl (by omega)) (by omega) (by dsimp [D] at fit; omega) hw yRead boundsB
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen runB ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r₂ μ₂ ⟨builtB,unchangedB⟩; try with_unfolding_none refine Ends.skip ?_)
  have ra (i : ℕ) (hi : i<nx) : μ₂ (work+i)=(A i:ℤ) :=
    (unchangedB _ (Or.inl (by omega))).trans ((builtA i hi).trans (ax i hi))
  have rb (i : ℕ) (hi : i<ny) : μ₂ (work+nx+i)=(B i:ℤ) := (builtB i hi).trans (ay i hi)
  have conv := DensePairProducer.run (d:=d+1) dns histOK procs μ₂ A B work nx (work+nx) ny k D
    (by dsimp [D]; omega) (by rfl) ra rb rangeA rangeB fit hw large (by omega)
  rw [show (2:ℤ)^k=(L:ℤ) by simp [L]] at conv
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen conv ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r₃ μ₃ ⟨unchangedD,sums⟩; try with_unfolding_none refine Ends.skip ?_)
  have old (a : ℕ) (ha : a<work) : μ₃ a=μ a :=
    (unchangedD a (by dsimp [D]; omega)).trans
      ((unchangedB _ (Or.inl (by omega))).trans (unchangedA _ (Or.inl ha)))
  have zRead (j : ℕ) (hj : j<nz) : μ₃ (sz+j)=z j := (old _ (by omega)).trans (inZ j hj)
  have copy := DenseReadback.shift_meets (depth:=d+1) sh μ₃ z sz zout nz 0 apartZ
    (by dsimp [D] at fit; omega) (by dsimp [D] at fit; omega) hw zRead
    (fun j hj => by simp; have b := bz j hj; omega)
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen copy ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r₄ μ₄ ⟨labels,unchangedZ⟩; try with_unfolding_none refine Ends.skip ?_)
  have label (j : ℕ) (hj : j<nz) : μ₄ (zout+j)=z j := by simpa using labels j hj
  have lookup := DenseReadback.gather_meets (depth:=d+1) ga μ₄ Z zout cout nz D (2*L) (2*(U:ℤ))
    apartC (Or.inr (by dsimp [D]; omega)) (by dsimp [D] at fit; omega)
    (by dsimp [D] at fit; omega) (by omega) hw (by omega)
    (fun j hj => by rw [label j hj]; exact az j hj) rangeZ
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen lookup ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro r₅ μ₅ ⟨bits,unchangedC⟩; try with_unfolding_none refine Ends.skip ?_)
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (nz:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  refine ⟨by simp,?_,?_⟩
  · intro a ha
    exact (unchangedC _ (Or.inl (by omega))).trans
      ((unchangedZ _ (Or.inl (by omega))).trans (old _ (by omega)))
  · intro j hj
    have sameLabel := unchangedC (zout+j) (by unfold Outside; rcases apartC with h|h <;> omega)
    have sameCell := unchangedZ (D+Z j) (Or.inr (by dsimp [D]; omega))
    have equivalent : (0<μ₄ (D+Z j)) ↔ ∃ i<nx, ∃ h<ny, x i+y h=z j := by
      rw [sameCell,sums (Z j) (rangeZ j hj)]
      constructor
      · rintro ⟨i,hi,h,hh,eq⟩
        exact ⟨i,hi,h,hh,by have := ax i hi; have := ay h hh; have := az j hj; omega⟩
      · rintro ⟨i,hi,h,hh,eq⟩
        exact ⟨i,hi,h,hh,by have := ax i hi; have := ay h hh; have := az j hj; omega⟩
    change μ₅ (zout+j)=z j ∧ (μ₅ (cout+j)=0 ∨ μ₅ (cout+j)=1) ∧
      (μ₅ (cout+j)=1 ↔ ∃ i<nx, ∃ h<ny, x i+y h=z j)
    refine ⟨sameLabel.trans (label j hj),?_,?_⟩
    · rw [bits j hj]; split <;> simp
    · rw [bits j hj,← equivalent]
      by_cases h : 0<μ₄ (D+Z j) <;> simp [h]

end ThreeSumFuture.SignedDensePipeline

namespace ThreeSumFuture.ColoredDenseOccupancy
open Light ThreeSum ColorClassLists

set_option maxHeartbeats 4500000
set_option maxRecDepth 14000

/-- The first five registers implement the actual mission interface. The exponent
and colors are read from prelude memory. The three class headers stay disjoint
from the two result segments and from the convolution workspace. -/
def body (power colors signed : ℕ) : Stmt :=
  .set 5 (M (v 2) +' k 1) ;;
  .set 6 (v 4 +' k 1 +' k 6 *' v 1) ;;
  .set 7 (v 6 +' v 1) ;;
  .set 8 (v 7 +' v 1 +' k 1) ;;
  .set 9 (v 8 +' v 1 +' k 1) ;;
  .set 10 (v 9 +' v 1 +' k 1) ;;
  .call power [k 2,v 5 +' k 1] 11 ;;
  .call colors [v 0,v 1,v 5,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),
    M (v 3 +' k 3),M (v 3 +' k 4),M (v 3 +' k 5),v 6,v 7,v 8,v 9,v 10] 12 ;;
  .call signed [v 7 +' k 1,M (v 7),v 8 +' k 1,M (v 8),v 9 +' k 1,M (v 9),v 1,
    v 11,v 4 +' k 1 +' k 4 *' v 1,v 4 +' k 1 +' k 5 *' v 1,v 10] 0

def time (w n : ℕ) : ℕ :=
  LightNatPower.time (w+2)+LightColorClasses.time (w+1) n+
    SignedDensePipeline.time n n n (w+2)+500

private theorem mem_lookup (l : List ℤ) (z : ℤ) :
    z ∈ l ↔ ∃ i<l.length, l.getD i 0=z := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans he⟩
  · rintro ⟨i,hi,he⟩
    rw [List.getD_eq_getElem _ _ hi] at he
    exact he ▸ List.getElem_mem hi

theorem run {P : Program} {entry power colors signed shift dense gather hist mul half linear fill d : ℕ}
    {lim : Limits} (self : P[entry]?=some (body power colors signed))
    (powOK : P[power]?=some LightNatPower.body) (colorOK : LightColorClasses.Procs P colors)
    (sigOK : P[signed]?=some (SignedDensePipeline.body shift dense gather))
    (sh : P[shift]?=some DenseReadback.shift) (ga : P[gather]?=some DenseReadback.gather)
    (dns : P[dense]?=some (DensePairProducer.body hist mul))
    (histOK : P[hist]?=some (LightHistogram.histogramBody fill))
    (procs : LightKaratsuba.Procs P mul half linear fill)
    {n w : ℕ} (x : Fin n → ℤ) (p : Coloring.Parameter (w+1)) (μ : ℕ → ℤ)
    (src params fields dst : ℕ)
    (read : Seg μ src (List.ofFn x)) (bits : μ params=(w:ℤ))
    (row : Seg μ fields (ColorParameters.fields p))
    (bound : ∀ i, |x i|≤(n:ℤ)) (fits : n<2^(w+1))
    (srcBelow : src+n≤fields) (paramsBelow : params<fields) (dstEq : dst=fields+6)
    (space : dst+4+12*n+12*2^(w+2)+(w+2)≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (large : (LightKaratsuba.wordBound (2^(w+2)) n:ℤ)≤lim.word)
    (depth : d+w+8≤lim.depth) :
    Meets lim P entry d [src,n,params,fields,dst] μ (time w n)
      (fun m out => m=((classList p x 2 (-1)).length:ℤ) ∧ Kept μ out fields ∧
        DenseRegistrySemantics.occ (classList p x 0 1) (classList p x 1 1)
          (classList p x 2 (-1)) (dst+1+4*n) (dst+1+5*n) out) := by
  let X := classList p x 0 1
  let Y := classList p x 1 1
  let Z := classList p x 2 (-1)
  let c := dst+1+6*n
  let a := c+n
  let b := a+n+1
  let t := b+n+1
  let work := t+n+1
  have lx : X.length≤n := length_classList_le .. 
  have ly : Y.length≤n := length_classList_le ..
  have lz : Z.length≤n := length_classList_le ..
  have workEq : work=dst+4+10*n := by dsimp [work,t,b,a,c]; omega
  have twoPow : 2*n<2^(w+2) := by rw [show w+2=(w+1)+1 by omega,pow_succ]; omega
  have powerFit : ((2^(w+2):ℕ):ℤ)≤lim.word := by omega
  have ptrBound : work+w+2≤lim.space := by omega
  have hx (col : Fin 3) (j : ℕ) (hj : j<(classList p x col.val 1).length) :
      |(classList p x col.val 1).getD j 0|≤(n:ℤ) := by
    have mem := (mem_lookup _ _).mpr ⟨j,hj,rfl⟩
    obtain ⟨i,_,h⟩ := (Coloring.mem_values ..).mp ((mem_classList p x col _).mp mem)
    rw [← h]; exact bound i
  have hz (j : ℕ) (hj : j<Z.length) : |Z.getD j 0|≤(n:ℤ) := by
    have mem := (mem_lookup _ _).mpr ⟨j,hj,rfl⟩
    obtain ⟨i,_,h⟩ := (Coloring.mem_negValues ..).mp ((mem_negClassList p x _).mp mem)
    rw [← h,abs_neg]; exact bound i
  have smallWord : (LightKaratsuba.wordBound (2^(w+2)) (max X.length Y.length):ℤ)≤lim.word := by
    apply le_trans _ large
    exact_mod_cast (show LightKaratsuba.wordBound (2^(w+2)) (max X.length Y.length)≤
        LightKaratsuba.wordBound (2^(w+2)) n by
      unfold LightKaratsuba.wordBound
      have mx := max_le lx ly
      gcongr)
  have powerCall := LightNatPower.program_meets (d:=d+1) (b:=2) (e:=w+2) μ (by omega)
    (fun j hj => (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans powerFit)
  have powerCall := DenseLibraryLifts.meets powerCall (DenseLibraryLifts.powerEmbed powOK)
  have colorCall := LightColorClasses.program_meets (lim:=lim) (d:=d+1) (src:=src) (colors:=c)
    (dst0:=a) (dst1:=b) (dst2:=t) (work:=work) (U:=n) p x hw fits.le
    (by dsimp [c]; omega) le_rfl le_rfl le_rfl le_rfl (by omega) powerFit (by omega)
    (by omega) read bound
  have colorCall := DenseLibraryLifts.meets colorCall (DenseLibraryLifts.colorEmbed colorOK)
  have f0 := row 0 (by simp [ColorParameters.fields])
  have f1 := row 1 (by simp [ColorParameters.fields])
  have f2 := row 2 (by simp [ColorParameters.fields])
  have f3 := row 3 (by simp [ColorParameters.fields])
  have f4 := row 4 (by simp [ColorParameters.fields])
  have f5 := row 5 (by simp [ColorParameters.fields])
  simp only [ColorParameters.fields,List.getElem_cons_zero,List.getElem_cons_succ,add_zero]
    at f0 f1 f2 f3 f4 f5
  have at1 : ((fields:ℤ)+1).toNat=fields+1 := by omega
  have at2 : ((fields:ℤ)+2).toNat=fields+2 := by omega
  have at3 : ((fields:ℤ)+3).toNat=fields+3 := by omega
  have at4 : ((fields:ℤ)+4).toNat=fields+4 := by omega
  have at5 : ((fields:ℤ)+5).toNat=fields+5 := by omega
  have cEq : c=dst+1+6*n := rfl
  have aEq : a=c+n := rfl
  have bEq : b=a+n+1 := rfl
  have tEq : t=b+n+1 := rfl
  have wEq : work=t+n+1 := rfl
  have widthFit := p.1.1.isLt
  have widthFit' := p.1.2.isLt
  have mapFit (pair : Bool × Bool) := (p.2 pair).isLt
  apply Meets.of_body self
  unfold body time
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (w+1:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bits]; first | omega | (ring_nf; omega)) | omega | (simp [bits] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, bits] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (c:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c]; first | omega | (ring_nf; omega)) | omega | (simp [c] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, c] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (a:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a]; first | omega | (ring_nf; omega)) | omega | (simp [a] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, a] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (b:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b]; first | omega | (ring_nf; omega)) | omega | (simp [b] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, b] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (t:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t]; first | omega | (ring_nf; omega)) | omega | (simp [t] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, t] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (work:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, work]; first | omega | (ring_nf; omega)) | omega | (simp [work] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, work] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen powerCall ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro _ _ ⟨rfl,rfl⟩; try with_unfolding_none refine Ends.skip ?_)
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen colorCall ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f0,f1,f2,f3,f4,f5,at1,at2,at3,at4,at5]; first | omega | (ring_nf; omega)) | omega | (simp [f0,f1,f2,f3,f4,f5,at1,at2,at3,at4,at5] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, f0,f1,f2,f3,f4,f5,at1,at2,at3,at4,at5] <;> omega)
    on_goal -1 => (rintro _ ν out; try with_unfolding_none refine Ends.skip ?_)
  have smallTime : SignedDensePipeline.time X.length Y.length Z.length (w+2) ≤
      SignedDensePipeline.time n n n (w+2) := by
    unfold SignedDensePipeline.time LightHistogram.histogramTime LightHistogram.countTime
    omega
  have call := SignedDensePipeline.run (d:=d+1) sigOK sh ga dns histOK procs ν
    (fun j => X.getD j 0) (fun j => Y.getD j 0) (fun j => Z.getD j 0)
    (a+1) X.length (b+1) Y.length (t+1) Z.length n (w+2) (dst+1+4*n) (dst+1+5*n) work fields
    (fun _ hj => out.values0.getD hj 0) (fun _ hj => out.values1.getD hj 0)
    (fun _ hj => out.values2.getD hj 0) (hx 0) (hx 1) hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega) twoPow
    (by omega) hw smallWord (by omega)
  have ha : ν a=(X.length:ℤ) := out.header0
  have hb : ν b=(Y.length:ℤ) := out.header1
  have ht : ν t=(Z.length:ℤ) := out.header2
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen call ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha,hb,ht]; first | omega | (ring_nf; omega)) | omega | (simp [ha,hb,ht] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, ha,hb,ht] <;> omega)
    on_goal -1 => (rintro r ν' ⟨hr,kept,ans⟩; try with_unfolding_none refine Ends.skip ?_)
  refine ⟨hr,fun j hj => (kept j hj).trans (out.kept j (by omega)),?_⟩
  intro j
  obtain ⟨label,bit,iffhit⟩ := ans j.val j.isLt
  have eqZ : Z.getD j.val 0=Z.get j := List.getD_eq_getElem _ _ j.isLt
  rw [eqZ] at label iffhit
  refine ⟨label,bit,iffhit.trans ?_⟩
  change (∃ i<X.length, ∃ h<Y.length, X.getD i 0+Y.getD h 0=Z.get j) ↔
    ∃ u∈X, ∃ v∈Y, u+v=Z.get j
  constructor
  · rintro ⟨i,hi,h,hh,e⟩
    exact ⟨_,(mem_lookup _ _).mpr ⟨i,hi,rfl⟩,_,(mem_lookup _ _).mpr ⟨h,hh,rfl⟩,e⟩
  · rintro ⟨u,hu,v,hv,e⟩
    obtain ⟨i,hi,rfl⟩ := (mem_lookup _ _).mp hu
    obtain ⟨h,hh,rfl⟩ := (mem_lookup _ _).mp hv
    exact ⟨i,hi,h,hh,e⟩

end ThreeSumFuture.ColoredDenseOccupancy

namespace ThreeSumFuture.DenseFrontierBudget
open Light ThreeSum ColorClassLists StageBounds Filter
open scoped Topology

set_option maxHeartbeats 3000000

def program (wrapper report : Stmt) : Program :=
  [wrapper,report,LightArgumentTable.stores 0 4,ColoredDenseOccupancy.body 4 5 11,
   LightNatPower.body,LightColorClasses.body 6 10,LightColorArray.body 7 8,
   powTableBody,LightColorIndex.body 9,LightMaskErase.body 9,LightClassFilter.body,
   SignedDensePipeline.body 12 13 14,DenseReadback.shift,DensePairProducer.body 15 16,
   DenseReadback.gather,LightHistogram.histogramBody 19,LightKaratsuba.body 16 17 18 19,
   halfBody,LightArray.linearBody,fillBody]

def need (n U : ℕ) : Need :=
  ⟨5+(U+1)^2+8192*(n+1)^5,70*(n+1),n+10⟩

theorem resources : PolyNeed need := by
  refine ⟨14,5,?_⟩
  intro n U
  simp [need,polyBound]
  constructor
  · ring_nf; omega
  constructor <;> ring_nf <;> omega

theorem minimum (n U : ℕ) : 5+(U+1)^2≤(need n U).word ∧
    1+6*n≤(need n U).cells ∧ 2≤(need n U).depth := by simp [need]; omega

theorem width_le (n : ℕ) : 2^(n.log2+2) ≤ 4*(n+1) := by
  have h := Nat.pow_log_le_add_one 2 n
  rw [Nat.log2_eq_log_two,pow_add]
  omega

private theorem scaled_width (w : ℕ) : (w+2)*2^w≤2*3^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    have h2 : 2*2^w≤(w+2)*2^w := Nat.mul_le_mul_right _ (by omega)
    simp only [pow_succ] at *
    nlinarith

theorem time_le (n w : ℕ) (fits : n<2^(w+1)) :
    ColoredDenseOccupancy.time w n≤40000*3^w := by
  have c := LightColorClasses.time_bound (w+1) n
  have k := Nat.le_trans (Nat.le_add_right _ _) (DenseRegistryTools.karaTime (w+2))
  have s := scaled_width w
  have bx : 2^w≤3^w := Nat.pow_le_pow_left (by decide) _
  have bn : n+1≤2*2^w := by rw [pow_succ] at fits; omega
  have cw : (w+2)*(n+1) ≤ (w+2)*(2*2^w) := Nat.mul_le_mul_left _ bn
  have wl : w+2≤(w+2)*2^w := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have pos : 0<3^w := by positivity
  unfold ColoredDenseOccupancy.time SignedDensePipeline.time LightNatPower.time
    LightHistogram.histogramTime LightHistogram.countTime fillTime
  rw [pow_add 3 w 2] at k
  rw [pow_add 2 w 2]
  norm_num at k ⊢
  have cw' : (w+2)*(n+1) ≤ 4*3^w := by nlinarith
  have boundColor : LightColorClasses.time (w+1) n≤4800*3^w := by nlinarith
  omega

theorem fifth (n : ℕ) (hn : 0<n) :
    (3^(n.log2))^5 ≤ n^8 := by
  have first := Nat.pow_le_pow_left (by decide : 3^5≤2^8) n.log2
  have hn2 : 2^n.log2≤n := by
    simpa only [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 hn.ne'
  calc
    _ = (3^5)^n.log2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (2^8)^n.log2 := first
    _ = (2^n.log2)^8 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ n^8 := Nat.pow_le_pow_left hn2 _

theorem exponent : PowerBound (fun n => ColoredDenseOccupancy.time n.log2 n) (8/5) := by
  intro δ hδ
  filter_upwards [(PowerBound.const 40000) δ hδ,eventually_ge_atTop (1:ℕ)] with n hC hn
  have npos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h5 : ((3^n.log2:ℕ):ℝ)^5≤(n:ℝ)^8 := by exact_mod_cast fifth n (by omega)
  have he : ((n:ℝ)^(8/5:ℝ))^5=(n:ℝ)^8 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul npos.le]
    norm_num
  have ht : ((3^n.log2:ℕ):ℝ)≤(n:ℝ)^(8/5:ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by positivity) (h5.trans_eq he.symm)
  have total : (ColoredDenseOccupancy.time n.log2 n:ℝ)≤40000*((3^n.log2:ℕ):ℝ) := by
    exact_mod_cast time_le n n.log2 Nat.lt_log2_self
  simp only [zero_add,Nat.cast_ofNat] at hC
  calc
    _ ≤ _ := total
    _ ≤ (n:ℝ)^δ*(n:ℝ)^(8/5:ℝ) := mul_le_mul hC ht (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add npos,add_comm]

theorem program_meets (wrapper report : Stmt) {lim : Limits} {n : ℕ}
    (x : Fin n → ℤ) (p : Coloring.Parameter (n.log2+1)) (μ : ℕ → ℤ)
    (src params fields dst depth U : ℕ) (read : Seg μ src (List.ofFn x))
    (bits : μ params=(n.log2:ℤ)) (row : Seg μ fields (ColorParameters.fields p))
    (bound : ∀ i, |x i|≤(n:ℤ)) (srcBelow : src+n≤fields) (paramsBelow : params<fields)
    (dstEq : dst=fields+6) (room : (need n U).Ok lim dst depth) :
    Meets lim (program wrapper report) 3 (depth+1) [src,n,params,fields,dst] μ
      (ColoredDenseOccupancy.time n.log2 n)
      (fun m out => m=((classList p x 2 (-1)).length:ℤ) ∧ Kept μ out fields ∧
        DenseRegistrySemantics.occ (classList p x 0 1) (classList p x 1 1)
          (classList p x 2 (-1)) (dst+1+4*n) (dst+1+5*n) out) := by
  let P := program wrapper report
  have c : LightColorClasses.Procs P 5 := ⟨6,7,8,9,10,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have a : LightKaratsuba.Procs P 16 17 18 19 := ⟨rfl,rfl,rfl,rfl⟩
  have small := width_le n
  have logle : n.log2≤n := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 n
  obtain ⟨word,cells,hw,dep⟩ := room
  simp only [need] at word cells dep
  have magnitude : LightKaratsuba.wordBound (2^(n.log2+2)) n≤8192*(n+1)^5 := by
    calc
      _ ≤ 128*(4*(n+1))^3*(n+1)^2 := by unfold LightKaratsuba.wordBound; gcongr
      _ = _ := by ring
  exact ColoredDenseOccupancy.run (P:=P) (power:=4) (signed:=11) (shift:=12) (dense:=13)
    (gather:=14) (hist:=15) rfl rfl c rfl rfl rfl rfl rfl a x p μ src params fields dst
    read bits row bound Nat.lt_log2_self srcBelow paramsBelow dstEq (by omega) hw
    ((Int.ofNat_le.mpr magnitude).trans (by omega)) (by omega)

end ThreeSumFuture.DenseFrontierBudget

namespace ThreeSumFuture.DenseFifthWidth
open Light

def body : Stmt :=
  .set 1 (k 0) ;;
  .while (k 5 *' v 1 <' v 0) (.set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

/-- Read-only rounding to a fifth, used on the bit length of the input. -/
theorem meets {P : Program} {entry d : ℕ} {lim : Limits}
    (slot : P[entry]?=some body) (μ : ℕ → ℤ) (h : ℕ)
    (word : ((h+5:ℕ):ℤ)≤lim.word) :
    Meets lim P entry d [h] μ (10*((h+4)/5)+10)
      (fun r ν => r=(((h+4)/5:ℕ):ℤ) ∧ ν=μ) := by
  refine .of_body slot ?_
  unfold body
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen 0 ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ=⟨frame [h,i],μ⟩) ((h+4)/5) (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    exact ⟨by (simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by (simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by (simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    refine ⟨by (simp [Limits.Addr, abs_le, -abs_mul] <;> omega), by (simp [Limits.Addr, abs_le, -abs_mul] <;> omega), ?_⟩
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.setToThen ((h+4)/5:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_
    exact ⟨rfl,rfl⟩

def exponent (w : ℕ) := w+1+(w+5)/5

theorem fits {n U : ℕ} (hU : U^5≤n^6) : U < 2^(exponent n.log2) := by
  let w := n.log2
  have hn : n<2^(w+1) := Nat.lt_log2_self
  have e : (w+1)*6≤exponent w*5 := by unfold exponent; omega
  have h : U^5 < (2^(exponent w))^5 := calc
    U^5 ≤ n^6 := hU
    _ < (2^(w+1))^6 := Nat.pow_lt_pow_left hn (by decide)
    _ = 2^((w+1)*6) := (pow_mul ..).symm
    _ ≤ 2^(exponent w*5) := Nat.pow_le_pow_right (by decide) e
    _ = (2^(exponent w))^5 := pow_mul ..
  exact lt_of_not_ge fun bad => (not_lt_of_ge (Nat.pow_le_pow_left bad 5)) h

theorem budget (n : ℕ) (hn : 0<n) :
    (2^(exponent n.log2))^5 ≤ 1024*n^6 := by
  let w := n.log2
  have low : 2^w≤n := by
    simpa only [w,Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 hn.ne'
  have e : exponent w*5 ≤ w*6+10 := by unfold exponent; omega
  calc
    _ = 2^(exponent w*5) := (pow_mul ..).symm
    _ ≤ 2^(w*6+10) := Nat.pow_le_pow_right (by decide) e
    _ = 1024*(2^w)^6 := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 6)


end ThreeSumFuture.DenseFifthWidth

namespace ThreeSumFuture.ModerateColoredOccupancy
open Light ThreeSum ColorClassLists

set_option maxHeartbeats 4500000
set_option maxRecDepth 14000

/-- The first five registers implement the actual mission interface. The exponent
and colors are read from prelude memory. The three class headers stay disjoint
from the two result segments and from the convolution workspace. -/
def body (power colors signed fifth : ℕ) : Stmt :=
  .set 5 (M (v 2) +' k 1) ;;
  .set 6 (v 4 +' k 1 +' k 6 *' v 1) ;;
  .set 7 (v 6 +' v 1) ;;
  .set 8 (v 7 +' v 1 +' k 1) ;;
  .set 9 (v 8 +' v 1 +' k 1) ;;
  .set 10 (v 9 +' v 1 +' k 1) ;;
  .call fifth [v 5] 13 ;;
  .set 14 (v 5 +' v 13) ;;
  .call power [k 2,v 14] 15 ;;
  .set 11 (k 4 *' v 15) ;;
  .call colors [v 0,v 1,v 5,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),
    M (v 3 +' k 3),M (v 3 +' k 4),M (v 3 +' k 5),v 6,v 7,v 8,v 9,v 10] 12 ;;
  .call signed [v 7 +' k 1,M (v 7),v 8 +' k 1,M (v 8),v 9 +' k 1,M (v 9),v 15,
    v 11,v 4 +' k 1 +' k 4 *' v 1,v 4 +' k 1 +' k 5 *' v 1,v 10] 0

def time (w n : ℕ) : ℕ :=
  10*((w+5)/5)+10+LightNatPower.time (DenseFifthWidth.exponent w)+LightColorClasses.time (w+1) n+
    SignedDensePipeline.time n n n (DenseFifthWidth.exponent w+2)+650

private theorem mem_lookup (l : List ℤ) (z : ℤ) :
    z ∈ l ↔ ∃ i<l.length, l.getD i 0=z := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans he⟩
  · rintro ⟨i,hi,he⟩
    rw [List.getD_eq_getElem _ _ hi] at he
    exact he ▸ List.getElem_mem hi

theorem run {P : Program} {entry power colors signed fifth shift dense gather hist mul half linear fill d : ℕ}
    {lim : Limits} (self : P[entry]?=some (body power colors signed fifth))
    (fifthOK : P[fifth]?=some DenseFifthWidth.body)
    (powOK : P[power]?=some LightNatPower.body) (colorOK : LightColorClasses.Procs P colors)
    (sigOK : P[signed]?=some (SignedDensePipeline.body shift dense gather))
    (sh : P[shift]?=some DenseReadback.shift) (ga : P[gather]?=some DenseReadback.gather)
    (dns : P[dense]?=some (DensePairProducer.body hist mul))
    (histOK : P[hist]?=some (LightHistogram.histogramBody fill))
    (procs : LightKaratsuba.Procs P mul half linear fill)
    {n w : ℕ} (x : Fin n → ℤ) (p : Coloring.Parameter (w+1)) (μ : ℕ → ℤ)
    (src params fields dst : ℕ)
    (read : Seg μ src (List.ofFn x)) (bits : μ params=(w:ℤ))
    (row : Seg μ fields (ColorParameters.fields p))
    (bound : ∀ i, |x i|≤((2^(DenseFifthWidth.exponent w):ℕ):ℤ)) (fits : n<2^(w+1))
    (srcBelow : src+n≤fields) (paramsBelow : params<fields) (dstEq : dst=fields+6)
    (space : dst+4+12*n+12*2^(DenseFifthWidth.exponent w+2)+(w+8)+DenseFifthWidth.exponent w≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (large : (LightKaratsuba.wordBound (2^(DenseFifthWidth.exponent w+2)) n:ℤ)≤lim.word)
    (depth : d+DenseFifthWidth.exponent w+8≤lim.depth) :
    Meets lim P entry d [src,n,params,fields,dst] μ (time w n)
      (fun m out => m=((classList p x 2 (-1)).length:ℤ) ∧ Kept μ out fields ∧
        DenseRegistrySemantics.occ (classList p x 0 1) (classList p x 1 1)
          (classList p x 2 (-1)) (dst+1+4*n) (dst+1+5*n) out) := by
  let ell := DenseFifthWidth.exponent w
  have ellLarge : w+1≤ell := by unfold ell DenseFifthWidth.exponent; omega
  let X := classList p x 0 1
  let Y := classList p x 1 1
  let Z := classList p x 2 (-1)
  let c := dst+1+6*n
  let a := c+n
  let b := a+n+1
  let t := b+n+1
  let work := t+n+1
  have lx : X.length≤n := length_classList_le .. 
  have ly : Y.length≤n := length_classList_le ..
  have lz : Z.length≤n := length_classList_le ..
  have workEq : work=dst+4+10*n := by dsimp [work,t,b,a,c]; omega
  have widthEq : (2:ℕ)^(ell+2)=4*2^ell := by rw [pow_add]; ring
  have powerPos := Nat.two_pow_pos ell
  have twoPow : 2*2^ell<2^(ell+2) := by omega
  change dst+4+12*n+12*2^(ell+2)+(w+8)+ell≤lim.space at space
  change d+ell+8≤lim.depth at depth
  have powerFit : ((2^(ell+2):ℕ):ℤ)≤lim.word := by omega
  have colorFit : ((2^(w+2):ℕ):ℤ)≤lim.word := by
    have h : (2:ℕ)^(w+2)≤2^(ell+2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Int.ofNat_le.mpr h).trans powerFit
  have capFit : ((2^ell:ℕ):ℤ)≤lim.word := by omega
  have fifthCall := DenseFifthWidth.meets (lim:=lim) (d:=d+1) fifthOK μ (w+1) (by omega)
  have ptrBound : work+w+2≤lim.space := by omega
  have hx (col : Fin 3) (j : ℕ) (hj : j<(classList p x col.val 1).length) :
      |(classList p x col.val 1).getD j 0|≤((2^ell:ℕ):ℤ) := by
    have mem := (mem_lookup _ _).mpr ⟨j,hj,rfl⟩
    obtain ⟨i,_,h⟩ := (Coloring.mem_values ..).mp ((mem_classList p x col _).mp mem)
    rw [← h]; exact bound i
  have hz (j : ℕ) (hj : j<Z.length) : |Z.getD j 0|≤((2^ell:ℕ):ℤ) := by
    have mem := (mem_lookup _ _).mpr ⟨j,hj,rfl⟩
    obtain ⟨i,_,h⟩ := (Coloring.mem_negValues ..).mp ((mem_negClassList p x _).mp mem)
    rw [← h,abs_neg]; exact bound i
  have smallWord : (LightKaratsuba.wordBound (2^(ell+2)) (max X.length Y.length):ℤ)≤lim.word := by
    apply le_trans _ large
    exact_mod_cast (show LightKaratsuba.wordBound (2^(ell+2)) (max X.length Y.length)≤
        LightKaratsuba.wordBound (2^(ell+2)) n by
      unfold LightKaratsuba.wordBound
      have mx := max_le lx ly
      gcongr)
  have powerCall := LightNatPower.program_meets (d:=d+1) (b:=2) (e:=ell) μ (by omega)
    (fun j hj => (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans capFit)
  have castPower : (2:ℤ)^ell=((2^ell:ℕ):ℤ) := by simp
  have castWidth : (2:ℤ)^(ell+2)=((2^(ell+2):ℕ):ℤ) := by simp
  have physicalWidth : (4:ℤ)*(2:ℤ)^ell=((2^(ell+2):ℕ):ℤ) := by rw [widthEq]; push_cast; ring
  have productWord : (4:ℤ)*(2:ℤ)^ell≤lim.word := physicalWidth.le.trans powerFit
  have powerCall := DenseLibraryLifts.meets powerCall (DenseLibraryLifts.powerEmbed powOK)
  have colorCall := LightColorClasses.program_meets (lim:=lim) (d:=d+1) (src:=src) (colors:=c)
    (dst0:=a) (dst1:=b) (dst2:=t) (work:=work) (U:=2^ell) p x hw fits.le
    (by dsimp [c]; omega) le_rfl le_rfl le_rfl le_rfl (by omega) colorFit capFit
    (by omega) read bound
  have colorCall := DenseLibraryLifts.meets colorCall (DenseLibraryLifts.colorEmbed colorOK)
  have f0 := row 0 (by simp [ColorParameters.fields])
  have f1 := row 1 (by simp [ColorParameters.fields])
  have f2 := row 2 (by simp [ColorParameters.fields])
  have f3 := row 3 (by simp [ColorParameters.fields])
  have f4 := row 4 (by simp [ColorParameters.fields])
  have f5 := row 5 (by simp [ColorParameters.fields])
  simp only [ColorParameters.fields,List.getElem_cons_zero,List.getElem_cons_succ,add_zero]
    at f0 f1 f2 f3 f4 f5
  have at1 : ((fields:ℤ)+1).toNat=fields+1 := by omega
  have at2 : ((fields:ℤ)+2).toNat=fields+2 := by omega
  have at3 : ((fields:ℤ)+3).toNat=fields+3 := by omega
  have at4 : ((fields:ℤ)+4).toNat=fields+4 := by omega
  have at5 : ((fields:ℤ)+5).toNat=fields+5 := by omega
  have cEq : c=dst+1+6*n := rfl
  have aEq : a=c+n := rfl
  have bEq : b=a+n+1 := rfl
  have tEq : t=b+n+1 := rfl
  have wEq : work=t+n+1 := rfl
  have widthFit := p.1.1.isLt
  have widthFit' := p.1.2.isLt
  have mapFit (pair : Bool × Bool) := (p.2 pair).isLt
  apply Meets.of_body self
  unfold body time
  change Ends lim P d _ _ (10*((w+5)/5)+10+LightNatPower.time ell+
    LightColorClasses.time (w+1) n+SignedDensePipeline.time n n n (ell+2)+650) _
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (w+1:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bits]; first | omega | (ring_nf; omega)) | omega | (simp [bits] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, bits] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (c:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c]; first | omega | (ring_nf; omega)) | omega | (simp [c] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, c] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (a:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a]; first | omega | (ring_nf; omega)) | omega | (simp [a] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, a] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (b:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, b]; first | omega | (ring_nf; omega)) | omega | (simp [b] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, b] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (t:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t]; first | omega | (ring_nf; omega)) | omega | (simp [t] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, t] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (work:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, work]; first | omega | (ring_nf; omega)) | omega | (simp [work] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, work] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen fifthCall ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro _ _ ⟨rfl,rfl⟩; try with_unfolding_none refine Ends.skip ?_)
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (ell:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ell,DenseFifthWidth.exponent]; first | omega | (ring_nf; omega)) | omega | (simp [ell,DenseFifthWidth.exponent] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, ell,DenseFifthWidth.exponent] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen powerCall ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    on_goal -1 => (rintro _ _ ⟨rfl,rfl⟩; try with_unfolding_none refine Ends.skip ?_)
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (2^(ell+2):ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, widthEq]; first | omega | (ring_nf; omega)) | omega | (simp [widthEq] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, widthEq] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen colorCall ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f0,f1,f2,f3,f4,f5,at1,at2,at3,at4,at5]; first | omega | (ring_nf; omega)) | omega | (simp [f0,f1,f2,f3,f4,f5,at1,at2,at3,at4,at5] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, f0,f1,f2,f3,f4,f5,at1,at2,at3,at4,at5] <;> omega)
    on_goal -1 => (rintro _ ν out; try with_unfolding_none refine Ends.skip ?_)
  have smallTime : SignedDensePipeline.time X.length Y.length Z.length (ell+2) ≤
      SignedDensePipeline.time n n n (ell+2) := by
    unfold SignedDensePipeline.time LightHistogram.histogramTime LightHistogram.countTime
    omega
  have call := SignedDensePipeline.run (d:=d+1) sigOK sh ga dns histOK procs ν
    (fun j => X.getD j 0) (fun j => Y.getD j 0) (fun j => Z.getD j 0)
    (a+1) X.length (b+1) Y.length (t+1) Z.length (2^ell) (ell+2) (dst+1+4*n) (dst+1+5*n) work fields
    (fun _ hj => out.values0.getD hj 0) (fun _ hj => out.values1.getD hj 0)
    (fun _ hj => out.values2.getD hj 0) (hx 0) (hx 1) hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega) twoPow
    (by omega) hw smallWord (by omega)
  have ha : ν a=(X.length:ℤ) := out.header0
  have hb : ν b=(Y.length:ℤ) := out.header1
  have ht : ν t=(Z.length:ℤ) := out.header2
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.callToThen call ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha,hb,ht]; first | omega | (ring_nf; omega)) | omega | (simp [ha,hb,ht] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, ha,hb,ht] <;> omega)
    on_goal -1 => (rintro r ν' ⟨hr,kept,ans⟩; try with_unfolding_none refine Ends.skip ?_)
  refine ⟨hr,fun j hj => (kept j hj).trans (out.kept j (by omega)),?_⟩
  intro j
  obtain ⟨label,bit,iffhit⟩ := ans j.val j.isLt
  have eqZ : Z.getD j.val 0=Z.get j := List.getD_eq_getElem _ _ j.isLt
  rw [eqZ] at label iffhit
  refine ⟨label,bit,iffhit.trans ?_⟩
  change (∃ i<X.length, ∃ h<Y.length, X.getD i 0+Y.getD h 0=Z.get j) ↔
    ∃ u∈X, ∃ v∈Y, u+v=Z.get j
  constructor
  · rintro ⟨i,hi,h,hh,e⟩
    exact ⟨_,(mem_lookup _ _).mpr ⟨i,hi,rfl⟩,_,(mem_lookup _ _).mpr ⟨h,hh,rfl⟩,e⟩
  · rintro ⟨u,hu,v,hv,e⟩
    obtain ⟨i,hi,rfl⟩ := (mem_lookup _ _).mp hu
    obtain ⟨h,hh,rfl⟩ := (mem_lookup _ _).mp hv
    exact ⟨i,hi,h,hh,e⟩

end ThreeSumFuture.ModerateColoredOccupancy

namespace ThreeSumFuture.ModerateFrontierBudget
open Light ThreeSum ColorClassLists StageBounds Filter
open scoped Topology

def program (wrapper report : Stmt) : Program :=
  (DenseFrontierBudget.program wrapper report).set 3 (ModerateColoredOccupancy.body 4 5 11 20)
    ++ [DenseFifthWidth.body]

def need (n U : ℕ) : Need :=
  ⟨5+(U+1)^2+524288*(n+1)^8,1000*(n+1)^2,25*(n+1)⟩

theorem resources : PolyNeed need := by
  refine ⟨21,8,?_⟩
  intro n U
  simp [need,polyBound]
  constructor
  · ring_nf; omega
  constructor <;> ring_nf <;> omega

theorem minimum (n U : ℕ) : 5+(U+1)^2≤(need n U).word ∧
    1+6*n≤(need n U).cells ∧ 2≤(need n U).depth := by
  simp [need]
  constructor <;> ring_nf <;> omega

private theorem scaled (w : ℕ) : (w+2)*2^w≤2*3^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    have h : 2*2^w≤(w+2)*2^w := Nat.mul_le_mul_right _ (by omega)
    simp only [pow_succ] at *
    nlinarith

theorem time_le (n w : ℕ) (hn : n<2^(w+1)) :
    ModerateColoredOccupancy.time w n≤50000*3^(DenseFifthWidth.exponent w) := by
  let e := DenseFifthWidth.exponent w
  have hwe : w≤e := by unfold e DenseFifthWidth.exponent; omega
  have hle : n<2^(e+1) := hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have old := DenseFrontierBudget.time_le n e hle
  have clr := LightColorClasses.time_bound (w+1) n
  have nbound : n+1≤2*2^e := by rw [pow_succ] at hle; omega
  have both := Nat.mul_le_mul (show w+2≤e+2 by omega) nbound
  have scaledBound := scaled e
  have colors : LightColorClasses.time (w+1) n≤4800*3^e := by nlinarith only [both,scaledBound,clr]
  have hExp : e<2^e := Nat.lt_two_pow_self
  have mono : 2^e≤3^e := Nat.pow_le_pow_left (by decide) e
  unfold ColoredDenseOccupancy.time LightNatPower.time at old
  unfold ModerateColoredOccupancy.time LightNatPower.time
  change _≤50000*3^e
  change 10*((w+5)/5)+10+(20*e+20)+LightColorClasses.time (w+1) n+
    SignedDensePipeline.time n n n (e+2)+650≤_
  omega

private theorem steps (e n : ℕ) (width : (2^e)^5 ≤ 1024*n^6) :
    (3^e)^205 ≤ 16^205*n^390 := by
  have ratio : (3^e)^41 ≤ (2^e)^65 := by
    calc
      _ = (3^41)^e := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ (2^65)^e := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  calc
    _ = ((3^e)^41)^5 := by simp only [←pow_mul]; congr 1 <;> ring
    _ ≤ ((2^e)^65)^5 := Nat.pow_le_pow_left ratio _
    _ = ((2^e)^5)^65 := by simp only [←pow_mul]; congr 1 <;> ring
    _ ≤ (1024*n^6)^65 := Nat.pow_le_pow_left width _
    _ = 1024^65*n^390 := by rw [mul_pow,←pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem exponent : PowerBound (fun n => ModerateColoredOccupancy.time n.log2 n) (78/41) := by
  intro δ hδ
  filter_upwards [(PowerBound.const 800000) δ hδ,eventually_ge_atTop (1:ℕ)] with n hC hn
  have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  let e := DenseFifthWidth.exponent n.log2
  have hbig : ((3^e:ℕ):ℝ)^205≤(16:ℝ)^205*(n:ℝ)^390 := by
    exact_mod_cast steps e n (DenseFifthWidth.budget n (by omega))
  have hR : ((n:ℝ)^(78/41:ℝ))^205=(n:ℝ)^390 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul pos.le]; norm_num
  have hSteps : ((3^e:ℕ):ℝ)≤16*(n:ℝ)^(78/41:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=205) (by decide) (by positivity)
    simpa only [mul_pow,hR] using hbig
  have hT : (ModerateColoredOccupancy.time n.log2 n:ℝ)≤50000*((3^e:ℕ):ℝ) := by
    exact_mod_cast time_le n n.log2 Nat.lt_log2_self
  simp only [zero_add,Nat.cast_ofNat] at hC
  calc
    _ ≤ 800000*(n:ℝ)^(78/41:ℝ) := by linarith only [hSteps,hT]
    _ ≤ (n:ℝ)^δ*(n:ℝ)^(78/41:ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [←Real.rpow_add pos,add_comm]

theorem width_le (n : ℕ) : 2^(DenseFifthWidth.exponent n.log2+2)≤16*(n+1)^2 := by
  let w := n.log2
  have gall : 2^w≤n+1 := by simpa only [w,Nat.log2_eq_log_two] using Nat.pow_log_le_add_one 2 n
  have h : DenseFifthWidth.exponent w+2≤w*2+4 := by unfold DenseFifthWidth.exponent; omega
  calc
    _ ≤ 2^(w*2+4) := Nat.pow_le_pow_right (by decide) h
    _ = 16*(2^w)^2 := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gall _)

theorem program_meets (wrapper report : Stmt) {lim : Limits} {n : ℕ}
    (x : Fin n → ℤ) (p : Coloring.Parameter (n.log2+1)) (μ : ℕ → ℤ)
    (src params fields dst depth U : ℕ) (read : Seg μ src (List.ofFn x))
    (bits : μ params=(n.log2:ℤ)) (row : Seg μ fields (ColorParameters.fields p))
    (bound : ∀ i, (x i).natAbs^5≤n^6) (srcBelow : src+n≤fields) (paramsBelow : params<fields)
    (dstEq : dst=fields+6) (room : (need n U).Ok lim dst depth) :
    Meets lim (program wrapper report) 3 (depth+1) [src,n,params,fields,dst] μ
      (ModerateColoredOccupancy.time n.log2 n)
      (fun m out => m=((classList p x 2 (-1)).length:ℤ) ∧ Kept μ out fields ∧
        DenseRegistrySemantics.occ (classList p x 0 1) (classList p x 1 1)
          (classList p x 2 (-1)) (dst+1+4*n) (dst+1+5*n) out) := by
  let P := program wrapper report
  have c : LightColorClasses.Procs P 5 := ⟨6,7,8,9,10,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have a : LightKaratsuba.Procs P 16 17 18 19 := ⟨rfl,rfl,rfl,rfl⟩
  have small := width_le n
  have logle : n.log2≤n := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 n
  have el : DenseFifthWidth.exponent n.log2≤2*(n+1) := by unfold DenseFifthWidth.exponent; omega
  have boundN (i : Fin n) : |x i|≤((2^(DenseFifthWidth.exponent n.log2):ℕ):ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (DenseFifthWidth.fits (bound i)).le
  obtain ⟨word,cells,hw,dep⟩ := room
  simp only [need] at word cells dep
  have magnitude : LightKaratsuba.wordBound (2^(DenseFifthWidth.exponent n.log2+2)) n≤524288*(n+1)^8 := by
    calc
      _ ≤ 128*(16*(n+1)^2)^3*(n+1)^2 := by unfold LightKaratsuba.wordBound; gcongr
      _ = _ := by ring
  have square : n+1≤(n+1)^2 := by nlinarith
  exact ModerateColoredOccupancy.run (P:=P) (power:=4) (signed:=11) (fifth:=20) (shift:=12)
    (dense:=13) (gather:=14) (hist:=15) rfl rfl rfl c rfl rfl rfl rfl rfl a x p μ src params fields dst
    read bits row boundN Nat.lt_log2_self srcBelow paramsBelow dstEq (by omega) hw
    ((Int.ofNat_le.mpr magnitude).trans (by omega)) (by omega)

end ThreeSumFuture.ModerateFrontierBudget

open Light ThreeSum ThreeSum.StageBounds

theorem solution :
    ∀ wrapper report : Stmt, ∃ (P : Program) (need : ℕ → ℕ → Need) (time : ℕ → ℕ),
      PolyNeed need ∧ PowerBound time (78/41) ∧
      (∀ n U, 5+(U+1)^2≤(need n U).word ∧ 1+6*n≤(need n U).cells ∧ 2≤(need n U).depth) ∧
      P[0]?=some wrapper ∧ P[1]?=some report ∧ P[2]?=some (LightArgumentTable.stores 0 4) ∧
      ∀ {lim : Limits} {n : ℕ} (x : Fin n → ℤ) (p : Coloring.Parameter (n.log2+1)) (μ : ℕ → ℤ)
        (src params fields dst depth U : ℕ),
        Seg μ src (List.ofFn x) → μ params=(n.log2:ℤ) → Seg μ fields (ColorParameters.fields p) →
        (∀ i, (x i).natAbs^5≤n^6) → src+n≤fields → params<fields → dst=fields+6 →
        (need n U).Ok lim dst depth →
        let xs := ColorClassLists.classList p x 0 1
        let ys := ColorClassLists.classList p x 1 1
        let zs := ColorClassLists.classList p x 2 (-1)
        Meets lim P 3 (depth+1) [src,n,params,fields,dst] μ (time n)
          (fun m out => m=(zs.length:ℤ) ∧ Kept μ out fields ∧ ∀ j : Fin zs.length,
            out (dst+1+4*n+j.val)=zs.get j ∧
            (out (dst+1+5*n+j.val)=0 ∨ out (dst+1+5*n+j.val)=1) ∧
            (out (dst+1+5*n+j.val)=1 ↔ ∃ a∈xs, ∃ b∈ys, a+b=zs.get j)) := by
  intro wrapper report
  refine ⟨ThreeSumFuture.ModerateFrontierBudget.program wrapper report,ThreeSumFuture.ModerateFrontierBudget.need,
    fun n => ThreeSumFuture.ModerateColoredOccupancy.time n.log2 n,ThreeSumFuture.ModerateFrontierBudget.resources,
    ThreeSumFuture.ModerateFrontierBudget.exponent,ThreeSumFuture.ModerateFrontierBudget.minimum,rfl,rfl,rfl,?_⟩
  exact ThreeSumFuture.ModerateFrontierBudget.program_meets wrapper report
