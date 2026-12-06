-- Prove2me | solution 1 for ssc_cover_stream_minimum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:39:40.075515+00:00
-- url     : https://prove2.me/submissions/07cea3d3-66d6-4abc-a0b6-666d4ce7ac61

import Theorems.hex_9c.hex_b9.Thm_ssc_cover_stream_optimum
import Theorems.hex_96.hex_12.Thm_ssc_cover_parameter_capacity
import Theorems.hex_c1.hex_ae.Thm_ssc_cover_stream_family
import Theorems.hex_92.hex_35.Thm_ssc_small_canonical
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Definitions.hex_0b.hex_e0.Def_SscCoverVisit
import Definitions.hex_67.hex_ed.Def_SscCoverExternal
import Theorems.hex_b0.hex_90.Thm_ssc_sparse_set_cover_workflow
import Theorems.hex_36.hex_9e.Thm_ssc_set_cover_sparsification_workflow

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.CoverParameters

theorem solution :
    ∃P : TapeTask.Program,∃e c : ℕ, 0<c ∧ ∀{n m k B R : ℕ} (sets : Fin m→Finset (Fin n)),
      (∀i,(sets i).card≤k) → 2≤B → (CoverExternal.config sets k).length≤B → n+1≤B → m≤B →
      CoverGuess.width n (groups n)≤B → 0<R →
      (∀C∈CoverOptimum.parts sets k,∀j<2^CoverGuess.width n (groups n),
        2^⌈(c:ℝ)*cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
          (CoverMinimum.cursor n (groups n) j)).s⌉₊≤R) →
      let v := CoverOptimum.value sets (CoverOptimum.parts sets k) (n+1)
      let g := (d n m k)^(ell n)
      Executes P e B (g^2*2^(k*ell n)+g*(2^CoverGuess.width n (groups n)*R))
        (threeWords (CoverExternal.config sets k) (SetMask.write (∅:Finset (Fin m))) (natWord (n+1)))
        (threeWords (CoverExternal.config sets k) [] (natWord v)) ∧ v≤n+1 ∧ coverAnswer sets (CoverMinimum.finalValue n v) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  obtain ⟨Q,dQ,c,pos,solve⟩ := ssc_sparse_set_cover_workflow
  let V := invoke CoverVisit.inCode CoverVisit.outCode Q
  obtain ⟨u,call⟩ := CoverVisit.run Q dQ
  obtain ⟨e,all_⟩ := ssc_set_cover_sparsification_workflow V u alu
  refine ⟨SparseFold.program (CanonicalTask.test alu) V alu,e,c,pos,?_⟩
  intro n m k B R sets arity big cfg nlen mlen wlen posR prices v g
  let env_ := CoverNative.env sets (groups n)
  let W := CoverGuess.width n (groups n)
  let G := small (CoverStream.family sets) (ell n)
  let ok := fun a : List Bool=>∃t≤n+1,a=natWord t
  have fit (a : List Bool) (h : ok a) : a.length≤B := by obtain ⟨t,b,rfl⟩ := h; rw [lengthNat]; omega
  have seed : ok (natWord (n+1)) := ⟨_,le_rfl,rfl⟩
  obtain ⟨ctx,envSize⟩ := CoverExternal.cfgSpace sets k
  have envFit : env_.length≤B := envSize.trans cfg
  have ellFit : ell n≤B := by
    apply max_le (by omega)
    exact (Nat.div_le_self n _).trans (by omega)
  have qFit : limit n m k≤B := by rw [limitEq]; exact (Nat.min_le_left ..).trans mlen
  have visit (C : Finset (Fin m)) (mem : C∈CoverOptimum.parts sets k) (a : List Bool) (good : ok a) :
      ok (CoverOptimum.update sets a C) ∧ Executes V u B (2^W*R)
        (threeWords env_ (SetMask.write C) a) (threeWords env_ (SetMask.write C) (CoverOptimum.update sets a C)) := by
    obtain ⟨t,ht,rfl⟩ := good
    let D := CoverRestrict.restricted sets C
    have lower : CoverOptimum.visit sets C t≤t := CoverMinimum.bounded D (groupsPos n) t _
    rw [CoverOptimum.update,lengthNat]
    refine ⟨⟨_,lower.trans ht,rfl⟩,?_⟩
    apply call env_ (SetMask.write C) (natWord t) (natWord (CoverOptimum.visit sets C t)) big
        (Nat.mul_pos (Nat.two_pow_pos _) posR) (by simpa using lower)
        (RecursiveDriver.fit3 envFit (by simpa [SetMask.write] using mlen) (by simpa using ht.trans nlen))
    intro H hH slim
    have eq := CoverVisit.reduced sets C (groups n)
    change CoverVisit.subenv env_ (SetMask.write C)=CoverNative.env D (groups n) at eq
    rw [eq] at slim ⊢
    exact (solve D (groupsPos n) (big.trans hH) slim (wlen.trans hH) ((ht.trans nlen).trans hH) posR (prices C mem)).1
  obtain ⟨trace,valid⟩ := all_ sets env_ (natWord (n+1)) (CoverOptimum.update sets) ok big (ctx.trans cfg) envFit (by omega) mlen ellFit qFit
    arity (Nat.mul_pos (Nat.two_pow_pos W) posR) seed fit visit
  have folded := CoverOptimum.fold sets (CoverOptimum.parts sets k) (n+1)
  change (CoverStream.instances sets (ell n) (limit n m k)).foldl (CoverOptimum.update sets) (natWord (n+1))=natWord v at folded
  rw [folded] at trace valid
  obtain ⟨t,ht,eq⟩ := valid
  have veq : v=t := by simpa only [lengthNat] using congrArg List.length eq
  have count : G.card≤g := by
    obtain ⟨_,_,canonical⟩ := ssc_cover_stream_family sets
    exact (ssc_small_canonical sets arity _ (fun S h=>(canonical S).1 h)).trans (ssc_cover_parameter_capacity n m k).le
  exact ⟨weaken trace (by omega) le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left count _))
    (Nat.mul_le_mul_right _ count)),veq ▸ ht,ssc_cover_stream_optimum sets k arity⟩
