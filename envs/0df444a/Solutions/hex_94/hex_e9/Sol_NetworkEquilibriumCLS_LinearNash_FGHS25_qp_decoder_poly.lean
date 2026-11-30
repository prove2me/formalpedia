-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.qp_decoder_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:45:12.954251+00:00
-- url     : https://prove2.me/submissions/d0b74246-c8b7-42d1-96a2-a20e935bc647

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_a3.hex_57.Def_NetworkEquilibriumCLS_LinearNash_FGHS25QP
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
set_option autoImplicit false

namespace QEDec
open Turing.MultiTapeTM
open LinearChoresCLS.Codec

def Hd (p : List Bool × List Bool) : List Bool :=
  NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat
    [(ratsOf p.2).1.headD 0, (ratsOf p.2).1.tail.headD 0]

open Encoding (encRat) in
theorem Hd_poly : ComputableInPolyTime Hd (encPair encBits encBits) encBits := by
  have hr : ComputableTidilyInPolyTime (fun p : List Bool × List Bool => (ratsOf p.2).1)
      (encPair encBits encBits) (encList encRat) :=
    ratsOf_poly.fst'.comp (ComputableTidilyInPolyTime.snd _ _)
  have h0 : ComputableTidilyInPolyTime (fun p : List Bool × List Bool => (ratsOf p.2).1.headD 0)
      (encPair encBits encBits) encRat :=
    (ComputableTidilyInPolyTime.headD (encA := encRat) 0).comp hr
  have h1 : ComputableTidilyInPolyTime (fun p : List Bool × List Bool => (ratsOf p.2).1.tail.headD 0)
      (encPair encBits encBits) encRat :=
    (ComputableTidilyInPolyTime.headD (encA := encRat) 0).comp
      ((ComputableTidilyInPolyTime.tail (encA := encRat)).comp hr)
  have hl : ComputableTidilyInPolyTime (fun p : List Bool × List Bool =>
      [(ratsOf p.2).1.headD 0, (ratsOf p.2).1.tail.headD 0]) (encPair encBits encBits) (encList encRat) :=
    ComputableTidilyInPolyTime.cons' h0 (ComputableTidilyInPolyTime.cons' h1 (ComputableTidilyInPolyTime.const []))
  exact .of_tidy (lnRatList_poly.comp hl)

end QEDec

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 QEDec LinearChoresCLS.Codec

theorem solution : ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime g ∧
    ∀ (gates : List TLGate) (ε δ' : ℚ) (z : Fin (mV gates) → ℚ),
      g (pairCode (encTL gates ε δ') (encVector z)) = encVector (fun i : Fin 2 => z (inIdx gates i)) := by
  obtain ⟨g, hg, sg⟩ := NadlerCLS.decoder_of_clib Hd Hd_poly
  refine ⟨g, hg, fun gates ε δ' z => ?_⟩
  unfold pairCode
  rw [sg]
  have hm : 2 ≤ mV gates := by unfold mV nV; omega
  have hz : ratsOf (encVector z) = (List.ofFn z, []) := by
    have := ratsOf_spec (List.ofFn z) []
    simpa [encVector] using this
  unfold Hd
  rw [hz]
  obtain ⟨k, hk⟩ : ∃ k, mV gates = k + 2 := ⟨mV gates - 2, by omega⟩
  have e0 : (List.ofFn z).headD 0 = z (inIdx gates 0) := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    rw [List.getElem?_ofFn]; simp [inIdx]; rw [dif_pos (by omega)]; rfl
  have e1 : (List.ofFn z).tail.headD 0 = z (inIdx gates 1) := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_tail]
    rw [List.getElem?_ofFn]; simp [inIdx]; rw [dif_pos (by omega)]; rfl
  simp only [encVector, e0, e1, List.ofFn_succ, List.ofFn_zero]
  rfl

