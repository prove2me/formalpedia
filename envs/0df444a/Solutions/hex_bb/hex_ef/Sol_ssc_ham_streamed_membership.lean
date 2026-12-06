-- Prove2me | solution 1 for ssc_ham_streamed_membership
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:34.67882+00:00
-- url     : https://prove2.me/submissions/9ca53cf2-3b2d-45ca-952a-83d367af0802

import Definitions.hex_77.hex_d7.Def_SscHamCheck
import Theorems.hex_e5.hex_17.Thm_ssc_ham_boundary_certificate
import Theorems.hex_7f.hex_4c.Thm_ssc_ham_empty_representative
import Theorems.hex_ac.hex_82.Thm_ssc_ham_color_test
import Theorems.hex_d5.hex_00.Thm_ssc_cover_priority_iff
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_32.hex_d9.Thm_ssc_polynomial_subset_decoder

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.SetMask Ssc.HamCuts Ssc.HamCheck

private theorem coversRank {m : ℕ} (T : Finset (Fin m)) (k : ℕ) (card : T.card=k) :
    ∃w : List Bool,w.length=BlockDigits.width m k ∧ BlockChoice.take m k w=T := by
  let A := T.image Fin.val
  have sub : A⊆Finset.range m := by intro i hi;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi;exact Finset.mem_range.mpr j.isLt
  have size : A.card=k := (Finset.card_image_of_injective _ Fin.val_injective).trans card
  obtain ⟨x,len,read⟩ := ssc_polynomial_subset_decoder.2 m k A sub size
  exact ⟨x,len,(congrArg (SetMask.read m) read).trans (CoverPiece.readBitmap m T)⟩

attribute [local irreducible] HamMasks.context HamMasks.endpoints HamMasks.valid HamColorGraph.good HamCompetitor.bad HamCheck.rejected
set_option maxHeartbeats 1400000

private theorem compete {m n : ℕ} (src dst : Fin m→Fin n) (G S T : Finset (Fin m)) (cols : List Bool) (same : T.card=S.card) :
    let ctx := HamMasks.context src dst G
    HamCompetitor.bad ctx (write S) (write T) cols=true ↔ validBits src dst G T=true ∧
      T.image src=S.image src ∧ T.image dst=S.image dst ∧
      HamColorGraph.good ctx (write S) (write T) cols=true ∧ T.sum indexWeight<S.sum indexWeight := by
  intro ctx
  have nsize : HamMasks.nSize ctx=n := by simp [ctx,HamMasks.context,HamMasks.nSize]
  have msize : HamMasks.mSize ctx=m := by simp [ctx,HamMasks.context,HamMasks.mSize]
  have prior : (∃i,CoverOracle.earlierAt S T i) ↔ T.sum indexWeight<S.sum indexWeight := by
    rw [ssc_cover_priority_iff,same];simp
  have ends (A : Finset (Fin m)) (b : Bool) : HamMasks.endpoints ctx (write A) b=write (A.image (if b then dst else src)) :=
    HamMasks.exactEnds src dst G A b
  have valid : HamMasks.valid ctx (write T)=validBits src dst G T := HamMasks.exactValid src dst G T
  simp only [HamCompetitor.bad,nsize,msize,valid,ends,HamCompetitor.equals,Bool.and_eq_true,
    decide_eq_true_eq,Bool.false_eq_true,if_false,if_true,HamCompetitor.lex,prior]
  tauto

private theorem acceptsColor {m n : ℕ} (src dst : Fin m→Fin n) (G S : Finset (Fin m))
    (cols : List Bool) (ht : 0<(terminals src dst S).card) :
    let U := terminals src dst S
    let a := U.orderIsoOfFin rfl ⟨0,ht⟩
    accepted (HamMasks.context src dst G) (write S) cols=testColor src dst G S a (HamColorGraph.color U cols) := by
  intro U a
  let ctx := HamMasks.context src dst G
  let s := write S
  let good (T : Finset (Fin m)) := HamColorGraph.good ctx s (write T) cols=true
  let less (T : Finset (Fin m)) := validBits src dst G T=true ∧ T.image src=S.image src ∧ T.image dst=S.image dst ∧ good T ∧ T.sum indexWeight<S.sum indexWeight
  have nEdges : HamMasks.mSize ctx=m := by simp [ctx,HamMasks.context,HamMasks.mSize]
  have sr : card ctx s=S.card := count src dst G S
  have bits : competitorWidth ctx s=BlockDigits.width m S.card := by rw [competitorWidth,nEdges,sr]
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  have bad : rejected ctx s cols=true ↔ ∃T : Finset (Fin m),T.card=S.card ∧ less T := by
    rw [noBad,nEdges,sr,bits]
    constructor
    · rintro ⟨w,hw,h⟩
      let T := BlockChoice.take m S.card w
      have size : T.card=S.card := BlockChoice.cardinality alu (Finset.card_le_univ S |>.trans_eq (by simp)) w hw
      rw [HamCompetitor.maskEq] at h
      exact ⟨T,size,(compete src dst G S T cols size).1 h⟩
    · rintro ⟨T,hT,h⟩
      obtain ⟨w,hw,rep⟩ := coversRank T S.card hT
      exact ⟨w,hw,by rw [HamCompetitor.maskEq,rep];exact (compete src dst G S T cols hT).2 h⟩
  apply Bool.eq_iff_iff.mpr
  simp only [accepted,testColor,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [show HamColorGraph.good (HamMasks.context src dst G) (write S) (write S) cols=_ from HamColorGraph.value src dst G S S cols ht]
  apply and_congr_right
  intro _
  change rejected ctx s cols=false ↔ _
  rw [←Bool.not_eq_true,bad]
  constructor
  · intro any_ T hT ok tails heads connects
    have eq := (Finset.mem_powersetCard.mp hT).2
    by_contra! h
    exact any_ ⟨T,eq,ok,tails,heads,(HamColorGraph.value src dst G S T cols ht).trans connects,h⟩
  · intro minimal
    rintro ⟨T,eq,valid,tail_,head_,connected,better⟩
    have connects := (HamColorGraph.value src dst G S T cols ht).symm.trans connected
    exact Nat.not_lt_of_ge (minimal T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,eq⟩) valid tail_ head_ connects) better

theorem solution {n m : ℕ} (src dst : Fin m→Fin n) (root : Fin n) (G S : Finset (Fin m)) :
    member (HamMasks.context src dst G) (write S)=true ↔ BoundaryMinimum src dst root G S := by
  let U := terminals src dst S
  let ctx := HamMasks.context src dst G
  have countU := termCount src dst G S
  by_cases has : 0<U.card
  · let a := U.orderIsoOfFin rfl ⟨0,has⟩
    rw [ssc_ham_boundary_certificate src dst root G S a]
    rw [member,countU,if_neg (Nat.ne_of_gt has),Bool.and_eq_true,HamMasks.exactValid]
    have valideq : validBits src dst G S=true ↔ Valid src dst G S := by simp [validBits,Valid,Finset.card_image_iff]
    rw [valideq,QuantifiedScan.existsWord]
    apply and_congr_right
    intro valid
    have width_ : colorWidth ctx (write S)=HamColorWords.width U.card := by rw [colorWidth,countU]
    constructor
    · rintro ⟨w,_,ok⟩
      exact ⟨HamColorGraph.color U w,(ssc_ham_color_test src dst G S valid a _).1 ((acceptsColor src dst G S w has).symm.trans ok)⟩
    · rintro ⟨c,accept⟩
      obtain ⟨w,hw,same⟩ := someColor U c
      refine ⟨w,width_.symm ▸ hw,?_⟩
      rw [acceptsColor src dst G S w has]
      exact same ▸ (ssc_ham_color_test src dst G S valid a c).2 accept
  · have empty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact has (Finset.card_pos.mpr ⟨src i,Finset.mem_union_left _ (Finset.mem_image_of_mem src hi)⟩)
    subst S
    simp [member,termCount,terminals,ssc_ham_empty_representative src dst root G]
