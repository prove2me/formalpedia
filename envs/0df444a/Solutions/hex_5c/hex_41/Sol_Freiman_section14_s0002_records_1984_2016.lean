-- Prove2me | solution 1 for Freiman.section14_s0002_records_1984_2016
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-20T06:47:24.402354+00:00
-- url     : https://prove2.me/submissions/10871879-f676-459b-8bad-640bb93e7b04

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
import Definitions.hex_4b.hex_55.Def_Freiman_section14Model
import Mathlib.Data.Fintype.Pi

open Freiman
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace M7Section14Sep18
instance (r : CertRectangle) : Decidable (certRectangleValid r) := by
  unfold certRectangleValid
  infer_instance
instance (t : CertThreshold) : Decidable (certThresholdDataValid t) := by
  unfold certThresholdDataValid
  infer_instance
instance (z : CertField) (q : ℚ) : Decidable (certCoefficientBoundValid z q) := by
  unfold certCoefficientBoundValid
  infer_instance
instance (w : CertWitness) : Decidable (certWitnessValid w) := by
  unfold certWitnessValid
  infer_instance
instance (C : Section14Catalog) (S : Section14State) (caseId : ℕ)
    (gs : ℕ × Section14Spec) : Decidable (section14SpecValid C S caseId gs) := by
  unfold section14SpecValid
  infer_instance
instance (C : Section14Catalog) (S : Section14State) (p : Section14Plan) :
    Decidable (section14PlanValid C S p) := by
  unfold section14PlanValid
  infer_instance
instance (outer inner : CertRectangle) : Decidable (section14RectangleContains outer inner) := by
  unfold section14RectangleContains
  infer_instance
instance (C : Section14Catalog) (si : ℕ) (r : Section14Record) :
    Decidable (section14RecordValid C si r) := by
  unfold section14RecordValid
  infer_instance
instance (C : Section14Catalog) (si parent goal : ℕ) (branch : ℤ) :
    Decidable (section14Recorded C si parent goal branch) := by
  unfold section14Recorded
  infer_instance
instance (C : Section14Catalog) (si : ℕ) : Decidable (section14Coverage C si) := by
  unfold section14Coverage
  infer_instance
instance (C : Section14Catalog) (si : ℕ) : Decidable (section14StateValid C si) := by
  unfold section14StateValid
  infer_instance
end M7Section14Sep18

open Freiman
set_option maxRecDepth 100000
set_option synthInstance.maxSize 100000
set_option Elab.async false
namespace M7Section14Sep18

def RecordDataValid (C : Section14Catalog) (si : ℕ) (r : Section14Record) : Prop :=
  let S := section14State C si
  let p := section14Proof C r.proofId
  0 < r.goal ∧ r.goal ≤ C.goals.length ∧ 0 < r.proofId ∧ r.proofId ≤ C.proofs.length ∧
  (section14Branch C (section14Goal C r.goal) r.branch).2 ≠ .automatic ∧
  (∀ b ∈ section14Parents C S, b.branch ∈ r.parents →
    section14Bound C p.lowerBound ∈ section14RecordConditions C r b ∧
    section14Bound C p.upperBound ∈ section14RecordConditions C r b) ∧
  ∃ a ∈ C.assignments, a.proofId = r.proofId ∧ si ∈ a.states ∧
    0 < a.witnessId ∧ a.witnessId ≤ C.witnesses.length ∧
    let w := section14Witness C a.witnessId
    w.firstThreshold = p.lowerBound.threshold ∧ w.secondThreshold = p.upperBound.threshold ∧
    section14RectangleContains w.rectangle S.rectangle

instance (C : Section14Catalog) (si : ℕ) (r : Section14Record) :
    Decidable (RecordDataValid C si r) := by
  unfold RecordDataValid
  infer_instance

theorem recordValid_of_data (C : Section14Catalog) (si : ℕ) (r : Section14Record)
    (hnum : ∀ a ∈ C.assignments, certWitnessValid
      (section14PairWitness C (section14Proof C a.proofId) (section14Witness C a.witnessId)))
    (h : RecordDataValid C si r) : section14RecordValid C si r := by
  rcases h with ⟨hg0,hg1,hp0,hp1,hbranch,hconditions,a,ha,hp,hs,hw0,hw1,hl,hu,hrect⟩
  have hv := hnum a ha
  rw [hp] at hv
  exact ⟨hg0,hg1,hp0,hp1,hbranch,hconditions,a,ha,hp,hs,hw0,hw1,hl,hu,hrect,hv⟩

theorem recordValid_all_of_data (C : Section14Catalog) (si : ℕ)
    (hnum : ∀ a ∈ C.assignments, certWitnessValid
      (section14PairWitness C (section14Proof C a.proofId) (section14Witness C a.witnessId)))
    (h : ∀ r ∈ C.records, si ∈ r.states → RecordDataValid C si r) :
    ∀ r ∈ C.records, si ∈ r.states → section14RecordValid C si r := by
  intro r hr hs
  exact recordValid_of_data C si r hnum (h r hr hs)
end M7Section14Sep18

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
namespace Section14Records_2_1984_2016
private theorem valid1984 : RecordDataValid section14Catalog 2 (⟨197,(0),[1,2,5,6,13,14],[170],453⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨453,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],454⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1985 : RecordDataValid section14Catalog 2 (⟨197,(1),[1,2,5,6,13,14],[170],454⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨454,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],455⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1986 : RecordDataValid section14Catalog 2 (⟨197,(2),[1,2,5,6,13,14],[170],453⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨453,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],454⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1987 : RecordDataValid section14Catalog 2 (⟨197,(3),[1,2,5,6,13,14],[170],455⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨455,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],456⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1988 : RecordDataValid section14Catalog 2 (⟨197,(4),[1,2,5,6,13,14],[170],456⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨456,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],457⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1989 : RecordDataValid section14Catalog 2 (⟨197,(5),[1,2,5,6,13,14],[170],453⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨453,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],454⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1990 : RecordDataValid section14Catalog 2 (⟨197,(6),[1,2,5,6,13,14],[170],454⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨454,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],455⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1991 : RecordDataValid section14Catalog 2 (⟨197,(7),[1,2,5,6,13,14],[170],453⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨453,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],454⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1992 : RecordDataValid section14Catalog 2 (⟨197,(8),[1,2,5,6,13,14],[170],455⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨455,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],456⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1993 : RecordDataValid section14Catalog 2 (⟨197,(9),[1,2,5,6,13,14],[170],456⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨456,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],457⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1994 : RecordDataValid section14Catalog 2 (⟨197,(10),[1,2,5,6,13,14],[170],457⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨457,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],458⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1995 : RecordDataValid section14Catalog 2 (⟨197,(11),[1,2,5,6,13,14],[170],457⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨457,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],458⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1996 : RecordDataValid section14Catalog 2 (⟨197,(12),[1,2,5,6,13,14],[170],457⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨457,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],458⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1997 : RecordDataValid section14Catalog 2 (⟨197,(13),[1,2,5,6,13,14],[170],457⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨457,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],458⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1998 : RecordDataValid section14Catalog 2 (⟨197,(14),[1,2,5,6,13,14],[170],456⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨456,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],457⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1999 : RecordDataValid section14Catalog 2 (⟨197,(15),[1,2,5,6,13,14],[170],458⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨458,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],459⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2000 : RecordDataValid section14Catalog 2 (⟨197,(16),[1,2,5,6,13,14],[170],458⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨458,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],459⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2001 : RecordDataValid section14Catalog 2 (⟨197,(17),[1,2,5,6,13,14],[170],458⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨458,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],459⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2002 : RecordDataValid section14Catalog 2 (⟨197,(18),[1,2,5,6,13,14],[170],458⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨458,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],459⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2003 : RecordDataValid section14Catalog 2 (⟨197,(19),[1,2,5,6,13,14],[170],458⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨458,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],459⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2004 : RecordDataValid section14Catalog 2 (⟨197,(20),[1,2,5,6,13,14],[170],459⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨459,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],460⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2005 : RecordDataValid section14Catalog 2 (⟨197,(21),[1,2,5,6,13,14],[170],459⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨459,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],460⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2006 : RecordDataValid section14Catalog 2 (⟨197,(22),[1,2,5,6,13,14],[170],459⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨459,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],460⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2007 : RecordDataValid section14Catalog 2 (⟨197,(23),[1,2,5,6,13,14],[170],459⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨459,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],460⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2008 : RecordDataValid section14Catalog 2 (⟨197,(24),[1,2,5,6,13,14],[170],459⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨459,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],460⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2009 : RecordDataValid section14Catalog 2 (⟨200,(0),[1,2,5,6,13,14],[170],704⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨704,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],705⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2010 : RecordDataValid section14Catalog 2 (⟨200,(1),[1,2,5,6,13,14],[170],704⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨704,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],705⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2011 : RecordDataValid section14Catalog 2 (⟨200,(2),[1,2,5,6,13,14],[170],704⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨704,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],705⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2012 : RecordDataValid section14Catalog 2 (⟨200,(3),[1,2,5,6,13,14],[170],704⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨704,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],705⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2013 : RecordDataValid section14Catalog 2 (⟨200,(4),[1,2,5,6,13,14],[170],704⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨704,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],705⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2014 : RecordDataValid section14Catalog 2 (⟨200,(5),[1,2,5,6,13,14],[170],705⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨705,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],706⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2015 : RecordDataValid section14Catalog 2 (⟨200,(6),[1,2,5,6,13,14],[170],705⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨705,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],706⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
theorem _root_.solution : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1984).take 32, section14RecordValid section14Catalog 2 r := by
  intro hnum
  have he : ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1984).take 32 = [⟨197,(0),[1,2,5,6,13,14],[170],453⟩,⟨197,(1),[1,2,5,6,13,14],[170],454⟩,⟨197,(2),[1,2,5,6,13,14],[170],453⟩,⟨197,(3),[1,2,5,6,13,14],[170],455⟩,⟨197,(4),[1,2,5,6,13,14],[170],456⟩,⟨197,(5),[1,2,5,6,13,14],[170],453⟩,⟨197,(6),[1,2,5,6,13,14],[170],454⟩,⟨197,(7),[1,2,5,6,13,14],[170],453⟩,⟨197,(8),[1,2,5,6,13,14],[170],455⟩,⟨197,(9),[1,2,5,6,13,14],[170],456⟩,⟨197,(10),[1,2,5,6,13,14],[170],457⟩,⟨197,(11),[1,2,5,6,13,14],[170],457⟩,⟨197,(12),[1,2,5,6,13,14],[170],457⟩,⟨197,(13),[1,2,5,6,13,14],[170],457⟩,⟨197,(14),[1,2,5,6,13,14],[170],456⟩,⟨197,(15),[1,2,5,6,13,14],[170],458⟩,⟨197,(16),[1,2,5,6,13,14],[170],458⟩,⟨197,(17),[1,2,5,6,13,14],[170],458⟩,⟨197,(18),[1,2,5,6,13,14],[170],458⟩,⟨197,(19),[1,2,5,6,13,14],[170],458⟩,⟨197,(20),[1,2,5,6,13,14],[170],459⟩,⟨197,(21),[1,2,5,6,13,14],[170],459⟩,⟨197,(22),[1,2,5,6,13,14],[170],459⟩,⟨197,(23),[1,2,5,6,13,14],[170],459⟩,⟨197,(24),[1,2,5,6,13,14],[170],459⟩,⟨200,(0),[1,2,5,6,13,14],[170],704⟩,⟨200,(1),[1,2,5,6,13,14],[170],704⟩,⟨200,(2),[1,2,5,6,13,14],[170],704⟩,⟨200,(3),[1,2,5,6,13,14],[170],704⟩,⟨200,(4),[1,2,5,6,13,14],[170],704⟩,⟨200,(5),[1,2,5,6,13,14],[170],705⟩,⟨200,(6),[1,2,5,6,13,14],[170],705⟩] := by decide +kernel
  rw [he]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1984
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1985
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1986
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1987
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1988
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1989
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1990
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1991
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1992
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1993
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1994
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1995
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1996
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1997
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1998
  · exact recordValid_of_data section14Catalog 2 _ hnum valid1999
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2000
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2001
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2002
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2003
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2004
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2005
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2006
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2007
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2008
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2009
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2010
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2011
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2012
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2013
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2014
  · exact recordValid_of_data section14Catalog 2 _ hnum valid2015
end Section14Records_2_1984_2016

#print axioms solution
