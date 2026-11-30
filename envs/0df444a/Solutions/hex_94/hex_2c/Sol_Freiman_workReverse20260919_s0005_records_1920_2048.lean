-- Prove2me | solution 1 for Freiman.workReverse20260919_s0005_records_1920_2048
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-20T07:11:24.566978+00:00
-- url     : https://prove2.me/submissions/cea91a35-2a48-4518-beaa-96751b419ab8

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


namespace WorkReverseInterface_Freiman_workReverse20260919_s0005_records_1920_1952
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
namespace Section14Records_5_1920_1952
private theorem valid1920 : RecordDataValid section14Catalog 5 (⟨86,(10),[1,5,6,13],[170],18⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨18,[1,2,3,4,5,6,7,8,13,14,15,16],18⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1921 : RecordDataValid section14Catalog 5 (⟨86,(11),[1,5,6,13],[170],397⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨397,[1,2,3,4,5,6,7,8,13,14,15,16],398⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1922 : RecordDataValid section14Catalog 5 (⟨86,(12),[1,5,6,13],[170],397⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨397,[1,2,3,4,5,6,7,8,13,14,15,16],398⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1923 : RecordDataValid section14Catalog 5 (⟨86,(13),[1,5,6,13],[170],397⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨397,[1,2,3,4,5,6,7,8,13,14,15,16],398⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1924 : RecordDataValid section14Catalog 5 (⟨86,(14),[1,5,6,13],[170],396⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨396,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],397⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1925 : RecordDataValid section14Catalog 5 (⟨86,(15),[1,5,6,13],[170],21⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨21,[1,2,3,4,5,6,7,8,13,14,15,16],21⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1926 : RecordDataValid section14Catalog 5 (⟨86,(16),[1,5,6,13],[170],398⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨398,[1,2,3,4,5,6,7,8,13,14,15,16],399⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1927 : RecordDataValid section14Catalog 5 (⟨86,(17),[1,5,6,13],[170],398⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨398,[1,2,3,4,5,6,7,8,13,14,15,16],399⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1928 : RecordDataValid section14Catalog 5 (⟨86,(18),[1,5,6,13],[170],398⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨398,[1,2,3,4,5,6,7,8,13,14,15,16],399⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1929 : RecordDataValid section14Catalog 5 (⟨86,(19),[1,5,6,13],[170],398⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨398,[1,2,3,4,5,6,7,8,13,14,15,16],399⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1930 : RecordDataValid section14Catalog 5 (⟨86,(20),[1,5,6,13],[170],24⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨24,[1,2,3,4,5,6,7,8,13,14,15,16],24⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1931 : RecordDataValid section14Catalog 5 (⟨86,(21),[1,5,6,13],[170],399⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨399,[1,2,3,4,5,6,7,8,13,14,15,16],400⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1932 : RecordDataValid section14Catalog 5 (⟨86,(22),[1,5,6,13],[170],399⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨399,[1,2,3,4,5,6,7,8,13,14,15,16],400⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1933 : RecordDataValid section14Catalog 5 (⟨86,(23),[1,5,6,13],[170],399⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨399,[1,2,3,4,5,6,7,8,13,14,15,16],400⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1934 : RecordDataValid section14Catalog 5 (⟨86,(24),[1,5,6,13],[170],399⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨399,[1,2,3,4,5,6,7,8,13,14,15,16],400⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1935 : RecordDataValid section14Catalog 5 (⟨89,(0),[1,5,6,13],[170],400⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨400,[1,4,5,6,8,9,10,12,13,16],401⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1936 : RecordDataValid section14Catalog 5 (⟨89,(1),[1,5,6,13],[170],401⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨401,[1,4,5,6,8,9,10,12,13,16],402⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1937 : RecordDataValid section14Catalog 5 (⟨89,(2),[1,5,6,13],[170],402⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨402,[1,4,5,6,8,9,10,12,13,16],403⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1938 : RecordDataValid section14Catalog 5 (⟨89,(3),[1,5,6,13],[170],403⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨403,[1,4,5,6,8,9,10,12,13,16],404⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1939 : RecordDataValid section14Catalog 5 (⟨89,(4),[1,5,6,13],[170],400⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨400,[1,4,5,6,8,9,10,12,13,16],401⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1940 : RecordDataValid section14Catalog 5 (⟨89,(5),[1,5,6,13],[170],401⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨401,[1,4,5,6,8,9,10,12,13,16],402⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1941 : RecordDataValid section14Catalog 5 (⟨89,(6),[1,5,6,13],[170],404⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨404,[1,4,5,6,8,9,10,12,13,16],405⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1942 : RecordDataValid section14Catalog 5 (⟨89,(7),[1,5,6,13],[170],403⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨403,[1,4,5,6,8,9,10,12,13,16],404⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1943 : RecordDataValid section14Catalog 5 (⟨89,(8),[1,5,6,13],[170],400⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨400,[1,4,5,6,8,9,10,12,13,16],401⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1944 : RecordDataValid section14Catalog 5 (⟨89,(9),[1,5,6,13],[170],401⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨401,[1,4,5,6,8,9,10,12,13,16],402⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1945 : RecordDataValid section14Catalog 5 (⟨89,(10),[1,5,6,13],[170],402⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨402,[1,4,5,6,8,9,10,12,13,16],403⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1946 : RecordDataValid section14Catalog 5 (⟨89,(11),[1,5,6,13],[170],403⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨403,[1,4,5,6,8,9,10,12,13,16],404⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1947 : RecordDataValid section14Catalog 5 (⟨89,(12),[1,5,6,13],[170],400⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨400,[1,4,5,6,8,9,10,12,13,16],401⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1948 : RecordDataValid section14Catalog 5 (⟨89,(13),[1,5,6,13],[170],401⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨401,[1,4,5,6,8,9,10,12,13,16],402⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1949 : RecordDataValid section14Catalog 5 (⟨89,(14),[1,5,6,13],[170],405⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨405,[1,4,5,6,8,9,10,12,13,16],406⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1950 : RecordDataValid section14Catalog 5 (⟨89,(15),[1,5,6,13],[170],403⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨403,[1,4,5,6,8,9,10,12,13,16],404⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1951 : RecordDataValid section14Catalog 5 (⟨92,(0),[1,5,6,13],[170],406⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨406,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],407⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
theorem _root_.Freiman.workReverse20260919_s0005_records_1920_1952 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1920).take 32, section14RecordValid section14Catalog 5 r := by
  intro hnum
  have he : ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1920).take 32 = [⟨86,(10),[1,5,6,13],[170],18⟩,⟨86,(11),[1,5,6,13],[170],397⟩,⟨86,(12),[1,5,6,13],[170],397⟩,⟨86,(13),[1,5,6,13],[170],397⟩,⟨86,(14),[1,5,6,13],[170],396⟩,⟨86,(15),[1,5,6,13],[170],21⟩,⟨86,(16),[1,5,6,13],[170],398⟩,⟨86,(17),[1,5,6,13],[170],398⟩,⟨86,(18),[1,5,6,13],[170],398⟩,⟨86,(19),[1,5,6,13],[170],398⟩,⟨86,(20),[1,5,6,13],[170],24⟩,⟨86,(21),[1,5,6,13],[170],399⟩,⟨86,(22),[1,5,6,13],[170],399⟩,⟨86,(23),[1,5,6,13],[170],399⟩,⟨86,(24),[1,5,6,13],[170],399⟩,⟨89,(0),[1,5,6,13],[170],400⟩,⟨89,(1),[1,5,6,13],[170],401⟩,⟨89,(2),[1,5,6,13],[170],402⟩,⟨89,(3),[1,5,6,13],[170],403⟩,⟨89,(4),[1,5,6,13],[170],400⟩,⟨89,(5),[1,5,6,13],[170],401⟩,⟨89,(6),[1,5,6,13],[170],404⟩,⟨89,(7),[1,5,6,13],[170],403⟩,⟨89,(8),[1,5,6,13],[170],400⟩,⟨89,(9),[1,5,6,13],[170],401⟩,⟨89,(10),[1,5,6,13],[170],402⟩,⟨89,(11),[1,5,6,13],[170],403⟩,⟨89,(12),[1,5,6,13],[170],400⟩,⟨89,(13),[1,5,6,13],[170],401⟩,⟨89,(14),[1,5,6,13],[170],405⟩,⟨89,(15),[1,5,6,13],[170],403⟩,⟨92,(0),[1,5,6,13],[170],406⟩] := by decide +kernel
  rw [he]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1920
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1921
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1922
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1923
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1924
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1925
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1926
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1927
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1928
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1929
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1930
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1931
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1932
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1933
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1934
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1935
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1936
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1937
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1938
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1939
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1940
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1941
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1942
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1943
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1944
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1945
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1946
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1947
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1948
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1949
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1950
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1951
end Section14Records_5_1920_1952

end WorkReverseInterface_Freiman_workReverse20260919_s0005_records_1920_1952


namespace WorkReverseInterface_Freiman_workReverse20260919_s0005_records_1952_1984
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
namespace Section14Records_5_1952_1984
private theorem valid1952 : RecordDataValid section14Catalog 5 (⟨92,(1),[1,5,6,13],[170],407⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨407,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],408⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1953 : RecordDataValid section14Catalog 5 (⟨92,(2),[1,5,6,13],[170],406⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨406,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],407⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1954 : RecordDataValid section14Catalog 5 (⟨92,(3),[1,5,6,13],[170],408⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨408,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],409⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1955 : RecordDataValid section14Catalog 5 (⟨92,(4),[1,5,6,13],[170],409⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨409,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],410⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1956 : RecordDataValid section14Catalog 5 (⟨92,(5),[1,5,6,13],[170],409⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨409,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],410⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1957 : RecordDataValid section14Catalog 5 (⟨92,(6),[1,5,6,13],[170],409⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨409,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],410⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1958 : RecordDataValid section14Catalog 5 (⟨92,(7),[1,5,6,13],[170],409⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨409,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],410⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1959 : RecordDataValid section14Catalog 5 (⟨92,(8),[1,5,6,13],[170],410⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨410,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],411⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1960 : RecordDataValid section14Catalog 5 (⟨92,(9),[1,5,6,13],[170],410⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨410,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],411⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1961 : RecordDataValid section14Catalog 5 (⟨92,(10),[1,5,6,13],[170],410⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨410,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],411⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1962 : RecordDataValid section14Catalog 5 (⟨92,(11),[1,5,6,13],[170],410⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨410,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],411⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1963 : RecordDataValid section14Catalog 5 (⟨92,(12),[1,5,6,13],[170],411⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨411,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],412⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1964 : RecordDataValid section14Catalog 5 (⟨92,(13),[1,5,6,13],[170],411⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨411,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],412⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1965 : RecordDataValid section14Catalog 5 (⟨92,(14),[1,5,6,13],[170],411⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨411,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],412⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1966 : RecordDataValid section14Catalog 5 (⟨92,(15),[1,5,6,13],[170],411⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨411,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],412⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1967 : RecordDataValid section14Catalog 5 (⟨95,(0),[1,5,6,13],[170],412⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨412,[1,4,5,6,8,9,10,12,13,16],413⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1968 : RecordDataValid section14Catalog 5 (⟨95,(1),[1,5,6,13],[170],412⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨412,[1,4,5,6,8,9,10,12,13,16],413⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1969 : RecordDataValid section14Catalog 5 (⟨95,(2),[1,5,6,13],[170],412⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨412,[1,4,5,6,8,9,10,12,13,16],413⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1970 : RecordDataValid section14Catalog 5 (⟨95,(3),[1,5,6,13],[170],412⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨412,[1,4,5,6,8,9,10,12,13,16],413⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1971 : RecordDataValid section14Catalog 5 (⟨95,(4),[1,5,6,13],[170],413⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨413,[1,4,5,6,8,9,10,12,13,16],414⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1972 : RecordDataValid section14Catalog 5 (⟨95,(5),[1,5,6,13],[170],413⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨413,[1,4,5,6,8,9,10,12,13,16],414⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1973 : RecordDataValid section14Catalog 5 (⟨95,(6),[1,5,6,13],[170],413⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨413,[1,4,5,6,8,9,10,12,13,16],414⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1974 : RecordDataValid section14Catalog 5 (⟨95,(7),[1,5,6,13],[170],413⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨413,[1,4,5,6,8,9,10,12,13,16],414⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1975 : RecordDataValid section14Catalog 5 (⟨95,(8),[1,5,6,13],[170],414⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨414,[1,4,5,6,8,9,10,12,13,16],415⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1976 : RecordDataValid section14Catalog 5 (⟨95,(9),[1,5,6,13],[170],415⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨415,[1,4,5,6,8,9,10,12,13,16],416⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1977 : RecordDataValid section14Catalog 5 (⟨95,(10),[1,5,6,13],[170],414⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨414,[1,4,5,6,8,9,10,12,13,16],415⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1978 : RecordDataValid section14Catalog 5 (⟨95,(11),[1,5,6,13],[170],416⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨416,[1,4,5,6,8,9,10,12,13,16],417⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1979 : RecordDataValid section14Catalog 5 (⟨95,(12),[1,5,6,13],[170],417⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨417,[1,4,5,6,8,9,10,12,13,16],418⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1980 : RecordDataValid section14Catalog 5 (⟨95,(13),[1,5,6,13],[170],417⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨417,[1,4,5,6,8,9,10,12,13,16],418⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1981 : RecordDataValid section14Catalog 5 (⟨95,(14),[1,5,6,13],[170],417⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨417,[1,4,5,6,8,9,10,12,13,16],418⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1982 : RecordDataValid section14Catalog 5 (⟨95,(15),[1,5,6,13],[170],417⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨417,[1,4,5,6,8,9,10,12,13,16],418⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1983 : RecordDataValid section14Catalog 5 (⟨96,(0),[1,5,6,13],[170],418⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨418,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],419⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
theorem _root_.Freiman.workReverse20260919_s0005_records_1952_1984 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1952).take 32, section14RecordValid section14Catalog 5 r := by
  intro hnum
  have he : ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1952).take 32 = [⟨92,(1),[1,5,6,13],[170],407⟩,⟨92,(2),[1,5,6,13],[170],406⟩,⟨92,(3),[1,5,6,13],[170],408⟩,⟨92,(4),[1,5,6,13],[170],409⟩,⟨92,(5),[1,5,6,13],[170],409⟩,⟨92,(6),[1,5,6,13],[170],409⟩,⟨92,(7),[1,5,6,13],[170],409⟩,⟨92,(8),[1,5,6,13],[170],410⟩,⟨92,(9),[1,5,6,13],[170],410⟩,⟨92,(10),[1,5,6,13],[170],410⟩,⟨92,(11),[1,5,6,13],[170],410⟩,⟨92,(12),[1,5,6,13],[170],411⟩,⟨92,(13),[1,5,6,13],[170],411⟩,⟨92,(14),[1,5,6,13],[170],411⟩,⟨92,(15),[1,5,6,13],[170],411⟩,⟨95,(0),[1,5,6,13],[170],412⟩,⟨95,(1),[1,5,6,13],[170],412⟩,⟨95,(2),[1,5,6,13],[170],412⟩,⟨95,(3),[1,5,6,13],[170],412⟩,⟨95,(4),[1,5,6,13],[170],413⟩,⟨95,(5),[1,5,6,13],[170],413⟩,⟨95,(6),[1,5,6,13],[170],413⟩,⟨95,(7),[1,5,6,13],[170],413⟩,⟨95,(8),[1,5,6,13],[170],414⟩,⟨95,(9),[1,5,6,13],[170],415⟩,⟨95,(10),[1,5,6,13],[170],414⟩,⟨95,(11),[1,5,6,13],[170],416⟩,⟨95,(12),[1,5,6,13],[170],417⟩,⟨95,(13),[1,5,6,13],[170],417⟩,⟨95,(14),[1,5,6,13],[170],417⟩,⟨95,(15),[1,5,6,13],[170],417⟩,⟨96,(0),[1,5,6,13],[170],418⟩] := by decide +kernel
  rw [he]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1952
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1953
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1954
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1955
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1956
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1957
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1958
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1959
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1960
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1961
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1962
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1963
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1964
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1965
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1966
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1967
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1968
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1969
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1970
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1971
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1972
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1973
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1974
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1975
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1976
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1977
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1978
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1979
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1980
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1981
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1982
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1983
end Section14Records_5_1952_1984

end WorkReverseInterface_Freiman_workReverse20260919_s0005_records_1952_1984


namespace WorkReverseInterface_Freiman_workReverse20260919_s0005_records_1984_2016
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
namespace Section14Records_5_1984_2016
private theorem valid1984 : RecordDataValid section14Catalog 5 (⟨96,(1),[1,5,6,13],[170],419⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨419,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],420⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1985 : RecordDataValid section14Catalog 5 (⟨96,(2),[1,5,6,13],[170],420⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨420,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],421⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1986 : RecordDataValid section14Catalog 5 (⟨96,(3),[1,5,6,13],[170],421⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨421,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],422⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1987 : RecordDataValid section14Catalog 5 (⟨96,(4),[1,5,6,13],[170],422⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨422,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],423⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1988 : RecordDataValid section14Catalog 5 (⟨96,(5),[1,5,6,13],[170],419⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨419,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],420⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1989 : RecordDataValid section14Catalog 5 (⟨96,(6),[1,5,6,13],[170],420⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨420,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],421⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1990 : RecordDataValid section14Catalog 5 (⟨96,(7),[1,5,6,13],[170],421⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨421,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],422⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1991 : RecordDataValid section14Catalog 5 (⟨96,(8),[1,5,6,13],[170],418⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨418,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],419⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1992 : RecordDataValid section14Catalog 5 (⟨96,(9),[1,5,6,13],[170],419⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨419,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],420⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1993 : RecordDataValid section14Catalog 5 (⟨96,(10),[1,5,6,13],[170],420⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨420,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],421⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1994 : RecordDataValid section14Catalog 5 (⟨96,(11),[1,5,6,13],[170],421⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨421,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],422⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1995 : RecordDataValid section14Catalog 5 (⟨96,(12),[1,5,6,13],[170],423⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨423,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],424⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1996 : RecordDataValid section14Catalog 5 (⟨96,(13),[1,5,6,13],[170],419⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨419,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],420⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1997 : RecordDataValid section14Catalog 5 (⟨96,(14),[1,5,6,13],[170],420⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨420,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],421⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1998 : RecordDataValid section14Catalog 5 (⟨96,(15),[1,5,6,13],[170],421⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨421,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],422⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid1999 : RecordDataValid section14Catalog 5 (⟨100,(0),[1,5,6,13],[170],424⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨424,[1,4,5,6,8,9,10,12,13,16],425⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2000 : RecordDataValid section14Catalog 5 (⟨100,(1),[1,5,6,13],[170],425⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨425,[1,4,5,6,8,9,10,12,13,16],426⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2001 : RecordDataValid section14Catalog 5 (⟨100,(2),[1,5,6,13],[170],426⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨426,[1,4,5,6,8,9,10,12,13,16],427⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2002 : RecordDataValid section14Catalog 5 (⟨100,(3),[1,5,6,13],[170],427⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨427,[1,4,5,6,8,9,10,12,13,16],428⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2003 : RecordDataValid section14Catalog 5 (⟨101,(0),[1,5,6,13],[170],428⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨428,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],429⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2004 : RecordDataValid section14Catalog 5 (⟨101,(1),[1,5,6,13],[170],429⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨429,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],430⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2005 : RecordDataValid section14Catalog 5 (⟨101,(2),[1,5,6,13],[170],430⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨430,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],431⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2006 : RecordDataValid section14Catalog 5 (⟨101,(3),[1,5,6,13],[170],431⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨431,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],432⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2007 : RecordDataValid section14Catalog 5 (⟨101,(4),[1,5,6,13],[170],432⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨432,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],433⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2008 : RecordDataValid section14Catalog 5 (⟨101,(5),[1,5,6,13],[170],429⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨429,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],430⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2009 : RecordDataValid section14Catalog 5 (⟨101,(6),[1,5,6,13],[170],430⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨430,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],431⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2010 : RecordDataValid section14Catalog 5 (⟨101,(7),[1,5,6,13],[170],431⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨431,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],432⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2011 : RecordDataValid section14Catalog 5 (⟨101,(8),[1,5,6,13],[170],428⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨428,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],429⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2012 : RecordDataValid section14Catalog 5 (⟨101,(9),[1,5,6,13],[170],429⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨429,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],430⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2013 : RecordDataValid section14Catalog 5 (⟨101,(10),[1,5,6,13],[170],430⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨430,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],431⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2014 : RecordDataValid section14Catalog 5 (⟨101,(11),[1,5,6,13],[170],431⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨431,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],432⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2015 : RecordDataValid section14Catalog 5 (⟨101,(12),[1,5,6,13],[170],433⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨433,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],434⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
theorem _root_.Freiman.workReverse20260919_s0005_records_1984_2016 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1984).take 32, section14RecordValid section14Catalog 5 r := by
  intro hnum
  have he : ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1984).take 32 = [⟨96,(1),[1,5,6,13],[170],419⟩,⟨96,(2),[1,5,6,13],[170],420⟩,⟨96,(3),[1,5,6,13],[170],421⟩,⟨96,(4),[1,5,6,13],[170],422⟩,⟨96,(5),[1,5,6,13],[170],419⟩,⟨96,(6),[1,5,6,13],[170],420⟩,⟨96,(7),[1,5,6,13],[170],421⟩,⟨96,(8),[1,5,6,13],[170],418⟩,⟨96,(9),[1,5,6,13],[170],419⟩,⟨96,(10),[1,5,6,13],[170],420⟩,⟨96,(11),[1,5,6,13],[170],421⟩,⟨96,(12),[1,5,6,13],[170],423⟩,⟨96,(13),[1,5,6,13],[170],419⟩,⟨96,(14),[1,5,6,13],[170],420⟩,⟨96,(15),[1,5,6,13],[170],421⟩,⟨100,(0),[1,5,6,13],[170],424⟩,⟨100,(1),[1,5,6,13],[170],425⟩,⟨100,(2),[1,5,6,13],[170],426⟩,⟨100,(3),[1,5,6,13],[170],427⟩,⟨101,(0),[1,5,6,13],[170],428⟩,⟨101,(1),[1,5,6,13],[170],429⟩,⟨101,(2),[1,5,6,13],[170],430⟩,⟨101,(3),[1,5,6,13],[170],431⟩,⟨101,(4),[1,5,6,13],[170],432⟩,⟨101,(5),[1,5,6,13],[170],429⟩,⟨101,(6),[1,5,6,13],[170],430⟩,⟨101,(7),[1,5,6,13],[170],431⟩,⟨101,(8),[1,5,6,13],[170],428⟩,⟨101,(9),[1,5,6,13],[170],429⟩,⟨101,(10),[1,5,6,13],[170],430⟩,⟨101,(11),[1,5,6,13],[170],431⟩,⟨101,(12),[1,5,6,13],[170],433⟩] := by decide +kernel
  rw [he]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1984
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1985
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1986
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1987
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1988
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1989
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1990
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1991
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1992
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1993
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1994
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1995
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1996
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1997
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1998
  · exact recordValid_of_data section14Catalog 5 _ hnum valid1999
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2000
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2001
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2002
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2003
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2004
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2005
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2006
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2007
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2008
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2009
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2010
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2011
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2012
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2013
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2014
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2015
end Section14Records_5_1984_2016

end WorkReverseInterface_Freiman_workReverse20260919_s0005_records_1984_2016


namespace WorkReverseInterface_Freiman_workReverse20260919_s0005_records_2016_2048
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
namespace Section14Records_5_2016_2048
private theorem valid2016 : RecordDataValid section14Catalog 5 (⟨101,(13),[1,5,6,13],[170],429⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨429,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],430⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2017 : RecordDataValid section14Catalog 5 (⟨101,(14),[1,5,6,13],[170],430⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨430,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],431⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2018 : RecordDataValid section14Catalog 5 (⟨101,(15),[1,5,6,13],[170],431⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨431,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],432⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2019 : RecordDataValid section14Catalog 5 (⟨104,(0),[1,5,6,13],[170],434⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨434,[1,4,5,6,8,9,10,12,13,16],435⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2020 : RecordDataValid section14Catalog 5 (⟨104,(1),[1,5,6,13],[170],434⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨434,[1,4,5,6,8,9,10,12,13,16],435⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2021 : RecordDataValid section14Catalog 5 (⟨104,(2),[1,5,6,13],[170],434⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨434,[1,4,5,6,8,9,10,12,13,16],435⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2022 : RecordDataValid section14Catalog 5 (⟨104,(3),[1,5,6,13],[170],434⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨434,[1,4,5,6,8,9,10,12,13,16],435⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2023 : RecordDataValid section14Catalog 5 (⟨104,(4),[1,5,6,13],[170],434⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨434,[1,4,5,6,8,9,10,12,13,16],435⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2024 : RecordDataValid section14Catalog 5 (⟨104,(5),[1,5,6,13],[170],435⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨435,[1,4,5,6,8,9,10,12,13,16],436⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2025 : RecordDataValid section14Catalog 5 (⟨104,(6),[1,5,6,13],[170],435⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨435,[1,4,5,6,8,9,10,12,13,16],436⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2026 : RecordDataValid section14Catalog 5 (⟨104,(7),[1,5,6,13],[170],435⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨435,[1,4,5,6,8,9,10,12,13,16],436⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2027 : RecordDataValid section14Catalog 5 (⟨104,(8),[1,5,6,13],[170],435⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨435,[1,4,5,6,8,9,10,12,13,16],436⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2028 : RecordDataValid section14Catalog 5 (⟨104,(9),[1,5,6,13],[170],435⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨435,[1,4,5,6,8,9,10,12,13,16],436⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2029 : RecordDataValid section14Catalog 5 (⟨104,(10),[1,5,6,13],[170],436⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨436,[1,4,5,6,8,9,10,12,13,16],437⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2030 : RecordDataValid section14Catalog 5 (⟨104,(11),[1,5,6,13],[170],437⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨437,[1,4,5,6,8,9,10,12,13,16],438⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2031 : RecordDataValid section14Catalog 5 (⟨104,(12),[1,5,6,13],[170],438⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨438,[1,4,5,6,8,9,10,12,13,16],439⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2032 : RecordDataValid section14Catalog 5 (⟨104,(13),[1,5,6,13],[170],437⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨437,[1,4,5,6,8,9,10,12,13,16],438⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2033 : RecordDataValid section14Catalog 5 (⟨104,(14),[1,5,6,13],[170],439⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨439,[1,4,5,6,8,9,10,12,13,16],440⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2034 : RecordDataValid section14Catalog 5 (⟨104,(15),[1,5,6,13],[170],436⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨436,[1,4,5,6,8,9,10,12,13,16],437⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2035 : RecordDataValid section14Catalog 5 (⟨104,(16),[1,5,6,13],[170],440⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨440,[1,4,5,6,8,9,10,12,13,16],441⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2036 : RecordDataValid section14Catalog 5 (⟨104,(17),[1,5,6,13],[170],440⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨440,[1,4,5,6,8,9,10,12,13,16],441⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2037 : RecordDataValid section14Catalog 5 (⟨104,(18),[1,5,6,13],[170],440⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨440,[1,4,5,6,8,9,10,12,13,16],441⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2038 : RecordDataValid section14Catalog 5 (⟨104,(19),[1,5,6,13],[170],440⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨440,[1,4,5,6,8,9,10,12,13,16],441⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2039 : RecordDataValid section14Catalog 5 (⟨104,(20),[1,5,6,13],[170],436⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨436,[1,4,5,6,8,9,10,12,13,16],437⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2040 : RecordDataValid section14Catalog 5 (⟨104,(21),[1,5,6,13],[170],437⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨437,[1,4,5,6,8,9,10,12,13,16],438⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2041 : RecordDataValid section14Catalog 5 (⟨104,(22),[1,5,6,13],[170],438⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨438,[1,4,5,6,8,9,10,12,13,16],439⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2042 : RecordDataValid section14Catalog 5 (⟨104,(23),[1,5,6,13],[170],437⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨437,[1,4,5,6,8,9,10,12,13,16],438⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2043 : RecordDataValid section14Catalog 5 (⟨104,(24),[1,5,6,13],[170],439⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨439,[1,4,5,6,8,9,10,12,13,16],440⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2044 : RecordDataValid section14Catalog 5 (⟨106,(0),[1,5,6,13],[170],441⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨441,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],442⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2045 : RecordDataValid section14Catalog 5 (⟨106,(1),[1,5,6,13],[170],442⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨442,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],443⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2046 : RecordDataValid section14Catalog 5 (⟨106,(2),[1,5,6,13],[170],441⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨441,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],442⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
private theorem valid2047 : RecordDataValid section14Catalog 5 (⟨106,(3),[1,5,6,13],[170],443⟩) := by
  unfold RecordDataValid
  refine ⟨?_,?_,?_,?_,?_,?_,(⟨443,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],444⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
theorem _root_.Freiman.workReverse20260919_s0005_records_2016_2048 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 2016).take 32, section14RecordValid section14Catalog 5 r := by
  intro hnum
  have he : ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 2016).take 32 = [⟨101,(13),[1,5,6,13],[170],429⟩,⟨101,(14),[1,5,6,13],[170],430⟩,⟨101,(15),[1,5,6,13],[170],431⟩,⟨104,(0),[1,5,6,13],[170],434⟩,⟨104,(1),[1,5,6,13],[170],434⟩,⟨104,(2),[1,5,6,13],[170],434⟩,⟨104,(3),[1,5,6,13],[170],434⟩,⟨104,(4),[1,5,6,13],[170],434⟩,⟨104,(5),[1,5,6,13],[170],435⟩,⟨104,(6),[1,5,6,13],[170],435⟩,⟨104,(7),[1,5,6,13],[170],435⟩,⟨104,(8),[1,5,6,13],[170],435⟩,⟨104,(9),[1,5,6,13],[170],435⟩,⟨104,(10),[1,5,6,13],[170],436⟩,⟨104,(11),[1,5,6,13],[170],437⟩,⟨104,(12),[1,5,6,13],[170],438⟩,⟨104,(13),[1,5,6,13],[170],437⟩,⟨104,(14),[1,5,6,13],[170],439⟩,⟨104,(15),[1,5,6,13],[170],436⟩,⟨104,(16),[1,5,6,13],[170],440⟩,⟨104,(17),[1,5,6,13],[170],440⟩,⟨104,(18),[1,5,6,13],[170],440⟩,⟨104,(19),[1,5,6,13],[170],440⟩,⟨104,(20),[1,5,6,13],[170],436⟩,⟨104,(21),[1,5,6,13],[170],437⟩,⟨104,(22),[1,5,6,13],[170],438⟩,⟨104,(23),[1,5,6,13],[170],437⟩,⟨104,(24),[1,5,6,13],[170],439⟩,⟨106,(0),[1,5,6,13],[170],441⟩,⟨106,(1),[1,5,6,13],[170],442⟩,⟨106,(2),[1,5,6,13],[170],441⟩,⟨106,(3),[1,5,6,13],[170],443⟩] := by decide +kernel
  rw [he]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2016
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2017
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2018
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2019
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2020
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2021
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2022
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2023
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2024
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2025
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2026
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2027
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2028
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2029
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2030
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2031
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2032
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2033
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2034
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2035
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2036
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2037
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2038
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2039
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2040
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2041
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2042
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2043
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2044
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2045
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2046
  · exact recordValid_of_data section14Catalog 5 _ hnum valid2047
end Section14Records_5_2016_2048

end WorkReverseInterface_Freiman_workReverse20260919_s0005_records_2016_2048

open Freiman
namespace M7Section14Sep18
universe u

theorem all_of_take_drop {α : Type u} (P : α → Prop) (xs : List α) (n : ℕ)
    (ht : ∀ x ∈ xs.take n, P x) (hd : ∀ x ∈ xs.drop n, P x) :
    ∀ x ∈ xs, P x := by
  intro x hx
  have hm : x ∈ xs.take n ++ xs.drop n := by
    simpa only [List.take_append_drop] using hx
  rcases List.mem_append.mp hm with h | h
  · exact ht x h
  · exact hd x h

theorem all_of_chunks {α : Type u} (P : α → Prop) (xs : List α) (lo size : ℕ)
    (ht : ∀ x ∈ (xs.drop lo).take size, P x)
    (hd : ∀ x ∈ xs.drop (lo+size), P x) : ∀ x ∈ xs.drop lo, P x := by
  apply all_of_take_drop P (xs.drop lo) size ht
  simpa only [List.drop_drop] using hd

theorem all_empty {α : Type u} (P : α → Prop) (xs : List α) (h : xs = []) :
    ∀ x ∈ xs, P x := by
  rw [h]
  exact fun x hx => False.elim (List.not_mem_nil hx)
end M7Section14Sep18

namespace M7Section14Sep18
universe u

theorem all_of_interval_split {α : Type u} (P : α → Prop) (xs : List α)
    (lo cut hi : ℕ) (hc : lo ≤ cut) (hh : cut ≤ hi)
    (left : ∀ x ∈ (xs.drop lo).take (cut-lo), P x)
    (right : ∀ x ∈ (xs.drop cut).take (hi-cut), P x) :
    ∀ x ∈ (xs.drop lo).take (hi-lo), P x := by
  have hsum : hi-lo = (cut-lo)+(hi-cut) := by omega
  have hdrop : lo+(cut-lo) = cut := by omega
  rw [hsum, List.take_add, List.drop_drop, hdrop]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact left x hx
  · exact right x hx
end M7Section14Sep18

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7Section14Sep18
theorem _root_.solution : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 1920).take 128, section14RecordValid section14Catalog 5 r := by
  intro hnum
  let xs := (section14Catalog.records.filter (fun r => decide (5 ∈ r.states)))
  let P := fun r : Section14Record => section14RecordValid section14Catalog 5 r
  exact (all_of_interval_split P xs 1920 1984 2048 (by decide) (by decide) (all_of_interval_split P xs 1920 1952 1984 (by decide) (by decide) (Freiman.workReverse20260919_s0005_records_1920_1952 hnum) (Freiman.workReverse20260919_s0005_records_1952_1984 hnum)) (all_of_interval_split P xs 1984 2016 2048 (by decide) (by decide) (Freiman.workReverse20260919_s0005_records_1984_2016 hnum) (Freiman.workReverse20260919_s0005_records_2016_2048 hnum)))

#print axioms solution
