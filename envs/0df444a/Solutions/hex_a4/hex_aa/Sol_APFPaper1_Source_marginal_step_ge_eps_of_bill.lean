-- Prove2me | solution 1 for APFPaper1.Source.marginal_step_ge_eps_of_bill
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-11-22T14:12:16.778798+00:00
-- url     : https://prove2.me/submissions/dbccaa49-2d2c-42ff-ab20-1d716bac3358

/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-18; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_one_record_each_and_the_floor_from_the_bill
title: "A distinction is recorded one way" is the keeping-draws clause of pass 115, word for word in content; and "at epsilon" alone gives B05's declared form
inputs_revision: 2026-11-20.2
restated: 2026-11-21 09:49 HST, for bundle v57, at the author's word of 09:43 HST, "yes", to this seat's question
 "Shall I build v57 as set out, yes or no?"
 (RULING_build_v57_with_the_headers_restated_to_2026-11-20.2_and_stage_the_run_2026-11-21; set out in
 TEE_UP_the_build_run_before_the_upload_bundle_v57_with_headers_restated_to_the_revision_in_force_2026-11-21).
 HEADER ONLY. Every line after this comment is the file as in bundle v56 (sha256
 783558ee8bd9060f4bdf5d5fb2a4b32e5200685ddc1c9054add360fd9da79c94), kept in Old/ as
 Thm_APFPaper1_one_record_each_and_the_floor_from_the_bill_pre-restating_v57_2026-11-21.lean. No declaration
 is changed. THE RESTATED BYTES ARE NOT RELEASED.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-17.4, and this
 entry. Nothing else.
 WHAT HAPPENED: since revision 2026-11-17.4, which this header named until now, three revisions of
 FOUNDATION_INPUTS were installed. Revision 2026-11-18.2, installed 2026-11-18 at 18:22 HST (sha256
 290a59cad5591706d9b929fc98dde9f1b1215b4e40dc3d8eff790e8c59090cf0;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-18.2_2026-11-18): the reading of B02's first sentence
 (reading_20261114_list_complete) is scoped to what is recorded. It now reads: "The distinctions of a
 context are complete for what is recorded: potential states that every distinction of the context reads
 alike are recorded alike. They may differ in what they hold unrecorded. Then what can follow them tells
 them apart, and no side does." It is a reading and not a commitment; B02's two sentences are unchanged.
 Revision 2026-11-18.3, installed 2026-11-18 at 19:50 HST (sha256
 95815d3a9ef01dd631bd52729a66a79531ff4590ed44d451be5882af20cc35b2;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-18.3_and_GATE_POLICY_2026-11-18.inputs.2_2026-11-18): one block
 was added that records where 13 cited files now resolve. No wording of a commitment changed. Revision
 2026-11-20.2, installed 2026-11-20 at 12:36 HST (sha256
 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-20.2_2026-11-20): B06 is reduced. After its first four sentences,
 which are unchanged, it now reads: "To draw a distinction is to keep its record: each distinction has one
 record, the same in every protocol, and a protocol draws the distinction exactly when it keeps that record.
 Every record a protocol keeps is the record of some tested distinction or family of tested distinctions,
 and is used for it. Every process pays epsilon for each record it keeps, and nothing else, where epsilon is
 positive and fixed by the context. In every context some protocol draws no distinction. The occupant draws
 exactly its family, and every part of that family is drawn alone by some protocol. A process that keeps no
 record costs nothing. A process that keeps no record changes nothing that is recorded." Against revision
 2026-11-18.3, six sentences are replaced by four and three are kept word for word. The six that are no
 longer sentences of the inputs: "Each record carries a cost. What a set of records is sufficient for does
 not depend on the protocol that keeps it. The occupant holds its distinctions with exactly the records they
 need, and its bill is the cost of those records. The same is true of every part of it: any family of its
 distinctions is held with exactly the records that family needs, at exactly their cost, and there is no
 cheaper way to hold that family. Epsilon is the unit of the occupant: each record it keeps costs epsilon,
 the floor of its context. Holding nothing costs nothing." B03 and B05 are retired as inputs and are kept in
 the inputs file as derived statements. B07a and B07b each gain a note, note_20261120_protocol_binding;
 their wording, scope and forms are unchanged. B01, B02 and B04 are unchanged. The commitments are six: B01,
 B02, B04, B06, B07a, B07b. The gate policy on the build machine is policy_revision 2026-11-20.inputs.1
 (sha256 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) and requires this revision
 (INSTALL_RECEIPT_GATE_POLICY_2026-11-20.inputs.1_2026-11-20).
 HOW TO READ THE REST OF THIS HEADER: it named revision 2026-11-17.4 and is left as written, any earlier
 entries "restated" below included. Where it names revision 2026-11-17.4 or an earlier one as the revision
 in force, that is no longer so: the revision in force is 2026-11-20.2. Where it counts eight commitments,
 eight inputs or eight declared forms: there are now six commitments. The declared forms of B03 and B05 are
 unchanged and are now forms of derived statements. Where it calls B03 or B05 an input, or takes the
 declared form of either as a hypothesis: the installed file says of B03, and in the same words of B05, "A
 dependency on B03 is a dependency on its declared form, which is unchanged. From revision 2026-11-20.2 that
 form is a derived statement and not an input. The derivation is a draft and is not certified: until it is
 admitted through the gate, a node that consumes B03 is conditional on it. Resolve it before foundation
 certification. Do not treat an old use of B03 as a use of B06." Where it speaks of B06 by a count of its
 sentences or by their numbers, of the occupant statement, of the amended B06, or of a sentence of B06 as an
 input: that is B06 as it stood at the revision the header then named, and B06 now reads as quoted above. A
 statement here that takes one of the six replaced sentences as a premise stays true as a conditional;
 whether it follows from the reduced B06 is NOT SAID by this entry (for what used them see
 MEMO_pullbacks_passes119_and_120_what_used_the_dropped_sentences_and_one_world_for_all_eleven_2026-11-18 in
 Notes). Where it says of a sentence that is in B06 as quoted above that it is proposed, a ruling carried as
 a named hypothesis, NOT RULED, not installed or not an input: that is no longer so, for that sentence as
 worded above and for no typing of it. Where it takes the reading of B02's first sentence as first recorded
 (the distinctions of a context are complete: potential states that every distinction reads alike have the
 same continuation profile; the physical objects of a context correspond one to one with the combinations of
 sides of its distinctions) as a reading of the inputs: from revision 2026-11-18.2 the inputs do not assert
 it. A statement that takes it as a premise stays true as a conditional. A supplied world in which it holds
 is not excluded: the scoped reading adds no constraint. THE NEW SENTENCES OF B06 HAVE NO CERTIFIED LEAN
 FORM: the forms the inputs file names for the reduced B06 are drafts of the two seats, marked
 PROPOSED_NOT_CERTIFIED, and the Lean that derives the declared forms of B03 and B05 is a draft and is not
 gated. NOTHING in this entry says that a theorem of this file follows from the inputs at revision
 2026-11-20.2, or that a supplied world of this file is a world of them: each theorem stands as before, on
 its named hypotheses or on its supplied world, and a supplied world that breaks a sentence of the inputs at
 revision 2026-11-20.2 is not a world of the inputs at that revision, whatever this header says of an
 earlier one. The gate policy says of the move to this revision: "immutable; dependency compatibility must
 be established separately; no stale-basis waiver". This entry establishes no such compatibility. Proposed
 revision 2026-11-20.3 (one further note on each of B07a and B07b) is NOT installed.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-18 05:29 HST: "No", in answer to "May a distinction be recorded two different
 ways, yes or no?" (RULING_a_distinction_is_recorded_one_way_2026-11-18). The dig he asked for on
 2026-11-17 (RULING_to_draw_a_distinction_is_to_keep_its_record_2026-11-17), next steps as listed in
 MEMO_pullbacks_pass115_occupancy_from_one_item_first_test_2026-11-17, section 8.
 Consulted before typing: as listed in Def_APFPaper1_OneRecordEach. For the floor also: the builder
 seat's Thm_APFB05_weighted_record_model (2026-11-12), which proves B05's declared form in the record
 model, where every finite set of records is a protocol and each record costs at least the floor. The
 theorem here is on any source data whose bill is epsilon for each record kept: no record model, no
 condition on which protocols there are, and no condition on sufficiency.
standing: CONDITIONAL THEOREMS on the candidate of pass 115 (Def_APFPaper1_DrawingIsKeeping) and on this
 seat's typing of the ruling (Def_APFPaper1_OneRecordEach). The ruling is the author's; the typings are
 NOT RULED. Nothing here is an input, and nothing is proposed for the inputs by this file.
what this file says:
 1. oneRecordEach_iff_keepingDraws. "Each distinction has one record, and a protocol draws it exactly when
    it maintains that record" holds if and only if "a protocol that maintains every record a family needs
    draws the family" (KeepingDraws, clause (K) of pass 115). So the ruling of 05:29 HST, with the other
    direction of the primitive, is clause (K): no more and no less.
 2. drawingCarries_of_oneRecordEach. With one record each, a distinction drawn by a protocol is drawn by
    every protocol that maintains at least the same records. That is B06's sentence 6 as far as drawing
    goes.
 3. record_subset_needs, needs_singleton_eq_record. A family needs the record of each of its members; and
    where some protocol maintains exactly the record of a distinction, that record is what the distinction
    needs when held alone.
 4. exists_fewest_records, familyCost_eq_bill_of_fewest. At epsilon the cost of a family is attained: it is
    the bill of a protocol that draws the family and keeps the fewest records.
 5. marginal_step_ge_eps_of_bill, marginalFloor_of_bill. At epsilon, with epsilon positive, adding a
    support-novel distinction raises the cost of a family by at least epsilon: B05's declared form
    (APFB05.MarginalFloor), with the same epsilon. Only clause (E) is used. Clauses (K) and (R), the
    ruling, B03 and the occupant statement are not used.
 6. familyCost_eq_eps_mul_card_of_exact_keeper. With (K) and (E), where a protocol maintains exactly the
    records a family needs, the cost of the family is epsilon times the number of records it needs.
what this file does NOT say:
 - That clause (E) holds. It is the bill as a sum at one price for every protocol. The bill as a sum is an
   adopted reading of 2026-11-14 that the author kept out of the inputs on 2026-11-17 04:25 HST, and
   "each record it keeps costs epsilon" is said in B06 of the occupant only. The Supplement's case study
   bills trials as well as records (v9.28:1969-1975, 6043).
 - That B05 is no longer needed as an input. That is the author's to rule, and it turns on clause (E).
 - Anything about words, steps or states. B06's sentence 12 is not reached here.
 - That sufficiency carries for sets of records that no protocol uses (the typing of sentence 6 on file,
   SufficiencyCarries). See Thm_APFB06_one_record_each_in_the_worlds for a small case where it fails.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
   Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.hex_85.hex_cd.Def_APFPaper1_OneRecordEach
import Definitions.hex_ba.hex_bb.Def_APF_B05_DeclaredInput_r2

set_option autoImplicit false

open APFPaper5.K1

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- One record each gives keeping-draws. -/
theorem keepingDraws_of_oneRecordEach_p2mProof
    (h : OneRecordEach maintained sufficient usesToRealize) :
    KeepingDraws maintained sufficient usesToRealize := by
  obtain ⟨recordOf, hrec⟩ := h
  intro p S hsub d hd
  refine (hrec p d).mpr (fun a ha => hsub ?_)
  show ∀ q : P, SourceServes maintained sufficient usesToRealize q S → a ∈ maintained q
  intro q hq
  exact (hrec q d).mp (hq d hd) ha

/-- Keeping-draws gives one record each: the record of a distinction is what it needs when held alone. -/
theorem oneRecordEach_of_keepingDraws_p2mProof
    (h : KeepingDraws maintained sufficient usesToRealize) :
    OneRecordEach maintained sufficient usesToRealize := by
  refine ⟨fun d => sourceNeeds maintained sufficient usesToRealize {d}, fun p d => ⟨?_, ?_⟩⟩
  · intro hdraw a ha
    have ha' : a ∈ sourceNeeds maintained sufficient usesToRealize ({d} : Finset D) := ha
    refine ha' p ?_
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact hdraw
  · intro hsub
    exact h p {d} hsub d (Finset.mem_singleton_self d)

/-- "A distinction is recorded one way" and the keeping-draws clause of pass 115 say the same. -/
theorem oneRecordEach_iff_keepingDraws_p2mProof :
    OneRecordEach maintained sufficient usesToRealize ↔
      KeepingDraws maintained sufficient usesToRealize :=
  ⟨keepingDraws_of_oneRecordEach_p2mProof maintained sufficient usesToRealize,
    oneRecordEach_of_keepingDraws_p2mProof maintained sufficient usesToRealize⟩

/-- With one record each, what a protocol draws is its records' own. -/
theorem drawingCarries_of_oneRecordEach_p2mProof
    (h : OneRecordEach maintained sufficient usesToRealize) :
    DrawingCarries maintained sufficient usesToRealize := by
  obtain ⟨recordOf, hrec⟩ := h
  intro p q d hpq hdraw
  exact (hrec q d).mpr (Set.Subset.trans ((hrec p d).mp hdraw) hpq)

/-- With one record each, a family needs the record of each of its members. -/
theorem record_subset_needs_p2mProof (recordOf : D → Set Record)
    (hrec : ∀ (p : P) (d : D),
      (∃ sigma : Set Record,
          sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ↔
        recordOf d ⊆ maintained p)
    (S : Finset D) (d : D) (hd : d ∈ S) :
    recordOf d ⊆ sourceNeeds maintained sufficient usesToRealize S := by
  intro a ha
  show ∀ q : P, SourceServes maintained sufficient usesToRealize q S → a ∈ maintained q
  intro q hq
  exact (hrec q d).mp (hq d hd) ha

/-- With one record each, where some protocol maintains exactly the record of a distinction: that record
is what the distinction needs when held alone. -/
theorem needs_singleton_eq_record_p2mProof (recordOf : D → Set Record)
    (hrec : ∀ (p : P) (d : D),
      (∃ sigma : Set Record,
          sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ↔
        recordOf d ⊆ maintained p)
    (d : D) (q : P) (hq : maintained q = recordOf d) :
    sourceNeeds maintained sufficient usesToRealize ({d} : Finset D) = recordOf d := by
  apply Set.Subset.antisymm
  · intro a ha
    have hserve : SourceServes maintained sufficient usesToRealize q {d} := by
      intro e he
      rw [Finset.mem_singleton.mp he]
      exact (hrec q d).mpr hq.symm.subset
    have h1 : a ∈ maintained q := ha q hserve
    rw [hq] at h1
    exact h1
  · exact record_subset_needs_p2mProof maintained sufficient usesToRealize recordOf hrec {d} d
      (Finset.mem_singleton_self d)

/-- Among the protocols that draw a family, one keeps the fewest records. -/
theorem exists_fewest_records_p2mProof (kept : P → Finset Record) (S : Finset D)
    (hfeas : familyFeasible maintained sufficient usesToRealize S) :
    ∃ p : P, SourceServes maintained sufficient usesToRealize p S ∧
      ∀ q : P, SourceServes maintained sufficient usesToRealize q S →
        (kept p).card ≤ (kept q).card := by
  classical
  have hex : ∃ n : ℕ, ∃ p : P, SourceServes maintained sufficient usesToRealize p S ∧
      (kept p).card = n := by
    obtain ⟨p, hp⟩ := hfeas
    exact ⟨(kept p).card, p, hp, rfl⟩
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec hex
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hpn]
  exact Nat.find_min' hex ⟨q, hq, rfl⟩

/-- At epsilon: the cost of a family is the bill of a protocol that draws it and keeps the fewest
records. The infimum is attained. -/
theorem familyCost_eq_bill_of_fewest_p2mProof (kept : P → Finset Record) (eps : ℝ)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 ≤ eps)
    (S : Finset D) (p : P) (hp : SourceServes maintained sufficient usesToRealize p S)
    (hmin : ∀ q : P, SourceServes maintained sufficient usesToRealize q S →
      (kept p).card ≤ (kept q).card) :
    familyCost wholeResource calibration maintained sufficient usesToRealize S =
      eps * ((kept p).card : ℝ) := by
  unfold familyCost
  apply IsLeast.csInf_eq
  refine ⟨⟨p, hp, h.2 p⟩, ?_⟩
  intro c hc
  obtain ⟨q, hq, rfl⟩ := hc
  rw [h.2 q]
  have hcard : ((kept p).card : ℝ) ≤ ((kept q).card : ℝ) := by
    exact_mod_cast hmin q hq
  exact mul_le_mul_of_nonneg_left hcard heps

/-- At epsilon, with epsilon positive: adding a support-novel distinction to a family raises the cost of
the family by at least epsilon. Nothing else is used. -/
theorem marginal_step_ge_eps_of_bill_p2mProof [DecidableEq D] (kept : P → Finset Record) (eps : ℝ)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 < eps)
    (S : Finset D) (d : D)
    (hS : familyFeasible maintained sufficient usesToRealize S)
    (hT : familyFeasible maintained sufficient usesToRealize (insert d S))
    (hnov : supportNovel wholeResource calibration maintained sufficient usesToRealize S d) :
    eps ≤ familyCost wholeResource calibration maintained sufficient usesToRealize (insert d S) -
      familyCost wholeResource calibration maintained sufficient usesToRealize S := by
  obtain ⟨p0, hp0, hmin0⟩ := exists_fewest_records_p2mProof maintained sufficient usesToRealize kept S hS
  obtain ⟨q, hq, hminq⟩ :=
    exists_fewest_records_p2mProof maintained sufficient usesToRealize kept (insert d S) hT
  have hcS := familyCost_eq_bill_of_fewest_p2mProof wholeResource calibration maintained sufficient
    usesToRealize kept eps h heps.le S p0 hp0 hmin0
  have hcT := familyCost_eq_bill_of_fewest_p2mProof wholeResource calibration maintained sufficient
    usesToRealize kept eps h heps.le (insert d S) q hq hminq
  have hqS : SourceServes maintained sufficient usesToRealize q S :=
    fun e he => hq e (Finset.mem_insert_of_mem he)
  have hle : (kept p0).card ≤ (kept q).card := hmin0 q hqS
  have hne : (kept p0).card ≠ (kept q).card := by
    intro heq
    obtain ⟨eta, heta, hall⟩ := hnov
    refine hall q hqS ?_ ?_
    · rw [hcS, h.2 q, heq]
      linarith
    · obtain ⟨sigma, hsub, hsuff, _⟩ := hq d (Finset.mem_insert_self d S)
      exact ⟨sigma, hsub, hsuff⟩
  have hlt : (kept p0).card < (kept q).card := Nat.lt_of_le_of_ne hle hne
  have hcast : ((kept p0).card : ℝ) + 1 ≤ ((kept q).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hmul := mul_le_mul_of_nonneg_left hcast heps.le
  rw [hcT, hcS]
  linarith

/-- Keeping-draws and at epsilon: where a protocol maintains exactly the records a family needs, the cost
of the family is epsilon for each record it needs. -/
theorem familyCost_eq_eps_mul_card_of_exact_keeper_p2mProof (kept : P → Finset Record) (eps : ℝ)
    (hkd : KeepingDraws maintained sufficient usesToRealize)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 ≤ eps)
    (p : P) (S : Finset D)
    (hexact : maintained p = sourceNeeds maintained sufficient usesToRealize S) :
    familyCost wholeResource calibration maintained sufficient usesToRealize S =
      eps * ((kept p).card : ℝ) := by
  refine familyCost_eq_bill_of_fewest_p2mProof wholeResource calibration maintained sufficient usesToRealize
    kept eps h heps S p (hkd p S hexact.symm.subset) (fun q hq => Finset.card_le_card ?_)
  intro a ha
  have h1 : a ∈ maintained p := by
    rw [h.1 p]
    exact Finset.mem_coe.mpr ha
  rw [hexact] at h1
  have h2 : a ∈ maintained q := h1 q hq
  rw [h.1 q] at h2
  exact Finset.mem_coe.mp h2

end

/-- At epsilon in every context, with epsilon positive: B05's declared form, with the same epsilon. -/
theorem marginalFloor_of_bill_p2mProof {Context : Type*} {D P R Record : Context → Type*}
    [∀ g, DecidableEq (D g)]
    (wholeResource : (g : Context) → P g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop)
    (C epsilon : Context → ℝ)
    (kept : (g : Context) → P g → Finset (Record g))
    (h : ∀ g, 0 < epsilon g ∧
      BillIsEpsilonPerRecord (wholeResource g) (calibration g) (maintained g) (kept g)
        (epsilon g)) :
    APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize tested C
      epsilon := by
  intro g
  refine ⟨(h g).1, fun S d _ hS hT hnov => ?_⟩
  exact marginal_step_ge_eps_of_bill_p2mProof (wholeResource g) (calibration g) (maintained g)
    (sufficient g) (usesToRealize g) (kept g) (epsilon g) (h g).2 (h g).1 S d hS.1 hT.1 hnov

end APFPaper1.Source


universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4
theorem solution :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {R : Type apfNative_u_3} {Record : Type apfNative_u_4}
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set.{apfNative_u_4} Record)
  (sufficient : P → Set.{apfNative_u_4} Record → D → Prop) (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  [inst : DecidableEq.{apfNative_u_1 + 1} D] (kept : P → Finset.{apfNative_u_4} Record) (eps : Real)
  (h :
    @APFPaper1.Source.BillIsEpsilonPerRecord.{apfNative_u_2, apfNative_u_3, apfNative_u_4} P R Record wholeResource
      calibration maintained kept eps)
  (heps : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) eps)
  (S : Finset.{apfNative_u_1} D) (d : D)
  (hS :
    @APFPaper1.Source.familyFeasible.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize S)
  (hT :
    @APFPaper1.Source.familyFeasible.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize
      (@Insert.insert.{apfNative_u_1, apfNative_u_1} D (Finset.{apfNative_u_1} D)
        (@Finset.instInsert.{apfNative_u_1} D inst) d S))
  (hnov :
    @APFPaper1.Source.supportNovel.{apfNative_u_1, apfNative_u_2, apfNative_u_3, apfNative_u_4} D P R Record
      wholeResource calibration maintained sufficient usesToRealize S d),
  @LE.le.{0} Real Real.instLE eps
    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
      (@APFPaper1.Source.familyCost.{apfNative_u_1, apfNative_u_2, apfNative_u_3, apfNative_u_4} D P R Record
        wholeResource calibration maintained sufficient usesToRealize
        (@Insert.insert.{apfNative_u_1, apfNative_u_1} D (Finset.{apfNative_u_1} D)
          (@Finset.instInsert.{apfNative_u_1} D inst) d S))
      (@APFPaper1.Source.familyCost.{apfNative_u_1, apfNative_u_2, apfNative_u_3, apfNative_u_4} D P R Record
        wholeResource calibration maintained sufficient usesToRealize S)) := by
  exact @APFPaper1.Source.marginal_step_ge_eps_of_bill_p2mProof
