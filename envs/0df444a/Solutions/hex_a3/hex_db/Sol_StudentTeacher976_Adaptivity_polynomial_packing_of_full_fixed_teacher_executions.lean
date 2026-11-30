-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.polynomial_packing_of_full_fixed_teacher_executions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:52:38.030204+00:00
-- url     : https://prove2.me/submissions/5709dce8-18b3-4053-ae61-b853c5e48859

import Theorems.hex_b9.hex_64.Thm_HSElemKernel_packing_eq_1
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_f5.hex_fe.Thm_StudentTeacher976_Adaptivity_full_teacher_executions_along_selected_fixed_points

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TeacherRunPackingCombinatorics
open scoped BigOperators

theorem packing_or_small_hit {α : Type*} [DecidableEq α]
    (U : Finset α) (k a : ℕ) (hk : 0<k) (bad : Finset α→Prop) :
    (∃F : Finset (Finset α),(F : Set (Finset α)).PairwiseDisjoint id ∧
      (∀V∈F,V⊆U ∧ V.card=k ∧ bad V) ∧ a≤F.card) ∨
    ∃B : Finset α,B⊆U ∧ B.card≤k*a ∧
      ∀V⊆U,V.card=k → bad V → (V∩B).Nonempty := by
  classical
  let n := Fintype.card {x : α // x∈U}
  let e : {x : α // x∈U} ≃ Fin n := Fintype.equivFin _
  let dec : Fin n ↪ α := ⟨fun j=>(e.symm j).val,by
    intro j l h
    exact e.symm.injective (Subtype.ext h)⟩
  have hdec : ∀j,dec j∈U := fun j=>(e.symm j).property
  have represent : ∀V⊆U,∃s : Finset (Fin n),s.map dec=V := by
    intro V hVU
    let s := Finset.univ.filter fun j=>dec j∈V
    refine ⟨s,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      let j := e ⟨x,hVU hx⟩
      have hj : dec j=x := by
        change (e.symm (e ⟨x,hVU hx⟩)).val=x
        simp only [Equiv.symm_apply_apply]
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hj]⟩,hj⟩
  let S := (Finset.univ.powersetCard k).filter fun s : Finset (Fin n)=>bad (s.map dec)
  have hS : ∀s∈S,s.card=k ∧ bad (s.map dec) := by
    intro s hs
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2,(Finset.mem_filter.mp hs).2⟩
  let A : Finset (Finset (Finset (Fin n))) :=
    S.powerset.filter fun P : Finset (Finset (Fin n))=>(P : Set (Finset (Fin n))).PairwiseDisjoint id
  have hA : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨P,hPA,hmax⟩ := A.exists_max_image Finset.card hA
  have hPS : P⊆S := Finset.mem_powerset.mp (Finset.mem_filter.mp hPA).1
  have hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id := (Finset.mem_filter.mp hPA).2
  let emb : Finset (Fin n) ↪ Finset α := ⟨Finset.map dec,Finset.map_injective dec⟩
  by_cases hbig : a≤P.card
  · left
    refine ⟨P.map emb,?_,?_,by simpa using hbig⟩
    · intro V hV T hT hVT
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hV
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hT
      exact (Finset.disjoint_map dec).mpr (hd hs ht (fun he=>hVT (congrArg (Finset.map dec) he)))
    · intro V hV
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hV
      refine ⟨?_,?_,(hS s (hPS hs)).2⟩
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
        exact hdec j
      · change (s.map dec).card=k
        simpa using (hS s (hPS hs)).1
  · right
    let I : HSElemKernel.HSInstance := ⟨n,S,0⟩
    have hI : HSElemKernel.IsDHS k I := fun s hs=>(hS s hs).1.le
    have hmaximal : ∀P' : Finset (Finset (Fin n)),P⊆P' → P'⊆S →
        (P' : Set (Finset (Fin n))).PairwiseDisjoint id → P'=P := by
      intro P' hPP' hP'S hd'
      have hmem : P'∈A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP'S,hd'⟩
      exact (Finset.eq_of_subset_of_card_le hPP' (hmax P' hmem)).symm
    have hpack := HSElemKernel.packing_eq_1 k I hI P hPS hd hmaximal
    have hnil : (∅ : Finset (Fin n))∉I.S := by
      intro hh
      have he := (hS ∅ hh).1
      simp only [Finset.card_empty] at he
      omega
    let B := (P.biUnion id).map dec
    refine ⟨B,?_,?_,?_⟩
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      exact hdec j
    · change ((P.biUnion id).map dec).card≤k*a
      rw [Finset.card_map]
      exact hpack.2.1.trans (Nat.mul_le_mul_left k (Nat.le_of_lt (Nat.lt_of_not_ge hbig)))
    · intro V hVU hVk hbad
      obtain ⟨s,he⟩ := represent V hVU
      have hsc : s.card=k := by simpa only [←he,Finset.card_map] using hVk
      have hs : s∈I.S := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hsc⟩,by rwa [he]⟩
      obtain ⟨j,hj⟩ := hpack.2.2.1 hnil s hs
      obtain ⟨hjs,hjB⟩ := Finset.mem_inter.mp hj
      refine ⟨dec j,Finset.mem_inter.mpr ⟨?_,Finset.mem_map.mpr ⟨j,hjB,rfl⟩⟩⟩
      rw [←he]
      exact Finset.mem_map.mpr ⟨j,hjs,rfl⟩

theorem pairwise_disjoint_hit_card {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (B : Finset α)
    (hd : (F : Set (Finset α)).PairwiseDisjoint id)
    (hhit : ∀V∈F,(V∩B).Nonempty) : F.card≤B.card := by
  classical
  let g : F→B := fun V=>⟨Classical.choose (hhit V V.property),
    (Finset.mem_inter.mp (Classical.choose_spec (hhit V V.property))).2⟩
  have hg : Function.Injective g := by
    intro V T he
    apply Subtype.ext
    by_contra hne
    have hdis := hd V.property T.property hne
    have hVm : (g V).val∈V.val := (Finset.mem_inter.mp (Classical.choose_spec (hhit V V.property))).1
    have hTm : (g T).val∈T.val := (Finset.mem_inter.mp (Classical.choose_spec (hhit T T.property))).1
    have heval := congrArg Subtype.val he
    exact (Finset.disjoint_left.mp hdis) hVm (by rw [heval];exact hTm)
  exact Finset.card_le_card_of_injective (f:=g) hg
end StudentTeacher976.Adaptivity.TeacherRunPackingCombinatorics
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSemantic
theorem words_spec (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w =>
      cases b <;> simp [wordsOfLength, ih]

theorem leastWitness_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {x : Word} (hx : ∃ y, ValidWitness W x y) :
    ∃ y, leastWitness W x = some y ∧ ValidWitness W x y := by
  classical
  obtain ⟨y, hylen, hy⟩ := hx
  have hex : ∃ y ∈ wordsOfLength (W.length.eval x.length), W.test x y :=
    ⟨y, (words_spec _ _).mpr hylen, hy⟩
  have hn : (leastWitness W x).isSome := by
    simpa [leastWitness, List.find?_isSome] using hex
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hn
  refine ⟨z, hz, ?_⟩
  have hmem := List.mem_of_find?_eq_some (show _ = some z from hz)
  have htest := List.find?_some (show _ = some z from hz)
  exact ⟨(words_spec _ _).mp hmem, of_decide_eq_true htest⟩

theorem teacher_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {n k : ℕ} {X : List Word} (hX : TupleShape n k X)
    {B : List (List Word)} {z : TupleReply} (hz : teacher W X B = some z) :
    ReplyShape W n k z ∧ ∀ Y ∈ B, ¬ TupleTest W X Y z := by
  classical
  unfold teacher at hz
  obtain ⟨j, hj, hrest⟩ := Option.bind_eq_some_iff.mp hz
  have hjprop := List.find?_some hj
  have hjmem := List.mem_of_find?_eq_some hj
  have hjlt : j < X.length := List.mem_range.mp hjmem
  have hjp : (∃ w, ValidWitness W (X.getD j []) w) ∧
      ¬ ∃ Y ∈ B, ValidWitness W (X.getD j []) (Y.getD j []) := by
    simpa using hjprop
  obtain ⟨w, hw, hvalid⟩ := leastWitness_spec W hjp.1
  simp only [hw, Option.map_some, Option.some.injEq] at hrest
  subst z
  have hlen : ∀ j < X.length, (X.getD j []).length = n := by
    intro j hj
    apply hX.2
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  constructor
  · refine ⟨by simpa [hX.1] using hjlt, ?_, ?_⟩
    · simp [TupleShape, hX.1]
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      have halt := List.mem_range.mp ha
      by_cases h : a = j
      · subst a
        rw [if_pos rfl]
        exact hvalid.1.trans (congrArg (fun l => W.length.eval l) (hlen j hjlt))
      · simp only [if_neg h, List.length_replicate, hlen a halt]
  · intro Y hY htest
    apply hjp.2
    refine ⟨Y, hY, htest.2.2 hjlt ?_⟩
    simpa [List.getD_map, hjlt] using hvalid

theorem trace_le {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
    (fixedTrace W f q X t).length ≤ t := by
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    simp only [fixedTrace]
    split
    · omega
    · split <;> simp_all <;> omega

theorem trace_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q n k : ℕ) (X : List Word) (hX : TupleShape n k X) (t : ℕ) :
    (∀ z ∈ fixedTrace W f q X t, ReplyShape W n k z) ∧
    ∀ s, s < (fixedTrace W f q X t).length →
      teacher W X (normalize W f X s
        (((fixedTrace W f q X t).take s).map fun z => List.replicate q z)) =
        some ((fixedTrace W f q X t).getD s (0, [])) := by
  classical
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    rw [fixedTrace]
    split
    · exact ih
    · rename_i hfull
      have hlen : (fixedTrace W f q X t).length = t := by
        have := trace_le W f q X t
        omega
      split
      · exact ih
      · rename_i z hz
        constructor
        · intro z' hz'
          rcases List.mem_append.mp hz' with h | h
          · exact ih.1 z' h
          · have heq : z' = z := by simpa using h
            subst z'
            exact (teacher_spec W hX hz).1
        · intro s hs
          have hsle : s ≤ t := by simpa [hlen] using hs
          by_cases hst : s < t
          · rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
            exact ih.2 s (by omega)
          · have heq : s = t := by omega
            subst s
            rw [List.take_append_of_le_length (by omega), List.getD_append_right _ _ _ _ (by omega)]
            have htake : (fixedTrace W f q X t).take t = fixedTrace W f q X t :=
              List.take_of_length_le (by omega)
            rw [htake]
            simpa [hlen] using hz


end StudentTeacher976.Adaptivity.AdviceSemantic
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
namespace StudentTeacher976.Adaptivity.PackedFullTeacherRuns

theorem exists_hard_language (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(κ : ℕ→ℕ)(d : ℕ),
      (∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n)) →
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀(A : Polynomial ℕ)(N : ℕ),∃(n : ℕ)(F : Finset (Finset Word)),
        0<n ∧ N≤n ∧ (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀V∈F,(∀a∈V,a∈positiveInputs W n) ∧ V.card=κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n) ∧
        A.eval n≤F.card := by
  classical
  obtain ⟨L,W,hL,hruns⟩ := full_teacher_executions_along_selected_fixed_points i hardness r hr
  refine ⟨L,W,hL,?_⟩
  intro κ d hκ q hq f hf hs A N
  by_contra hbad
  have htables : ∀n : ℕ,∃B : Finset Word,
      B.card≤((Polynomial.X+1)^d*A).eval n ∧
      (0<n → N≤n → ∀V : Finset Word,(∀a∈V,a∈positiveInputs W n) → V.card=κ n →
        (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n →
        (V∩B).Nonempty) := by
    intro n
    by_cases hn : 0<n ∧ N≤n
    · let U := (wordsOfLength n).toFinset
      let bad := fun V : Finset Word => (∀a∈V,a∈positiveInputs W n) ∧
        (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n
      rcases TeacherRunPackingCombinatorics.packing_or_small_hit U (κ n) (A.eval n)
        (hκ n hn.1).1 bad with ⟨F,hd,hF,hlarge⟩ | ⟨B,hBU,hB,hhit⟩
      · exact False.elim (hbad ⟨n,F,hn.1,hn.2,hd,
          fun V hV=>⟨(hF V hV).2.2.1,(hF V hV).2.1,(hF V hV).2.2.2⟩,hlarge⟩)
      · refine ⟨B,?_,?_⟩
        · apply hB.trans
          simpa using Nat.mul_le_mul_right (A.eval n) (hκ n hn.1).2.1
        · intro _ _ V hV hVk hfull
          apply hhit V ?_ hVk ⟨hV,hfull⟩
          intro a ha
          exact List.mem_toFinset.mpr ((AdviceSemantic.words_spec n a).mpr (hV a ha).1)
    · refine ⟨∅,by simp,?_⟩
      intro hp hN
      exact False.elim (hn ⟨hp,hN⟩)
  choose B hcount hhit using htables
  obtain ⟨n,V,hn,hN,hV,hVk,hfull⟩ := hruns κ d hκ q hq f hf hs
    (fun n=>(B n).toList) ((Polynomial.X+1)^d*A) (fun n=>by simpa using hcount n) N
  obtain ⟨x,hx⟩ := hhit n hn hN V (fun a ha=>(hV a ha).1) hVk hfull
  obtain ⟨hxV,hxB⟩ := Finset.mem_inter.mp hx
  exact (hV x hxV).2 (Finset.mem_toList.mpr hxB)
end StudentTeacher976.Adaptivity.PackedFullTeacherRuns
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(κ : ℕ→ℕ)(d : ℕ),
      (∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n)) →
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀(A : Polynomial ℕ)(N : ℕ),∃(n : ℕ)(F : Finset (Finset Word)),
        0<n ∧ N≤n ∧ (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀V∈F,(∀a∈V,a∈positiveInputs W n) ∧ V.card=κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n) ∧
        A.eval n≤F.card := PackedFullTeacherRuns.exists_hard_language i hardness r hr
end
