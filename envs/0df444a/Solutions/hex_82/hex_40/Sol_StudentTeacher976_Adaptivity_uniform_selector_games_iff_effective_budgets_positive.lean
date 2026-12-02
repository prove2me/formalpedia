-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_selector_games_iff_effective_budgets_positive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:56:17.128724+00:00
-- url     : https://prove2.me/submissions/c2e44e13-b42b-4ea1-8d35-f8a6be121062

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_4e.hex_9a.Thm_StudentTeacher976_Adaptivity_single_query_one_round_iff_uniform_selector
import Theorems.hex_92.hex_b4.Thm_StudentTeacher976_Adaptivity_eventual_resource_embedding

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.PositiveBudgetCharacterization
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem winning_forces_positive {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) (hwin : StudentWins P r q f) :
    ∀ n,1≤resource r n ∧ 1≤resource q n := by
  intro n
  let x : Word := List.replicate n false
  let z : Word := List.replicate (P.refutationLength.eval x.length) false
  let B := List.replicate (resource q x.length) z
  let H := List.replicate (resource r x.length) B
  have hH : HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) H := by
    refine ⟨by simp only [H,List.length_replicate],?_⟩
    intro C hC
    have heC : C=B := (List.mem_replicate.mp hC).2
    subst C
    refine ⟨by simp only [B,List.length_replicate],?_⟩
    intro w hw
    have hew : w=z := (List.mem_replicate.mp hw).2
    rw [hew]
    simp only [z,List.length_replicate]
  obtain ⟨t,ht,j,hj,_⟩ := hwin x H hH
  have hx : x.length=n := by simp only [x,List.length_replicate]
  rw [hx] at ht hj
  constructor <;> omega

theorem equivalence (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (S : Word→Word) (hS : InFP i S) (hcorrect : ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) :
    (∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧ StudentWins P r q g) ↔
      ∀ n,1≤resource r n ∧ 1≤resource q n := by
  constructor
  · rintro ⟨g,_hg,_hs,hw⟩
    exact winning_forces_positive P r q g hw
  · intro hpos
    obtain ⟨f,hf,hs,hw⟩ := (single_query_one_round_iff_uniform_selector i P).mpr ⟨S,hS,hcorrect⟩
    have htime : PolyTimeLength (fun _ => 1) :=
      pure_inFP 0 _ (ComputableTidilyInPolyTime.const (List.replicate 1 true))
    apply eventual_resource_embedding i P (fun _ => 1) (fun _ => 1) r q htime htime hr hq
      (fun n => (hpos n).1) (fun n => (hpos n).2) 0 ?_ f hf hs hw
    intro n _
    exact ⟨by simpa only [resource] using (hpos n).1,by simpa only [resource] using (hpos n).2⟩
end StudentTeacher976.Adaptivity.PositiveBudgetCharacterization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (S : Word→Word) (hS : InFP i S) (hcorrect : ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) :
    (∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧ StudentWins P r q g) ↔
      ∀ n,1≤resource r n ∧ 1≤resource q n := PositiveBudgetCharacterization.equivalence i P S hS hcorrect r q hr hq
end
