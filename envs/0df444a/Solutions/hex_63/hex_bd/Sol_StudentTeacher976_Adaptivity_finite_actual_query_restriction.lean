-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.finite_actual_query_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:53:07.060132+00:00
-- url     : https://prove2.me/submissions/67bebb70-2f67-4888-8b65-1b9465533cf8

import Theorems.hex_45.hex_c6.Thm_StudentTeacher976_Adaptivity_oracle_run_invariance_on_actual_queries
import Theorems.hex_72.hex_de.Thm_StudentTeacher976_Adaptivity_oracle_query_bit_length_le_elapsed_time
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceEncoding
open QAdvFew.PoQOracle
 theorem tup_cons_length (a : Word) (l : List Word) : (tup (a::l)).length=2*a.length+2+(tup l).length := by
   have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
   rw [he]
   simp only [List.length_append,List.length_cons,List.length_nil]
   have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
   rw [hh]

 theorem tup_pair_length (a b : Word) : (tup [a,b]).length=2*a.length+2*b.length+4 := by
   rw [tup_cons_length,tup_cons_length]
   change _+2+(2*b.length+2+0)=_
   omega
 theorem tup_bound (l : List Word) (B : ℕ) (h : ∀ w ∈ l, w.length ≤ B) :
     (tup l).length ≤ 2*l.length*(B+1) := by
   induction l with
   | nil => simp [tup]
   | cons a l ih =>
     have ha := h a List.mem_cons_self
     have hl := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
     rw [tup_cons_length,List.length_cons]
     nlinarith
end StudentTeacher976.Adaptivity.AdviceEncoding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteOracleRestriction
open QAdvFew.PoQOracle

theorem restriction (M : OTM) (O : Oracle) (x : Word) (T : ℕ) :
    ∃ Q : Finset Word,
      Q.card ≤ T ∧
      (∀ q, q∈Q ↔ ∃ t, t < T ∧
        (let c := M.runCfg O x t;
          c.state = 3 ∧ q = OTM.readBits c.query c.qhi)) ∧
      (∀ q∈Q,q.length < T) ∧
      (tup (Q.toList.map fun q => tup [q,[O q]])).length ≤ 2*T*(2*T+7) ∧
      ∀ J : Oracle,(∀ q∈Q,J q = O q) →
        ∀ t, t ≤ T → M.runCfg J x t = M.runCfg O x t := by
  classical
  let query := fun t => OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi
  let times := (Finset.range T).filter (fun t => (M.runCfg O x t).state = 3)
  let Q := times.image query
  have hcard : Q.card ≤ T := by
    exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))
  have hmem (q : Word) : q∈Q ↔ ∃ t, t < T ∧
      (let c := M.runCfg O x t; c.state = 3 ∧ q = OTM.readBits c.query c.qhi) := by
    change q∈Q ↔ ∃ t, t < T ∧ (M.runCfg O x t).state = 3 ∧ q = query t
    simp only [Q,times,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨t,⟨ht,hs⟩,he⟩
      exact ⟨t,ht,hs,he.symm⟩
    · rintro ⟨t,ht,hs,he⟩
      exact ⟨t,⟨ht,hs⟩,he.symm⟩
  have hwidth (q : Word) (hq : q∈Q) : q.length < T := by
    obtain ⟨t,ht,hs,he⟩ := (hmem q).mp hq
    rw [he]
    exact lt_of_le_of_lt (oracle_query_bit_length_le_elapsed_time M O x t) ht
  have hrecords : ∀ w∈Q.toList.map (fun q => tup [q,[O q]]),w.length ≤ 2*T+6 := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    have hqT := hwidth q (Finset.mem_toList.mp hq)
    rw [AdviceEncoding.tup_pair_length]
    simp only [List.length_cons,List.length_nil]
    omega
  have htable := AdviceEncoding.tup_bound (Q.toList.map fun q => tup [q,[O q]]) (2*T+6) hrecords
  simp only [List.length_map,Finset.length_toList] at htable
  have hencoded : (tup (Q.toList.map fun q => tup [q,[O q]])).length ≤ 2*T*(2*T+7) := by
    calc
      _ ≤ 2*Q.card*(2*T+6+1) := htable
      _ ≤ 2*T*(2*T+7) := by
        have h := Nat.mul_le_mul_right (2*T+7) (Nat.mul_le_mul_left 2 hcard)
        convert h using 1 <;> ring
  refine ⟨Q,hcard,hmem,hwidth,hencoded,?_⟩
  intro J hJ t ht
  have hqueries : ∀ s, s < T →
      let c := M.runCfg O x s;
      c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi) := by
    intro s hs
    dsimp only
    intro hc
    exact hJ (query s) ((hmem (query s)).mpr ⟨s,hs,hc,rfl⟩)
  exact (oracle_run_invariance_on_actual_queries M O J x T hqueries t ht).1
end StudentTeacher976.Adaptivity.FiniteOracleRestriction
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O : Oracle) (x : Word) (T : ℕ) :
    ∃ Q : Finset Word,
      Q.card ≤ T ∧
      (∀ q, q∈Q ↔ ∃ t, t < T ∧
        (let c := M.runCfg O x t;
          c.state = 3 ∧ q = OTM.readBits c.query c.qhi)) ∧
      (∀ q∈Q,q.length < T) ∧
      (tup (Q.toList.map fun q => tup [q,[O q]])).length ≤ 2*T*(2*T+7) ∧
      ∀ J : Oracle,(∀ q∈Q,J q = O q) →
        ∀ t, t ≤ T → M.runCfg J x t = M.runCfg O x t := FiniteOracleRestriction.restriction M O x T
end
