-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.winning_iff_all_honest_causal_teachers_solve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:33:27.351565+00:00
-- url     : https://prove2.me/submissions/b0ba0b91-a344-435c-ac6c-674fda48b6cc

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

abbrev Teacher := Word → ℕ → List (List Word) → List Word

def run (teacher : Teacher) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := run teacher x t; H ++ [teacher x t H]

theorem run_length (teacher : Teacher) (x : Word) (t : ℕ) :
    (run teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,List.length_append,List.length_cons,List.length_nil,ih]

theorem run_take (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s≤t) :
    (run teacher x t).take s=run teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [run_length])
    · rw [run,List.take_append_of_le_length (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_get (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s<t) :
    (run teacher x t).getD s []=teacher x s (run teacher x s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [run,List.getD_append_right _ _ _ _ (by rw [run_length])]
      simp only [run_length,Nat.sub_self,List.getD_cons_zero]
    · rw [run,List.getD_append _ _ _ _ (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_eq_rec (teacher : Teacher) (x : Word) :
    run teacher x=Nat.rec [] (fun t past => past ++ [teacher x t past]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run,ih]

theorem run_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (teacher : Teacher)
    (hlegal : ∀ x t H,(teacher x t H).length=resource q x.length ∧
      ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (run teacher x t) := by
  induction t with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ t ih =>
    refine ⟨run_length teacher x _,?_⟩
    intro B hB
    rcases List.mem_append.mp hB with hp | hn
    · exact ih.2 B hp
    · have he : B=teacher x t (run teacher x t) := by simpa only [List.mem_singleton] using hn
      rw [he]
      exact hlegal x t _

end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

theorem exact_honest_refuter {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) :
    ∃ Z : Word→Word→Word,∀ x y,
      (Z x y).length=P.refutationLength.eval x.length ∧ (P.test x y (Z x y) → R x y) := by
  classical
  have hc : ∀ x y,∃ z : Word,z.length=P.refutationLength.eval x.length ∧
      (P.test x y z → R x y) := by
    intro x y
    by_cases hR : R x y
    · exact ⟨List.replicate (P.refutationLength.eval x.length) false,by simp,hR |> fun h _ => h⟩
    · have hn := mt (P.represents x y).mpr hR
      push_neg at hn
      obtain ⟨z,hz,hbad⟩ := hn
      exact ⟨z,hz,fun hp => False.elim (hbad hp)⟩
  choose Z hZ using hc
  exact ⟨Z,hZ⟩

theorem characterization {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ teacher : Word→ℕ→List (List Word)→List Word,
        (∀ x t H,(teacher x t H).length=resource q x.length ∧
          ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length) →
        (∀ x t H j,j<resource q x.length →
          P.test x ((f x t H).getD j []) ((teacher x t H).getD j []) →
          R x ((f x t H).getD j [])) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [teacher x t past])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := by
  classical
  constructor
  · intro hwin teacher hlegal hhonest x
    simp only [←run_eq_rec]
    obtain ⟨t,ht,j,hj,hpass⟩ := hwin x (run teacher x (resource r x.length))
      (run_shape P q teacher hlegal x _)
    rw [run_take teacher x t _ ht.le,run_get teacher x t _ ht] at hpass
    exact ⟨t,ht,j,hj,hhonest x t _ j hj hpass⟩
  · intro hall x H hH
    by_contra hfail
    have hbad : ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by
      intro t ht j hj hp
      exact hfail ⟨t,ht,j,hj,hp⟩
    obtain ⟨Z,hZ⟩ := exact_honest_refuter P
    let fallback : Teacher := fun a t K => (List.range (resource q a.length)).map
      (fun j => Z a ((f a t K).getD j []))
    have hflegal : ∀ a t K,(fallback a t K).length=resource q a.length ∧
        ∀ z∈fallback a t K,z.length=P.refutationLength.eval a.length := by
      intro a t K
      refine ⟨by simp only [fallback,List.length_map,List.length_range],?_⟩
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact (hZ a _).1
    have hfget (a : Word) (t : ℕ) (K : List (List Word)) (j : ℕ) (hj : j<resource q a.length) :
        (fallback a t K).getD j []=Z a ((f a t K).getD j []) := by
      rw [List.getD_eq_getElem _ _ (by simpa only [fallback,List.length_map,List.length_range] using hj)]
      simp only [fallback,List.getElem_map,List.getElem_range]
    let teacher : Teacher := fun a t K =>
      if a=x ∧ t<resource r x.length ∧ K=H.take t then H.getD t [] else fallback a t K
    have hlegal : ∀ a t K,(teacher a t K).length=resource q a.length ∧
        ∀ z∈teacher a t K,z.length=P.refutationLength.eval a.length := by
      intro a t K
      by_cases he : a=x ∧ t<resource r x.length ∧ K=H.take t
      · simp only [teacher,if_pos he]
        rcases he with ⟨rfl,ht,_⟩
        apply hH.2
        rw [List.getD_eq_getElem _ _ (by rwa [hH.1])]
        exact List.getElem_mem _
      · simp only [teacher,if_neg he]
        exact hflegal a t K
    have hhonest : ∀ a t K j,j<resource q a.length →
        P.test a ((f a t K).getD j []) ((teacher a t K).getD j []) →
        R a ((f a t K).getD j []) := by
      intro a t K j hj hp
      by_cases he : a=x ∧ t<resource r x.length ∧ K=H.take t
      · simp only [teacher,if_pos he] at hp
        rcases he with ⟨rfl,ht,rfl⟩
        exact False.elim (hbad t ht j hj hp)
      · simp only [teacher,if_neg he,hfget a t K j hj] at hp
        exact (hZ a _).2 hp
    have hrun : ∀ t,t≤resource r x.length → run teacher x t=H.take t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hlt : t<resource r x.length := by omega
        have htH : t<H.length := by rwa [hH.1]
        rw [run,ih (by omega)]
        have he : teacher x t (H.take t)=H.getD t [] := by
          simp only [teacher,if_pos (show x=x ∧ t<resource r x.length ∧ H.take t=H.take t from ⟨rfl,hlt,rfl⟩)]
        rw [he,List.take_succ_eq_append_getElem htH,List.getD_eq_getElem _ _ htH]
    obtain ⟨t,ht,j,hj,hR⟩ := hall teacher hlegal hhonest x
    rw [←run_eq_rec,hrun t ht.le] at hR
    have hrow := hlegal x t (H.take t)
    have hz : ((teacher x t (H.take t)).getD j []).length=P.refutationLength.eval x.length := by
      apply hrow.2
      rw [List.getD_eq_getElem _ _ (by rw [hrow.1];exact hj)]
      exact List.getElem_mem _
    have hp := (P.represents x _).mp hR _ hz
    have he : teacher x t (H.take t)=H.getD t [] := by
      simp only [teacher,if_pos (show x=x ∧ t<resource r x.length ∧ H.take t=H.take t from ⟨rfl,ht,rfl⟩)]
    exact hbad t ht j hj (by rwa [he] at hp)
end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ teacher : Word→ℕ→List (List Word)→List Word,
        (∀ x t H,(teacher x t H).length=resource q x.length ∧
          ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length) →
        (∀ x t H j,j<resource q x.length →
          P.test x ((f x t H).getD j []) ((teacher x t H).getD j []) →
          R x ((f x t H).getD j [])) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [teacher x t past])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := CausalUniversalCharacterization.characterization P r q f
end
