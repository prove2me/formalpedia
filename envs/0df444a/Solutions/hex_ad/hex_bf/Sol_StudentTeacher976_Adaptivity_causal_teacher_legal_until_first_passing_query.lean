-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.causal_teacher_legal_until_first_passing_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:12:03.691883+00:00
-- url     : https://prove2.me/submissions/1de734d0-3aee-4493-a25c-15d5f2f4a363

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalHonestTeacherRun
open QAdvFew.PoQOracle
def history (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := history f teacher x t
    H ++ [teacher x t H (f x t H)]

theorem history_length (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (t : ℕ) :
    (history f teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history,ih]

theorem history_take (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s≤t) :
    (history f teacher x t).take s=history f teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [history_length])
    · rw [history,List.take_append_of_le_length (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_getD (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s<t) :
    (history f teacher x t).getD s []=teacher x s (history f teacher x s) (f x s (history f teacher x s)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [history,List.getD_append_right _ _ _ _ (by rw [history_length])]
      simp [history_length]
    · rw [history,List.getD_append _ _ _ _ (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_eq_rec (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    history f teacher x = Nat.rec [] (fun t past => past ++ [teacher x t past (f x t past)]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [history,ih]


end StudentTeacher976.Adaptivity.CausalHonestTeacherRun
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalFirstPassing
open CausalHonestTeacherRun
private theorem history_shape_on_run {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word)
    (hwidth : ∀ t,t<resource r x.length →
      (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length =
        (f x t (history f teacher x t)).length ∧
      ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
        z.length=P.refutationLength.eval x.length)
    (t : ℕ) (ht : t≤resource r x.length) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length)
      (history f teacher x t) := by
  refine ⟨history_length _ _ _ _,?_⟩
  induction t with
  | zero => simp [history]
  | succ t ih =>
    have hprev : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length)
        (history f teacher x t) := ⟨history_length _ _ _ _,ih (by omega)⟩
    have hlen := (hshape.1.choose_spec x t _ (by omega) hprev).1
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact (ih (by omega)) B hB
    · have he : B=teacher x t (history f teacher x t) (f x t (history f teacher x t)) := by simpa using hB
      subst B
      exact ⟨(hwidth t (by omega)).1.trans hlen,(hwidth t (by omega)).2⟩


theorem first_passing {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<resource q x.length → j<(f x s (H s)).length →
        ¬P.test x ((f x s (H s)).getD j []) ((teacher x s (H s) (f x s (H s))).getD j [])) →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length) →
    ∃ t,t<resource r x.length ∧
      (∀ s,s<t → ∀ j,j<resource q x.length → j<(f x s (H s)).length →
        ¬P.test x ((f x s (H s)).getD j []) ((teacher x s (H s) (f x s (H s))).getD j [])) ∧
      ∃ j,j<resource q x.length ∧ j<(f x t (H t)).length ∧
        P.test x ((f x t (H t)).getD j []) ((teacher x t (H t) (f x t (H t))).getD j []) := by
  classical
  dsimp only
  intro hwidth
  have hrec (t : ℕ) : history f teacher x t=Nat.rec []
      (fun u past => past ++ [teacher x u past (f x u past)]) t :=
    congrFun (history_eq_rec f teacher x) t
  simp_rw [← hrec] at hwidth ⊢
  let Pass := fun t => t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
    j<(f x t (history f teacher x t)).length ∧
    P.test x ((f x t (history f teacher x t)).getD j [])
      ((teacher x t (history f teacher x t) (f x t (history f teacher x t))).getD j [])
  have hex : ∃ t,Pass t := by
    by_contra hNo
    have hw : ∀ t,t<resource r x.length →
        (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length=
          (f x t (history f teacher x t)).length ∧
        ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
          z.length=P.refutationLength.eval x.length := by
      intro t ht
      apply hwidth t ht
      intro s hs j hj hjlen hpass
      exact hNo ⟨s,by dsimp [Pass];exact ⟨by omega,j,hj,hjlen,hpass⟩⟩
    obtain ⟨t,ht,j,hj,hpass⟩ := hwin x (history f teacher x (resource r x.length))
      (history_shape_on_run P r q f hshape teacher x hw _ le_rfl)
    rw [history_take _ _ _ _ _ ht.le,history_getD _ _ _ _ _ ht] at hpass
    have hlen := (hshape.1.choose_spec x t _ ht
      (history_shape_on_run P r q f hshape teacher x hw _ ht.le)).1
    exact hNo ⟨t,ht,j,hj,by simpa only [hlen] using hj,hpass⟩
  obtain ⟨ht,j,hj,hjlen,hpass⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,ht,?_,j,hj,hjlen,hpass⟩
  intro s hs k hk hklen hkpass
  have hsmall := Nat.find_min' hex (show Pass s from ⟨by omega,k,hk,hklen,hkpass⟩)
  omega
end StudentTeacher976.Adaptivity.CausalFirstPassing
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<resource q x.length → j<(f x s (H s)).length →
        ¬P.test x ((f x s (H s)).getD j []) ((teacher x s (H s) (f x s (H s))).getD j [])) →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length) →
    ∃ t,t<resource r x.length ∧
      (∀ s,s<t → ∀ j,j<resource q x.length → j<(f x s (H s)).length →
        ¬P.test x ((f x s (H s)).getD j []) ((teacher x s (H s) (f x s (H s))).getD j [])) ∧
      ∃ j,j<resource q x.length ∧ j<(f x t (H t)).length ∧
        P.test x ((f x t (H t)).getD j []) ((teacher x t (H t) (f x t (H t))).getD j []) := CausalFirstPassing.first_passing P r q f hshape hwin teacher x
end
