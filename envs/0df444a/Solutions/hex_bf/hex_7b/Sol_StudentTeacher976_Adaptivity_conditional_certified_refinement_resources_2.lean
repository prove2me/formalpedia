-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.conditional_certified_refinement_resources
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:55:57.160274+00:00
-- url     : https://prove2.me/submissions/8fd2984f-aeca-4544-878d-f5915f91ab9b

import Theorems.hex_92.hex_c7.Thm_StudentTeacher976_Adaptivity_efficient_default_certified_refinement_resources

set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.EmptyDefault
open QAdvFew.PoQOracle

private def machine : OTM where
  k := 0
  g := 0
  δ := fun _ _ _ => (1,0,1,0,1)

private theorem readBits_empty (tape : ℤ → Fin 3) (hi : ℤ) (h : tape 0 = 0) :
    OTM.readBits (g := 0) tape hi = [] := by
  unfold OTM.readBits
  cases hn : (hi + 1).toNat with
  | zero => simp
  | succ n => simp [List.range_succ_eq_map,h,OTM.bitOf]

private theorem result_one (O : Oracle) (x : Word) :
    machine.result O x 1 = some true := by rfl

private theorem output_one (O : Oracle) (x : Word) :
    machine.output O x 1 = [] := by
  unfold OTM.output
  apply readBits_empty
  rfl

/-- A presentation already supplies an admissible oracle; the empty-output
machine ignores that oracle and halts after clearing the first work cell. -/
theorem inFP {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) :
    InFP i (fun _ => []) := by
  obtain ⟨O,M,clock,hO,hhalt,hpred⟩ := P.efficient
  refine ⟨O,machine,1,hO,?_⟩
  intro x
  simp only [Polynomial.eval_one]
  exact ⟨by rw [result_one]; rfl,output_one O x⟩

end StudentTeacher976.Adaptivity.EmptyDefault
end

theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (V : Word → Word → Word → Prop)
    (heff : {s | ∃ x y z, s = tup [x,y,z] ∧ V x y z} ∈ Delta i)
    (hsound : ∀ x y v, v.length = c.eval x.length → V x y v → R x y)
    (htotal : ∀ x, ¬ R x [] → ∃ y v, v.length = c.eval x.length ∧ V x y v)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n, 1 ≤ resource r n) (hqpos : ∀ n, 1 ≤ resource q n)
    (hevent : ∃ N : ℕ, ∀ n, N ≤ n → 2 ≤ resource r n) : R ∈ ST i r q  := by
  exact efficient_default_certified_refinement_resources P c V (fun _ => []) heff
    (EmptyDefault.inFP P) hsound htotal r q hr hq hrpos hqpos hevent
