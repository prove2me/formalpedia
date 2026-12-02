-- Prove2me | solution 1 for BackreferenceMatching.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-01T17:49:07.269487+00:00
-- url     : https://prove2.me/submissions/6855a316-862e-4963-91a1-7f7d3d3fc72f

import Definitions.hex_67.hex_d4.Def_BackreferenceMatching_Hardness
import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Theorems.hex_78.hex_f4.Thm_Lax808846Proofs_Simulation_compileProgram_runsTo
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic


-- Bounded-execution rules from lax-archive/lax-submissions, word-ram, 9394e531cc51cb67a0214bca3f9264dfe97ba5c7 (Apache-2.0).
namespace Lax808846Proofs.Imp
open Lax808846Proofs.Imp

@[simp] theorem Bop.apply_add (m n : ℕ) : Bop.add.apply m n = m + n := rfl
@[simp] theorem Bop.apply_sub (m n : ℕ) : Bop.sub.apply m n = m - n := rfl
@[simp] theorem Bop.apply_mul (m n : ℕ) : Bop.mul.apply m n = m * n := rfl
@[simp] theorem Bop.apply_div (m n : ℕ) : Bop.div.apply m n = m / n := rfl
@[simp] theorem Bop.apply_and (m n : ℕ) : Bop.and.apply m n = Nat.land m n := rfl
@[simp] theorem Bop.apply_or (m n : ℕ) : Bop.or.apply m n = Nat.lor m n := rfl
@[simp] theorem Bop.apply_xor (m n : ℕ) : Bop.xor.apply m n = Nat.xor m n := rfl
@[simp] theorem Bop.apply_shiftl (m n : ℕ) : Bop.shiftl.apply m n = m * 2 ^ n := rfl
@[simp] theorem Bop.apply_shiftr (m n : ℕ) : Bop.shiftr.apply m n = m / 2 ^ n := rfl



end Lax808846Proofs.Imp

namespace Lax808846Proofs.Imp
open Lax808846Proofs.Imp

theorem fit_self {B v : ℕ} (h : v < B) : fit B v = some v := by rw [fit, if_pos h]

end Lax808846Proofs.Imp

namespace Lax808846Proofs.Reasoning
open Lax808846Proofs.Imp

@[simp] theorem vars_setVar (σ : Env) (x : String) (v : ℕ) (y : String) :
    (σ.setVar x v).vars y = if y = x then v else σ.vars y := rfl

@[simp] theorem arrs_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).arrs = σ.arrs := rfl

@[simp] theorem inp_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).inp = σ.inp := rfl

@[simp] theorem out_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).out = σ.out := rfl

@[simp] theorem vars_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).vars = σ.vars := rfl

@[simp] theorem arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    (σ.setArr a i v).arrs b = if b = a then (σ.arrs a).set i v else σ.arrs b := rfl

@[simp] theorem inp_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).inp = σ.inp := rfl

@[simp] theorem out_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).out = σ.out := rfl

@[simp] theorem length_arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    ((σ.setArr a i v).arrs b).length = (σ.arrs b).length := by
  rw [arrs_setArr]; split
  · subst_vars; exact List.length_set ..
  · rfl

theorem evalB_lit {B n : ℕ} {σ : Env} (h : n < B) : (Expr.lit n).evalB B σ = some n :=
  fit_self h

theorem evalB_var {B : ℕ} {x : String} {σ : Env} (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := fit_self h

theorem evalB_get {B : ℕ} {a : String} {i : Expr} {σ : Env} {k v : ℕ}
    (hi : i.evalB B σ = some k) (hk : (σ.arrs a)[k]? = some v) (hv : v < B) :
    (Expr.get a i).evalB B σ = some v := by
  rw [Expr.evalB, hi, Option.bind_some, hk, Option.bind_some, fit_self hv]

theorem evalB_bin {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : op.apply m n < B) :
    (Expr.bin op e f).evalB B σ = some (op.apply m n) := by
  rw [Expr.evalB, he, Option.bind_some, hf, Option.bind_some, fit_self h]

theorem evalB_condEq {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.eq e f).evalB B σ = some (m == n) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

theorem evalB_condLt {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.lt e f).evalB B σ = some (decide (m < n)) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

@[simp] theorem size_lit (n : ℕ) : (Expr.lit n).size = 1 := rfl
@[simp] theorem size_var (x : String) : (Expr.var x).size = 1 := rfl
@[simp] theorem size_get (a : String) (i : Expr) : (Expr.get a i).size = i.size + 1 := rfl
@[simp] theorem size_bin (op : Bop) (e f : Expr) :
    (Expr.bin op e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_add (e f : Expr) : (Expr.add e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_sub (e f : Expr) : (Expr.sub e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_mul (e f : Expr) : (Expr.mul e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_div (e f : Expr) : (Expr.div e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_and (e f : Expr) : (Expr.and e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_or (e f : Expr) : (Expr.or e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_xor (e f : Expr) : (Expr.xor e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_shiftl (e f : Expr) : (Expr.shiftl e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_shiftr (e f : Expr) : (Expr.shiftr e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_condEq (e f : Expr) : (Cond.eq e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_condLt (e f : Expr) : (Cond.lt e f).size = e.size + f.size + 1 := rfl









theorem Run.of_bigStepB {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    Run B c σ σ' k := ⟨k, le_rfl, h⟩

theorem Run.mono {B : ℕ} {c : Com} {σ σ' : Env} {K K' : ℕ} (h : Run B c σ σ' K) (hK : K ≤ K') :
    Run B c σ σ' K' := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk.trans hK, hbs⟩

theorem Run.skip {B : ℕ} {σ : Env} : Run B .skip σ σ 1 := .of_bigStepB .skip

theorem Run.assign {B : ℕ} {σ : Env} {x : String} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := .of_bigStepB (.assign h)

theorem Run.store {B : ℕ} {σ : Env} {a : String} {i e : Expr} {idx v : ℕ}
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) :=
  .of_bigStepB (.store hi he hidx)

theorem Run.read {B : ℕ} {σ : Env} {x : String} {v : ℕ} {rest : List ℕ}
    (h : σ.inp = v :: rest) :
    Run B (.read x) σ { σ.setVar x v with inp := rest } 1 := .of_bigStepB (.read h)

theorem Run.write {B : ℕ} {σ : Env} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
    Run B (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size) := .of_bigStepB (.write h)

theorem Run.seq {B : ℕ} {c d : Com} {σ σ' σ'' : Env} {K K' : ℕ}
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') : Run B (.seq c d) σ σ'' (K + K') := by
  obtain ⟨k, hk, hbs⟩ := h
  obtain ⟨k', hk', hbs'⟩ := h'
  exact ⟨k + k', by omega, .seq hbs hbs'⟩

theorem Run.ite_true {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_true hb hbs⟩

theorem Run.ite_false {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_false hb hbs⟩

theorem Run.while_false {B : ℕ} {b : Cond} {c : Com} {σ : Env}
    (hb : b.evalB B σ = some false) : Run B (.while b c) σ σ (1 + b.size) :=
  .of_bigStepB (.while_false hb)

end Lax808846Proofs.Reasoning


section
namespace BackreferenceMatching

variable {q : ℕ}

theorem run_alt_iff {e f : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.alt e f) ρ w σ i ↔ Run e ρ w σ i ∨ Run f ρ w σ i := by
  constructor
  · intro h
    cases h with
    | left h => exact Or.inl h
    | right h => exact Or.inr h
  · rintro (h | h)
    · exact .left h
    · exact .right h

theorem run_seq_iff {e f : Expr q} {ρ τ : Valuation q} {w : Word q} {n : ℕ} :
    Run (.seq e f) ρ w τ n ↔
      ∃ u v σ i j, Run e ρ u σ i ∧ Run f σ v τ j ∧ w = u ++ v ∧ n = i + j := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => exact ⟨_, _, _, _, _, h₁, h₂, rfl, rfl⟩
  · rintro ⟨u,v,σ,i,j,h₁,h₂,rfl,rfl⟩
    exact .seq h₁ h₂

theorem run_capture_iff {e : Expr q} {x : ℕ} {ρ τ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.capture x e) ρ w τ i ↔ ∃ σ, Run e ρ w σ i ∧ τ = Function.update σ x w := by
  constructor
  · intro h
    cases h with
    | capture _ h => exact ⟨_, h, rfl⟩
  · rintro ⟨σ,h,rfl⟩
    exact .capture _ h

/-- The control choices of a complete run may be replayed from any store.
Only the emitted word and final store may change. -/
theorem Run.replay {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (ρ' : Valuation q) : ∃ v τ, Run e ρ' v τ i := by
  induction h generalizing ρ' with
  | eps => exact ⟨_, _, .eps _⟩
  | letter => exact ⟨_, _, .letter _ _⟩
  | left _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,τ,.left hv⟩
  | right _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,τ,.right hv⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u,σ,hu⟩ := ih₁ ρ'
    obtain ⟨v,τ,hv⟩ := ih₂ σ
    exact ⟨_,τ,.seq hu hv⟩
  | starZero => exact ⟨_,_,.starZero _ _⟩
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨u,σ,hu⟩ := ih₁ ρ'
    obtain ⟨v,τ,hv⟩ := ih₂ σ
    exact ⟨_,τ,.starStep hu hv⟩
  | capture x _ ih =>
    obtain ⟨v,τ,hv⟩ := ih ρ'
    exact ⟨v,_,.capture x hv⟩
  | read => exact ⟨_,_,.read _ _⟩

/-- A star run is a finite sequence of body runs, with the store passed
from each factor to the next. -/
inductive Iter (e : Expr q) : Valuation q → Word q → Valuation q → ℕ → Prop where
  | nil (ρ : Valuation q) : Iter e ρ [] ρ 0
  | cons {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
      (head : Run e ρ u σ i) (tail : Iter e σ v τ j) : Iter e ρ (u ++ v) τ (i + j)

theorem run_star_iff {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ} :
    Run (.star e) ρ w σ i ↔ Iter e ρ w σ i := by
  constructor
  · intro h
    generalize he : Expr.star e = g at h
    induction h with
    | starZero => cases he; exact .nil _
    | starStep h₁ _ _ ih => cases he; exact .cons h₁ (ih rfl)
    | _ => cases he
  · intro h
    induction h with
    | nil => exact .starZero _ _
    | cons head _ ih => exact .starStep head ih

theorem Iter.append {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
    (h : Iter e ρ u σ i) (h' : Iter e σ v τ j) : Iter e ρ (u ++ v) τ (i + j) := by
  induction h with
  | nil => simpa using h'
  | cons head _ ih => simpa [List.append_assoc, Nat.add_assoc] using Iter.cons head (ih h')

theorem star_append {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
    (h : Run (.star e) ρ u σ i) (h' : Run (.star e) σ v τ j) :
    Run (.star e) ρ (u ++ v) τ (i + j) :=
  run_star_iff.mpr ((run_star_iff.mp h).append (run_star_iff.mp h'))

theorem mem_regex_star_cons {r : Reg q} {u v : Word q}
    (hu : u ∈ r.matches') (hv : v ∈ r.star.matches') : u ++ v ∈ r.star.matches' := by
  obtain ⟨chunks, rfl, h⟩ := Language.mem_kstar.mp hv
  exact Language.mem_kstar.mpr ⟨u :: chunks, rfl, by simpa using And.intro hu h⟩

theorem Run.zero_mem {e : Expr q} {ρ σ : Valuation q} {w : Word q} {i : ℕ}
    (h : Run e ρ w σ i) (hi : i = 0) : w ∈ (zeroRegex e).matches' := by
  induction h with
  | eps => rfl
  | letter => rfl
  | left _ ih => exact Or.inl (ih hi)
  | right _ ih => exact Or.inr (ih hi)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hi
    exact Language.append_mem_mul (ih₁ h₁) (ih₂ h₂)
  | starZero => exact Language.nil_mem_kstar _
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hi
    exact mem_regex_star_cons (ih₁ h₁) (ih₂ h₂)
  | capture _ _ ih => exact ih hi
  | read => contradiction

theorem run_of_zero_mem (e : Expr q) (ρ : Valuation q) {w : Word q}
    (hw : w ∈ (zeroRegex e).matches') : ∃ σ, Run e ρ w σ 0 := by
  induction e generalizing ρ w with
  | zero => exact False.elim hw
  | eps => obtain rfl : w = [] := hw; exact ⟨_, .eps _⟩
  | letter a => obtain rfl : w = [a] := hw; exact ⟨_, .letter _ _⟩
  | read => exact False.elim hw
  | alt e f ih₁ ih₂ =>
    rcases (Language.mem_add _ _ _).mp hw with h | h
    · obtain ⟨σ,hσ⟩ := ih₁ ρ h
      exact ⟨σ,.left hσ⟩
    · obtain ⟨σ,hσ⟩ := ih₂ ρ h
      exact ⟨σ,.right hσ⟩
  | seq e f ih₁ ih₂ =>
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨σ,hσ⟩ := ih₁ ρ hu
    obtain ⟨τ,hτ⟩ := ih₂ σ hv
    exact ⟨τ,.seq hσ hτ⟩
  | star e ih =>
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks generalizing ρ with
    | nil => exact ⟨_,.starZero _ _⟩
    | cons u us rec =>
      obtain ⟨σ,hσ⟩ := ih ρ (hc u (.head _))
      obtain ⟨τ,hτ⟩ := rec σ (fun v hv => hc v (.tail _ hv))
      exact ⟨τ,.starStep hσ hτ⟩
  | capture x e ih =>
    obtain ⟨σ,hσ⟩ := ih ρ hw
    exact ⟨_,.capture x hσ⟩

theorem zeroRegex_correct (e : Expr q) (ρ : Valuation q) (w : Word q) :
    w ∈ (zeroRegex e).matches' ↔ ∃ σ, Run e ρ w σ 0 :=
  ⟨run_of_zero_mem e ρ, fun ⟨_,h⟩ => h.zero_mem rfl⟩

theorem zeroRegex_size (e : Expr q) : regSize (zeroRegex e) ≤ e.size := by
  induction e <;> simp_all [zeroRegex, regSize, Expr.size] <;> omega

end BackreferenceMatching
end

section
open scoped Computability

namespace BackreferenceMatching

variable {q : ℕ}

def Produces (e : Expr q) (ρ : Valuation q) (w : Word q) (σ : Valuation q) : Prop :=
  ∃ i, Run e ρ w σ i

theorem produces_seq {e f : Expr q} {ρ τ : Valuation q} {w : Word q} :
    Produces (.seq e f) ρ w τ ↔
      ∃ u v σ, Produces e ρ u σ ∧ Produces f σ v τ ∧ w = u ++ v := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨u,v,σ,i,j,hu,hv,hw,_⟩ := run_seq_iff.mp h
    exact ⟨u,v,σ,⟨i,hu⟩,⟨j,hv⟩,hw⟩
  · rintro ⟨u,v,σ,⟨i,hu⟩,⟨j,hv⟩,rfl⟩
    exact ⟨i+j,.seq hu hv⟩

theorem produces_capture {e : Expr q} {x : ℕ} {ρ τ : Valuation q} {w : Word q} :
    Produces (.capture x e) ρ w τ ↔ ∃ σ, Produces e ρ w σ ∧ τ = Function.update σ x w := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨σ,hs,he⟩ := run_capture_iff.mp h
    exact ⟨σ,⟨i,hs⟩,he⟩
  · rintro ⟨σ,⟨i,hs⟩,rfl⟩
    exact ⟨i,.capture x hs⟩

/-- An expression may inspect the store but every successful run preserves it. -/
def ReadOnly (e : Expr q) (L : Valuation q → Language (Fin q)) : Prop :=
  ∀ ρ w σ, Produces e ρ w σ ↔ w ∈ L ρ ∧ σ = ρ

theorem readOnly_zero : ReadOnly (.zero : Expr q) (fun _ => 0) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h
  · rintro ⟨h,_⟩; exact False.elim h

theorem readOnly_eps : ReadOnly (.eps : Expr q) (fun _ => 1) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩; obtain rfl : w = [] := h; exact ⟨_,.eps _⟩

theorem readOnly_letter (a : Fin q) : ReadOnly (.letter a) (fun _ => {[a]}) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩; obtain rfl : w = [a] := h; exact ⟨_,.letter _ _⟩

theorem readOnly_ref (x : ℕ) : ReadOnly (.read x : Expr q) (fun ρ => {ρ x}) := by
  intro ρ w σ
  constructor
  · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨h,hs⟩; subst σ; obtain rfl : w = ρ x := h; exact ⟨_,.read _ _⟩

theorem ReadOnly.alt {e f : Expr q} {L K : Valuation q → Language (Fin q)}
    (h : ReadOnly e L) (g : ReadOnly f K) : ReadOnly (.alt e f) (fun ρ => L ρ + K ρ) := by
  intro ρ w σ
  constructor
  · rintro ⟨i,h₀⟩
    rcases run_alt_iff.mp h₀ with hv | hv
    · obtain ⟨hw,hs⟩ := (h _ _ _).mp ⟨i,hv⟩; exact ⟨Or.inl hw,hs⟩
    · obtain ⟨hw,hs⟩ := (g _ _ _).mp ⟨i,hv⟩; exact ⟨Or.inr hw,hs⟩
  · rintro ⟨(hw | hw),rfl⟩
    · obtain ⟨i,hv⟩ := (h _ _ _).mpr ⟨hw,rfl⟩; exact ⟨i,.left hv⟩
    · obtain ⟨i,hv⟩ := (g _ _ _).mpr ⟨hw,rfl⟩; exact ⟨i,.right hv⟩

theorem ReadOnly.seq {e f : Expr q} {L K : Valuation q → Language (Fin q)}
    (h : ReadOnly e L) (g : ReadOnly f K) : ReadOnly (.seq e f) (fun ρ => L ρ * K ρ) := by
  intro ρ w σ
  rw [produces_seq]
  constructor
  · rintro ⟨u,v,τ,hu,hv,rfl⟩
    obtain ⟨hl,rfl⟩ := (h _ _ _).mp hu
    obtain ⟨hr,rfl⟩ := (g _ _ _).mp hv
    exact ⟨Language.append_mem_mul hl hr,rfl⟩
  · rintro ⟨hw,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    exact ⟨u,v,_,(h _ _ _).mpr ⟨hu,rfl⟩,(g _ _ _).mpr ⟨hv,rfl⟩,rfl⟩

theorem ReadOnly.star {e : Expr q} {L : Valuation q → Language (Fin q)}
    (h : ReadOnly e L) : ReadOnly e.star (fun ρ => (L ρ)∗) := by
  intro ρ w σ
  constructor
  · rintro ⟨i,hr⟩
    have hs := run_star_iff.mp hr
    clear hr
    induction hs with
    | nil => exact ⟨Language.nil_mem_kstar _,rfl⟩
    | cons head _ ih =>
      obtain ⟨hu,rfl⟩ := (h _ _ _).mp ⟨_,head⟩
      obtain ⟨hv,rfl⟩ := ih
      obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hv
      exact ⟨Language.mem_kstar.mpr ⟨_ :: chunks,rfl,by simpa using And.intro hu hc⟩,rfl⟩
  · rintro ⟨hw,rfl⟩
    obtain ⟨chunks,rfl,hc⟩ := Language.mem_kstar.mp hw
    clear hw
    induction chunks with
    | nil => exact ⟨0,.starZero _ _⟩
    | cons u us ih =>
      obtain ⟨i,h₁⟩ := (h _ _ _).mpr ⟨hc u (.head _),rfl⟩
      obtain ⟨j,h₂⟩ := ih (fun v hv => hc v (.tail _ hv))
      exact ⟨_,.starStep h₁ h₂⟩

def embedReg : Reg q → Expr q
  | .zero => .zero
  | .epsilon => .eps
  | .char a => .letter a
  | .plus e f => .alt (embedReg e) (embedReg f)
  | .comp e f => .seq (embedReg e) (embedReg f)
  | .star e => .star (embedReg e)

theorem readOnly_embed (r : Reg q) : ReadOnly (embedReg r) (fun _ => r.matches') := by
  induction r with
  | zero => exact readOnly_zero
  | epsilon => exact readOnly_eps
  | char a => exact readOnly_letter a
  | plus _ _ il ir => exact il.alt ir
  | comp _ _ il ir => exact il.seq ir
  | star _ ih => exact ih.star

def Branch.expression (p : Branch q) (x : ℕ) : Expr q :=
  .seq (embedReg p.first) (.seq (.capture x (embedReg p.copy))
    (.seq (embedReg p.middle) (.seq (.read x) (embedReg p.last))))

theorem branch_expression_iff (p : Branch q) (x : ℕ) (w : Word q) :
    Matches (p.expression x) w ↔ ABCBD p w := by
  change (∃ σ, Produces _ (initial q) w σ) ↔ _
  constructor
  · rintro ⟨σ,h⟩
    obtain ⟨a,t,ρ,ha,ht,rfl⟩ := produces_seq.mp h
    obtain ⟨hal,rfl⟩ := (readOnly_embed _ _ _ _).mp ha
    obtain ⟨b,t,ρ,hb,ht,rfl⟩ := produces_seq.mp ht
    obtain ⟨ρ',hbody,rfl⟩ := produces_capture.mp hb
    obtain ⟨hbl,rfl⟩ := (readOnly_embed _ _ _ _).mp hbody
    obtain ⟨c,t,ρ,hc,ht,rfl⟩ := produces_seq.mp ht
    obtain ⟨hcl,rfl⟩ := (readOnly_embed _ _ _ _).mp hc
    obtain ⟨u,d,ρ,hu,hd,rfl⟩ := produces_seq.mp ht
    obtain ⟨he,rfl⟩ := (readOnly_ref _ _ _ _).mp hu
    have eq : u = b := by
      simpa only [Function.update_self] using (show u = (Function.update (initial q) x b) x from he)
    obtain ⟨hdl,_⟩ := (readOnly_embed _ _ _ _).mp hd
    exact ⟨a,b,c,d,hal,hbl,hcl,hdl,by simp [eq,List.append_assoc]⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩
    let ρ := initial q
    let σ := Function.update ρ x b
    refine ⟨σ,produces_seq.mpr ⟨a,b ++ (c ++ (b ++ d)),ρ,(readOnly_embed _ _ _ _).mpr ⟨ha,rfl⟩,?_,
      by simp [List.append_assoc]⟩⟩
    refine produces_seq.mpr ⟨b,_,σ,produces_capture.mpr ⟨ρ,(readOnly_embed _ _ _ _).mpr ⟨hb,rfl⟩,rfl⟩,?_,rfl⟩
    refine produces_seq.mpr ⟨c,_,σ,(readOnly_embed _ _ _ _).mpr ⟨hc,rfl⟩,?_,rfl⟩
    exact produces_seq.mpr ⟨b,d,σ,(readOnly_ref _ _ _ _).mpr ⟨show b = σ x by simp [σ],rfl⟩,
      (readOnly_embed _ _ _ _).mpr ⟨hd,rfl⟩,rfl⟩

end BackreferenceMatching
end

section
open scoped Computability

namespace BackreferenceMatching.Dominating

abbrev W := Word 3
abbrev E := Expr 3
abbrev Store := Valuation 3

def unary (n : ℕ) : W := List.replicate n 0

theorem unary_add (a b : ℕ) : unary (a+b) = unary a ++ unary b :=
  List.replicate_add ..

theorem unary_injective : Function.Injective unary := by
  intro a b h
  simpa [unary] using congrArg List.length h

/-- A nonzero terminator uniquely determines the first unary field. -/
theorem field_injective {tag : Fin 3} (ht : tag ≠ 0) {m n : ℕ} {u v : W}
    (h : unary m ++ tag :: u = unary n ++ tag :: v) : m = n ∧ u = v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa [unary] using h
    | succ n =>
      simp [unary,List.replicate_succ] at h
      exact False.elim (ht h.1)
  | succ m ih =>
    cases n with
    | zero =>
      simp [unary,List.replicate_succ] at h
      exact False.elim (ht h.1.symm)
    | succ n =>
      have h' : unary m ++ tag :: u = unary n ++ tag :: v := by
        simpa [unary,List.replicate_succ] using h
      obtain ⟨rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl⟩

def zeros : E := .star (.letter 0)

theorem readOnly_zeros : ReadOnly zeros (fun _ => {w | ∃ n, w = unary n}) := by
  intro ρ w σ
  unfold zeros
  rw [(readOnly_letter (0 : Fin 3)).star ρ w σ]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    obtain ⟨us,rfl,hus⟩ := Language.mem_kstar.mp h
    refine ⟨us.length,?_⟩
    clear h
    induction us with
    | nil => rfl
    | cons a us ih =>
      have ha : a = [0] := hus a (.head _)
      have hb := ih (fun v hv => hus v (.tail _ hv))
      simp [ha,hb,unary,List.replicate_succ]
  · rintro ⟨n,rfl⟩
    refine Language.mem_kstar.mpr ⟨List.replicate n [0],?_,?_⟩
    · induction n with
      | zero => rfl
      | succ n ih => simp_all [unary,List.replicate_succ]
    · intro v hv
      exact List.eq_of_mem_replicate hv

def marked (v : ℕ) : W := unary v ++ [1]

def packed (vs : List ℕ) : W := vs.flatMap marked

def rowWord (vs : List ℕ) : W := packed vs ++ [2]

def tableWord (rs : List (List ℕ)) : W := rs.flatMap rowWord

def images {β : Type} (enc : β → W) (P : β → Prop) : Language (Fin 3) :=
  {w | ∃ b, P b ∧ w = enc b}

theorem star_images {β : Type} (enc : β → W) (P : β → Prop) (w : W) :
    w ∈ (images enc P)∗ ↔ ∃ bs : List β, (∀ b ∈ bs, P b) ∧ w = bs.flatMap enc := by
  constructor
  · intro hw
    obtain ⟨us,rfl,hu⟩ := Language.mem_kstar.mp hw
    clear hw
    induction us with
    | nil => exact ⟨[],by simp,rfl⟩
    | cons a us ih =>
      obtain ⟨b,hb,rfl⟩ := hu a (.head _)
      obtain ⟨bs,hbs,he⟩ := ih (fun v hv => hu v (.tail _ hv))
      exact ⟨b :: bs,by simpa using And.intro hb hbs,by simp [he]⟩
  · rintro ⟨bs,hbs,rfl⟩
    refine Language.mem_kstar.mpr ⟨bs.map enc,by simp [List.flatMap_def],?_⟩
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,hbs a ha,rfl⟩

/-- Two levels of self-delimiting fields, with 1 separating numbers and 2 ending rows. -/
private def decode (a : ℕ) (rev : List ℕ) : W → List (List ℕ)
  | [] => []
  | c :: cs =>
    if c = 0 then decode (a+1) rev cs
    else if c = 1 then decode 0 (a :: rev) cs
    else rev.reverse :: decode 0 [] cs

private theorem decode_unary (a n : ℕ) (rev : List ℕ) (w : W) :
    decode a rev (unary n ++ w) = decode (a+n) rev w := by
  induction n generalizing a with
  | zero => simp [unary]
  | succ n ih =>
    simp only [unary,List.replicate_succ,List.cons_append,decode,if_true]
    exact (ih (a+1)).trans (by rw [show a+1+n = a+(n+1) by omega])

private theorem decode_packed (vs rev : List ℕ) (w : W) :
    decode 0 rev (packed vs ++ w) = decode 0 (vs.reverse ++ rev) w := by
  induction vs generalizing rev with
  | nil => simp [packed]
  | cons x xs ih =>
    simp only [packed,List.flatMap_cons,marked,List.append_assoc,List.singleton_append]
    rw [decode_unary]
    rw [Nat.zero_add]
    change decode 0 (x :: rev) (packed xs ++ w) = _
    simpa [List.reverse_cons,List.append_assoc] using ih (x :: rev)

theorem decode_table (rs : List (List ℕ)) : decode 0 [] (tableWord rs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change decode 0 [] ((packed r ++ [2]) ++ tableWord rs) = _
    rw [List.append_assoc,decode_packed]
    simp [decode,ih]

theorem table_injective : Function.Injective tableWord := by
  intro rs rows h
  simpa only [decode_table] using congrArg (decode 0 []) h

def cell : E := .seq zeros (.letter 1)
def skip : E := .star cell

theorem readOnly_cell : ReadOnly cell (fun _ => images marked (fun _ => True)) := by
  intro ρ w σ
  unfold cell
  rw [(readOnly_zeros.seq (readOnly_letter 1)) ρ w σ]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    obtain ⟨u,⟨n,rfl⟩,v,hv,rfl⟩ := Language.mem_mul.mp h
    obtain rfl : v = [1] := hv
    exact ⟨n,trivial,rfl⟩
  · rintro ⟨n,_,rfl⟩
    exact Language.append_mem_mul (show unary n ∈ {v : W | ∃ n, v = unary n} from ⟨n,rfl⟩)
      (show [1] ∈ ({[1]} : Language (Fin 3)) from rfl)

theorem readOnly_skip : ReadOnly skip (fun _ => {w | ∃ vs, w = packed vs}) := by
  intro ρ w σ
  unfold skip
  rw [readOnly_cell.star ρ w σ,star_images]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨bs,_,hw⟩; exact ⟨bs,hw⟩
  · rintro ⟨bs,hw⟩; exact ⟨bs,by simp,hw⟩

end BackreferenceMatching.Dominating
end

section
open scoped Computability

namespace BackreferenceMatching.Dominating

def choiceCell : ℕ → E
  | 0 => .zero
  | k+1 => .alt (.seq (.read k) (.letter 1)) (choiceCell k)

def choices (ρ : Store) (k : ℕ) : Language (Fin 3) :=
  {w | ∃ i < k, w = ρ i ++ [1]}

theorem readOnly_choiceCell (k : ℕ) : ReadOnly (choiceCell k) (fun ρ => choices ρ k) := by
  induction k with
  | zero =>
    intro ρ w σ
    rw [choiceCell,readOnly_zero ρ w σ]
    change (False ∧ _) ↔ ((∃ i < 0, _) ∧ _)
    simp
  | succ k ih =>
    intro ρ w σ
    rw [choiceCell,(((readOnly_ref k).seq (readOnly_letter 1)).alt ih) ρ w σ]
    apply and_congr_left
    intro _
    change ((_ ∈ _ * _) ∨ w ∈ choices ρ k) ↔ ∃ i < k+1, _
    constructor
    · rintro (hw | ⟨i,hi,he⟩)
      · obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
        obtain rfl : u = ρ k := hu
        obtain rfl : v = [1] := hv
        exact ⟨k,by omega,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i = k
      · subst i
        exact Or.inl (Language.append_mem_mul (show ρ k ∈ ({ρ k} : Language (Fin 3)) from rfl)
          (show [1] ∈ ({[1]} : Language (Fin 3)) from rfl))
      · exact Or.inr ⟨i,by omega,rfl⟩

def row (k : ℕ) : E := .seq (.seq (.seq skip (choiceCell k)) skip) (.letter 2)

def allCells : Language (Fin 3) := {w | ∃ vs, w = packed vs}

def rowLanguage (ρ : Store) (k : ℕ) : Language (Fin 3) :=
  ((allCells * choices ρ k) * allCells) * {[2]}

theorem readOnly_row (k : ℕ) : ReadOnly (row k) (fun ρ => rowLanguage ρ k) :=
  ((readOnly_skip.seq (readOnly_choiceCell k)).seq readOnly_skip).seq (readOnly_letter 2)

def Hit (ρ : Store) (k : ℕ) (vs : List ℕ) : Prop :=
  ∃ v ∈ vs, ∃ i < k, ρ i = unary v

theorem row_language (ρ : Store) (k : ℕ) (hρ : ∀ i < k, ∃ v, ρ i = unary v) :
    rowLanguage ρ k = images rowWord (Hit ρ k) := by
  ext w
  constructor
  · intro hw
    obtain ⟨u,hu,endMark,hm,rfl⟩ := Language.mem_mul.mp hw
    obtain rfl : endMark = [2] := hm
    obtain ⟨t,ht,r,⟨post,rfl⟩,rfl⟩ := Language.mem_mul.mp hu
    obtain ⟨l,⟨pre,rfl⟩,mid,⟨i,hi,rfl⟩,rfl⟩ := Language.mem_mul.mp ht
    obtain ⟨v,hv⟩ := hρ i hi
    exact ⟨pre ++ v :: post,⟨v,by simp,i,hi,hv⟩,by simp [hv,rowWord,packed,marked,List.append_assoc]⟩
  · rintro ⟨vs,⟨v,hv,i,hi,hs⟩,rfl⟩
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hv
    have hl : packed pre ∈ allCells := ⟨pre,rfl⟩
    have hr : packed post ∈ allCells := ⟨post,rfl⟩
    have hm : marked v ∈ choices ρ k := ⟨i,hi,by rw [hs]; rfl⟩
    have he : [2] ∈ ({[2]} : Language (Fin 3)) := rfl
    have h := Language.append_mem_mul (Language.append_mem_mul (Language.append_mem_mul hl hm) hr) he
    simpa [rowLanguage,rowWord,packed,List.append_assoc] using h

theorem table_iff (k : ℕ) (rs : List (List ℕ)) (ρ σ : Store)
    (hρ : ∀ i < k, ∃ v, ρ i = unary v) :
    Produces (.star (row k)) ρ (tableWord rs) σ ↔ (∀ r ∈ rs, Hit ρ k r) ∧ σ = ρ := by
  rw [(readOnly_row k).star ρ _ σ]
  change (_ ∈ (rowLanguage ρ k)∗ ∧ _) ↔ _
  rw [row_language ρ k hρ,star_images]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨rows,h,he⟩
    obtain rfl := table_injective (show tableWord rs = tableWord rows from he)
    exact h
  · exact fun h => ⟨rs,h,rfl⟩

end BackreferenceMatching.Dominating
end

section
namespace BackreferenceMatching.Dominating

/-- Each header field lets one capture choose any prefix of a fixed unary word. -/
def withGuesses : ℕ → E → E
  | 0, body => body
  | k+1, body =>
    .seq (.capture k zeros) (.seq zeros (.seq (.letter 2) (withGuesses k body)))

def header : ℕ → ℕ → W
  | 0, _ => []
  | k+1, n => unary n ++ 2 :: header k n

def Guesses (k n : ℕ) (ρ σ : Store) : Prop :=
  (∀ i < k, ∃ v ≤ n, σ i = unary v) ∧ ∀ i, k ≤ i → σ i = ρ i

theorem one_guess (k n : ℕ) (body : E) (ρ τ : Store) (tail : W) :
    Produces (.seq (.capture k zeros) (.seq zeros (.seq (.letter 2) body)))
      ρ (unary n ++ 2 :: tail) τ ↔
    ∃ d ≤ n, Produces body (Function.update ρ k (unary d)) tail τ := by
  constructor
  · intro h
    obtain ⟨u,s,σ,hcap,hs,he⟩ := produces_seq.mp h
    obtain ⟨σ',hbody,rfl⟩ := produces_capture.mp hcap
    obtain ⟨⟨a,rfl⟩,rfl⟩ := (readOnly_zeros _ _ _).mp hbody
    obtain ⟨v,t,σ,hv,ht,rfl⟩ := produces_seq.mp hs
    obtain ⟨⟨b,rfl⟩,rfl⟩ := (readOnly_zeros _ _ _).mp hv
    obtain ⟨mark,rest,σ,hm,hr,rfl⟩ := produces_seq.mp ht
    obtain ⟨hm',rfl⟩ := (readOnly_letter 2 _ _ _).mp hm
    obtain rfl : mark = [2] := hm'
    have hh : unary n ++ 2 :: tail = unary (a+b) ++ 2 :: rest := by
      simpa [unary_add,List.append_assoc] using he
    obtain ⟨eq,rfl⟩ := field_injective (by decide : (2 : Fin 3) ≠ 0) hh
    exact ⟨a,by omega,hr⟩
  · rintro ⟨d,hd,h⟩
    let σ := Function.update ρ k (unary d)
    refine produces_seq.mpr ⟨unary d,unary (n-d) ++ 2 :: tail,σ,
      produces_capture.mpr ⟨ρ,(readOnly_zeros _ _ _).mpr ⟨⟨d,rfl⟩,rfl⟩,rfl⟩,?_,?_⟩
    · refine produces_seq.mpr ⟨unary (n-d),2 :: tail,σ,(readOnly_zeros _ _ _).mpr ⟨⟨_,rfl⟩,rfl⟩,?_,rfl⟩
      exact produces_seq.mpr ⟨[2],tail,σ,(readOnly_letter 2 _ _ _).mpr ⟨rfl,rfl⟩,h,rfl⟩
    · rw [← List.append_assoc,← unary_add,show d+(n-d)=n by omega]

theorem withGuesses_iff (k n : ℕ) (body : E) (ρ τ : Store) (w : W) :
    Produces (withGuesses k body) ρ (header k n ++ w) τ ↔
    ∃ σ, Guesses k n ρ σ ∧ Produces body σ w τ := by
  induction k generalizing ρ with
  | zero =>
    change Produces body ρ w τ ↔ _
    constructor
    · exact fun h => ⟨ρ,⟨by simp,by simp⟩,h⟩
    · rintro ⟨σ,⟨_,h⟩,hr⟩
      have he : σ = ρ := funext (fun i => h i (Nat.zero_le i))
      rwa [he] at hr
  | succ k ih =>
    simp only [withGuesses,header,List.append_assoc,List.cons_append,one_guess]
    constructor
    · rintro ⟨d,hd,hr⟩
      obtain ⟨σ,⟨hlo,hhi⟩,hb⟩ := (ih _).mp hr
      refine ⟨σ,⟨?_,?_⟩,hb⟩
      · intro i hi
        by_cases hk : i = k
        · subst i
          exact ⟨d,hd,by rw [hhi k (by omega),Function.update_self]⟩
        · exact hlo i (by omega)
      · intro i hi
        rw [hhi i (by omega),Function.update_of_ne (by omega : i ≠ k)]
    · rintro ⟨σ,⟨hlo,hhi⟩,hb⟩
      obtain ⟨d,hd,he⟩ := hlo k (by omega)
      refine ⟨d,hd,(ih _).mpr ⟨σ,⟨fun i hi => hlo i (by omega),?_⟩,hb⟩⟩
      intro i hi
      by_cases hk : i = k
      · subst i; simpa only [Function.update_self] using he
      · rw [Function.update_of_ne hk,hhi i (by omega)]

end BackreferenceMatching.Dominating
end

section
namespace BackreferenceMatching.Dominating

def edgeNeighbors {n : ℕ} (v : Fin n) (e : Fin n × Fin n) : List ℕ :=
  (if e.1 = v then [e.2.val] else []) ++ (if e.2 = v then [e.1.val] else [])

def closedRow (g : InputGraph) (v : Fin g.vertices) : List ℕ :=
  v.val :: g.edges.flatMap (edgeNeighbors v)

def graphRows (g : InputGraph) : List (List ℕ) := (List.finRange g.vertices).map (closedRow g)

def expression (k : ℕ) := withGuesses k (.star (row k))

def graphWord (k : ℕ) (g : InputGraph) := header k g.vertices ++ tableWord (graphRows g)

theorem mem_closedRow (g : InputGraph) (v : Fin g.vertices) (z : ℕ) :
    z ∈ closedRow g v ↔ ∃ u : Fin g.vertices, z = u.val ∧ (u = v ∨ g.adjacent u v) := by
  rw [closedRow,List.mem_cons,List.mem_flatMap]
  constructor
  · rintro (he | ⟨⟨a,b⟩,hab,hm⟩)
    · exact ⟨v,he,Or.inl rfl⟩
    · simp only [edgeNeighbors,List.mem_append] at hm
      rcases hm with hl | hr
      · split at hl
        · rename_i ha; subst a
          exact ⟨b,by simpa using hl,Or.inr (Or.inr hab)⟩
        · cases hl
      · split at hr
        · rename_i hb; subst b
          exact ⟨a,by simpa using hr,Or.inr (Or.inl hab)⟩
        · cases hr
  · rintro ⟨u,rfl,rfl | (hu | hu)⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(u,v),hu,by simp [edgeNeighbors]⟩
    · exact Or.inr ⟨(v,u),hu,by simp [edgeNeighbors]⟩

theorem matches_graph (k : ℕ) (g : InputGraph) :
    Matches (expression k) (graphWord k g) ↔
    ∃ σ, Guesses k g.vertices (initial 3) σ ∧ ∀ v, Hit σ k (closedRow g v) := by
  change (∃ τ, Produces (withGuesses k _) _ (header k g.vertices ++ _) τ) ↔ _
  constructor
  · rintro ⟨τ,h⟩
    obtain ⟨σ,hg,ht⟩ := (withGuesses_iff ..).mp h
    have hall := (table_iff k (graphRows g) σ τ (fun i hi =>
      (hg.1 i hi).imp fun _ hz => hz.2)).mp ht
    exact ⟨σ,hg,fun v => hall.1 _ (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩)⟩
  · rintro ⟨σ,hg,h⟩
    refine ⟨σ,(withGuesses_iff ..).mpr ⟨σ,hg,(table_iff k _ σ σ (fun i hi =>
      (hg.1 i hi).imp fun _ hz => hz.2)).mpr ⟨?_,rfl⟩⟩⟩
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact h v

/-- The vertex header is unary. The length may therefore grow polynomially,
while the expression depends only on the parameter. -/
theorem dominated_iff (k : ℕ) (g : InputGraph) (hk : k ≤ g.vertices) :
    g.dominatedBy k ↔ Matches (expression k) (graphWord k g) := by
  classical
  rw [matches_graph]
  constructor
  · rintro ⟨s,hs,hdom⟩
    let e : Fin k ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
    let σ : Store := fun i => if hi : i < k then unary (e ⟨i,hi⟩).val.val else []
    refine ⟨σ,⟨?_,?_⟩,?_⟩
    · intro i hi
      exact ⟨_,(e ⟨i,hi⟩).val.isLt.le,by simp [σ,hi]⟩
    · intro i hi
      simp [σ,show ¬ i < k by omega,initial]
    · intro v
      obtain ⟨u,hu,ha⟩ : ∃ u ∈ s, u = v ∨ g.adjacent u v := by
        rcases hdom v with hv | ⟨u,hu,hadj⟩
        · exact ⟨v,hv,Or.inl rfl⟩
        · exact ⟨u,hu,Or.inr hadj⟩
      let i := e.symm ⟨u,hu⟩
      have hi : e i = ⟨u,hu⟩ := e.apply_symm_apply _
      refine ⟨u.val,(mem_closedRow ..).mpr ⟨u,rfl,ha⟩,i.val,i.isLt,?_⟩
      simp [σ,i.isLt,hi]
  · rintro ⟨σ,hg,hrows⟩
    let value (i : Fin k) := Classical.choose (hg.1 i.val i.isLt)
    have hvalue (i : Fin k) : σ i.val = unary (value i) := (Classical.choose_spec (hg.1 i.val i.isLt)).2
    let codes := Finset.univ.image value
    let chosen : Finset (Fin g.vertices) := Finset.univ.filter (fun v => v.val ∈ codes)
    have small : chosen.card ≤ k := calc
      chosen.card ≤ codes.card := Finset.card_le_card_of_injOn Fin.val
        (fun u hu => (Finset.mem_filter.mp hu).2) Fin.val_injective.injOn
      _ ≤ k := (Finset.card_image_le).trans (by simp)
    obtain ⟨s,hsub,_,hs⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ chosen) small (by simpa using hk)
    refine ⟨s,hs,?_⟩
    intro v
    obtain ⟨z,hz,i,hi,he⟩ := hrows v
    obtain ⟨u,rfl,ha⟩ := (mem_closedRow ..).mp hz
    have eq := unary_injective ((hvalue ⟨i,hi⟩).symm.trans he)
    have hu : u ∈ s := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,eq⟩⟩)
    rcases ha with rfl | ha
    · exact Or.inl hu
    · exact Or.inr ⟨u,hu,ha⟩

def reduction (k : ℕ) (g : InputGraph) : E × W :=
  if k ≤ g.vertices then (expression k,graphWord k g) else (.zero,[])

theorem reduction_iff (k : ℕ) (g : InputGraph) :
    g.dominatedBy k ↔ Matches (reduction k g).1 (reduction k g).2 := by
  by_cases h : k ≤ g.vertices
  · simpa [reduction,h] using dominated_iff k g h
  · simp only [reduction,h,if_false]
    constructor
    · rintro ⟨s,hs,_⟩
      have bound := Finset.card_le_univ s
      simp [hs] at bound
      exact False.elim (h bound)
    · rintro ⟨_,_,hr⟩; cases hr

theorem choiceCell_size (k : ℕ) : (choiceCell k).size = 4*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [choiceCell,Expr.size,ih]; omega

theorem withGuesses_size (k : ℕ) (e : E) : (withGuesses k e).size = 9*k+e.size := by
  induction k with
  | zero => simp [withGuesses]
  | succ k ih => simp [withGuesses,zeros,Expr.size,ih]; omega

theorem expression_size (k : ℕ) : (expression k).size = 13*k+16 := by
  simp [expression,withGuesses_size,row,skip,cell,zeros,Expr.size,choiceCell_size]
  omega

end BackreferenceMatching.Dominating
end

section
namespace BackreferenceMatching.Dominating

private def names : ℕ → List ℕ
  | 0 => []
  | k+1 => k :: names k

private theorem in_names {i k : ℕ} : i ∈ names k ↔ i < k := by
  induction k with
  | zero => simp [names]
  | succ k ih => simp [names,ih]; omega

private theorem names_unique (k : ℕ) : (names k).eraseDups = names k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [names,List.eraseDups_cons]
    have hf : (names k).filter (fun x => !(x == k)) = names k := by
      apply List.filter_eq_self.mpr
      intro x hx
      have := in_names.mp hx
      simp [show x ≠ k by omega]
    rw [hf,ih]

private theorem choice_names (k : ℕ) : (choiceCell k).variables = names k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [choiceCell,Expr.variables,ih,names]

private theorem with_names (k : ℕ) (e : E) : (withGuesses k e).variables = names k ++ e.variables := by
  induction k with
  | zero => rfl
  | succ k ih => simp [withGuesses,Expr.variables,zeros,ih,names]

private theorem canonical_names (k : ℕ) : (expression k).variables.eraseDups = names k := by
  have hc : ((row k).star).variables = names k := by
    simp [row,skip,cell,zeros,Expr.variables,choice_names]
  rw [expression,with_names,hc,List.eraseDups_append,names_unique]
  have rem : (names k).removeAll (names k) = [] := by
    simp [List.removeAll,List.filter_eq_nil_iff]
  simp [rem]

private theorem name_index {i k : ℕ} (hi : i < k) : (names k).idxOf i = k-(i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = i
    · subst i; simp [names]
    · rw [names,List.idxOf_cons_ne _ h,ih (by omega)]
      omega

/-- The two indexed instruction templates in the prefix encoding of the expression. -/
def guessCode (i : ℕ) := [4,6,i,5,2,0,4,5,2,0,4,2,2]
def choiceCode (i : ℕ) := [3,4,7,i,2,1]

private theorem with_code (k m : ℕ) (hm : m ≤ k) (body : E) :
    exprCodeWith (names k) (withGuesses m body) =
      (List.range' (k-m) m).flatMap guessCode ++ exprCodeWith (names k) body := by
  induction m with
  | zero => simp [withGuesses]
  | succ m ih =>
    rw [withGuesses,List.range'_succ,List.flatMap_cons]
    simp [exprCodeWith,zeros,guessCode,ih (by omega),name_index (show m < k by omega),
      show k-(m+1)+1 = k-m by omega,List.append_assoc]

private theorem choice_code (k m : ℕ) (hm : m ≤ k) :
    exprCodeWith (names k) (choiceCell m) =
      (List.range' (k-m) m).flatMap choiceCode ++ [0] := by
  induction m with
  | zero => simp [choiceCell,exprCodeWith]
  | succ m ih =>
    rw [choiceCell,List.range'_succ,List.flatMap_cons]
    simp [exprCodeWith,choiceCode,ih (by omega),name_index (show m < k by omega),
      show k-(m+1)+1 = k-m by omega,List.append_assoc]

def beforeChoice : List ℕ := [5,4,4,4,5,4,5,2,0,2,1]
def afterChoice : List ℕ := [0,5,4,5,2,0,2,1,2,2]

theorem expression_code (k : ℕ) :
    exprCode (expression k) =
      (List.range k).flatMap guessCode ++ beforeChoice ++
        (List.range k).flatMap choiceCode ++ afterChoice := by
  rw [exprCode,canonical_names,expression,with_code k k (by omega)]
  simp [row,skip,cell,zeros,exprCodeWith,choice_code k k (by omega),beforeChoice,afterChoice,
    List.range_eq_range',List.append_assoc]

end BackreferenceMatching.Dominating
end

section
namespace BackreferenceMatching.Dominating

def fieldData (n tag : ℕ) : List ℕ := List.replicate n 0 ++ [tag]

def headerData (k n : ℕ) := (List.replicate k (fieldData n 2)).flatten

def edgeData {n : ℕ} (v : Fin n) (e : Fin n × Fin n) : List ℕ :=
  (if e.1 = v then fieldData e.2.val 1 else []) ++
  (if e.2 = v then fieldData e.1.val 1 else [])

def rowData (g : InputGraph) (v : Fin g.vertices) : List ℕ :=
  fieldData v.val 1 ++ g.edges.flatMap (edgeData v) ++ [2]

def tableData (g : InputGraph) := (List.finRange g.vertices).flatMap (rowData g)

theorem flatMap_constant {α β : Type} (xs : List α) (v : List β) :
    xs.flatMap (fun _ => v) = (List.replicate xs.length v).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,ih]

theorem header_data (k n : ℕ) : wordCode (header k n) = headerData k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [header,wordCode,List.map_append,List.map_cons]
    change (unary n).map Fin.val ++ 2 :: wordCode (header k n) = _
    rw [ih]
    simp [headerData,fieldData,unary,List.replicate_succ,List.append_assoc]

theorem edge_data {n : ℕ} (v : Fin n) (e : Fin n × Fin n) :
    wordCode (packed (edgeNeighbors v e)) = edgeData v e := by
  by_cases h : e.1 = v <;> by_cases h' : e.2 = v <;>
    simp [wordCode,packed,edgeNeighbors,edgeData,h,h',marked,unary,fieldData,List.append_assoc]

theorem row_data (g : InputGraph) (v : Fin g.vertices) :
    wordCode (rowWord (closedRow g v)) = rowData g v := by
  have all (es : List (Fin g.vertices × Fin g.vertices)) :
      wordCode (packed (es.flatMap (edgeNeighbors v))) = es.flatMap (edgeData v) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      change (List.flatMap marked (_ ++ _)).map Fin.val = _
      rw [List.flatMap_append,List.map_append]
      exact congrArg₂ List.append (edge_data v e) ih
  simp only [closedRow,rowWord,wordCode,List.map_append,packed,List.flatMap_cons]
  change (marked v.val).map Fin.val ++ wordCode (packed (g.edges.flatMap (edgeNeighbors v))) ++ [2] = _
  rw [all]
  simp [rowData,marked,fieldData,unary,List.append_assoc]

theorem table_data (g : InputGraph) : wordCode (tableWord (graphRows g)) = tableData g := by
  have aux (vs : List (Fin g.vertices)) :
      wordCode (tableWord (vs.map (closedRow g))) = vs.flatMap (rowData g) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map_cons,List.flatMap_cons]
      change (rowWord (closedRow g v) ++ tableWord (vs.map (closedRow g))).map Fin.val = _
      rw [List.map_append]
      exact congrArg₂ List.append (row_data g v) ih
  exact aux _

theorem regex_input_data {k : ℕ} {g : InputGraph} (h : k ≤ g.vertices) :
    regexInput (reduction k g).1 (reduction k g).2 =
      exprCode (expression k) ++ headerData k g.vertices ++ tableData g := by
  simp only [reduction,h,if_true,regexInput,graphWord,wordCode,List.map_append]
  change _ ++ (wordCode (header k g.vertices) ++ wordCode (tableWord (graphRows g))) = _
  simp [header_data,table_data,List.append_assoc]

theorem parameter_size (k : ℕ) (g : InputGraph) : (reduction k g).1.size ≤ 13*k+16 := by
  by_cases h : k ≤ g.vertices
  · simp [reduction,h,expression_size]
  · simp [reduction,h,Expr.size]

end BackreferenceMatching.Dominating
end

section
namespace BackreferenceMatching.OutputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def Emits (B : ℕ) (c : Com) (σ : Env) (out : List ℕ) (K : ℕ) : Prop :=
  Lax808846Proofs.Reasoning.Run B c σ {σ with out := σ.out ++ out} K

theorem emits_write {B val : ℕ} {e : Lax808846Proofs.Imp.Expr} {σ : Env} (h : e.evalB B σ = some val) :
    Emits B (.write e) σ [val] (1+e.size) := Lax808846Proofs.Reasoning.Run.write h

theorem emits_seq {B K J : ℕ} {c d : Com} {σ : Env} {u v : List ℕ}
    (h : Emits B c σ u K) (h' : Emits B d {σ with out := σ.out ++ u} v J) :
    Emits B (.seq c d) σ (u ++ v) (K+J) := by
  simpa [Emits,List.append_assoc] using Lax808846Proofs.Reasoning.Run.seq h h'

theorem emits_skip (B : ℕ) (σ : Env) : Emits B .skip σ [] 1 := by
  simpa [Emits] using Lax808846Proofs.Reasoning.Run.skip (σ := σ) (B := B)

def prints : List Lax808846Proofs.Imp.Expr → Com
  | [] => .skip
  | e :: es => .seq (.write e) (prints es)

def printsCost (es : List Lax808846Proofs.Imp.Expr) : ℕ := (es.map fun e => 1+e.size).sum+1

theorem prints_spec {B : ℕ} (σ : Env) (es : List Lax808846Proofs.Imp.Expr) (vs : List ℕ)
    (h : es.Forall₂ (fun e v => e.evalB B σ = some v) vs) :
    Emits B (prints es) σ vs (printsCost es) := by
  induction es generalizing σ vs with
  | nil => cases h; exact emits_skip B σ
  | cons e es ih =>
    cases h with
    | cons he hs =>
      rename_i v vs
      have hout (e' : Lax808846Proofs.Imp.Expr) : e'.evalB B {σ with out := σ.out ++ [v]} = e'.evalB B σ := by
        induction e' with
        | lit => rfl
        | var => rfl
        | get _ _ hi => simp [Lax808846Proofs.Imp.Expr.evalB,hi]
        | bin _ _ _ h₁ h₂ => simp [Lax808846Proofs.Imp.Expr.evalB,h₁,h₂]
      have htail := ih {σ with out := σ.out ++ [v]} vs
        (hs.imp (fun e' v' he' => by rw [hout]; exact he'))
      simpa [prints,printsCost,Nat.add_assoc] using emits_seq (emits_write he) htail

theorem while_step {B : ℕ} {c : Com} {b : Cond} {σ τ η : Env} {I J : ℕ}
    (hb : b.evalB B σ = some true) (hc : Lax808846Proofs.Reasoning.Run B c σ τ I) (hr : Lax808846Proofs.Reasoning.Run B (.while b c) τ η J) :
    Lax808846Proofs.Reasoning.Run B (.while b c) σ η (1+b.size+I+J) := by
  obtain ⟨i,hi,he⟩ := hc
  obtain ⟨j,hj,hr⟩ := hr
  exact ⟨_,by omega,.while_true hb he hr⟩

def loopAt (σ : Env) (x : String) (i : ℕ) (out : List ℕ) : Env :=
  {σ.setVar x i with out := out}

@[simp] theorem loopAt_counter (σ : Env) (x : String) (i : ℕ) (out : List ℕ) :
    (loopAt σ x i out).vars x = i := by simp [loopAt,Env.setVar]

@[simp] theorem loopAt_other (σ : Env) {x y : String} (hy : y ≠ x) (i : ℕ) (out : List ℕ) :
    (loopAt σ x i out).vars y = σ.vars y := by simp [loopAt,Env.setVar,hy]

private theorem loopAt_twice (σ : Env) (x : String) (i j : ℕ) (o : List ℕ) :
    (loopAt σ x i o).setVar x j = loopAt σ x j o := by
  simp [loopAt,Env.setVar]
  funext y
  by_cases h : y = x <;> simp [h]

private theorem loopAt_restore (σ : Env) (x : String) (h : σ.vars x = 0) (o : List ℕ) :
    loopAt σ x 0 o = {σ with out := o} := by
  have he : (fun y => if y=x then 0 else σ.vars y) = σ.vars := by
    funext y
    by_cases hy : y = x <;> simp [hy,h]
  simp [loopAt,Env.setVar,he]

def forWrites (x : String) (stop : Lax808846Proofs.Imp.Expr) (body : Com) : Com :=
  .seq (.while (.lt (.var x) stop) (.seq body (.assign x (.add (.var x) (.lit 1)))))
    (.assign x (.lit 0))

/-- A counted loop emits the concatenation of its iterations. Its index is
restored to zero, so a later loop may reuse the same scalar. -/
theorem forWrites_spec {B n P : ℕ} {σ : Env} {x : String} {stop : Lax808846Proofs.Imp.Expr} {body : Com}
    {f : ℕ → List ℕ} (hB : 1 < B) (hn : n < B) (h0 : σ.vars x = 0)
    (hstop : ∀ i ≤ n, ∀ o, stop.evalB B (loopAt σ x i o) = some n)
    (hbody : ∀ i < n, ∀ o, Emits B body (loopAt σ x i o) (f i) P) :
    Emits B (forWrites x stop body) σ ((List.range n).flatMap f)
      ((P+stop.size+7)*n + stop.size+5) := by
  let cond := Cond.lt (.var x) stop
  let step := Com.seq body (.assign x (.add (.var x) (.lit 1)))
  have test (i : ℕ) (hi : i ≤ n) (o : List ℕ) :
      cond.evalB B (loopAt σ x i o) = some (decide (i < n)) :=
    by
      have ev := evalB_var (σ := loopAt σ x i o) (x := x)
        (show (loopAt σ x i o).vars x < B by simpa using hi.trans_lt hn)
      simpa only [loopAt_counter] using evalB_condLt ev (hstop i hi o)

  have iter (r i : ℕ) (hs : i+r=n) (o : List ℕ) :
      Lax808846Proofs.Reasoning.Run B (.while cond step) (loopAt σ x i o)
        (loopAt σ x n (o ++ (List.range' i r).flatMap f))
        ((P+stop.size+7)*r + stop.size+3) := by
    induction r generalizing i o with
    | zero =>
      have hi : i = n := by omega
      subst i
      have hf : cond.evalB B (loopAt σ x n o) = some false := by simpa using test n (by omega) o
      have he := Lax808846Proofs.Reasoning.Run.while_false (c := step) hf
      convert he using 1 <;> simp [cond] <;> ring
    | succ r ih =>
      have hi : i < n := by omega
      have hc : cond.evalB B (loopAt σ x i o) = some true := by simpa [hi] using test i hi.le o
      let o' := o ++ f i
      have hwrite : Lax808846Proofs.Reasoning.Run B body (loopAt σ x i o) (loopAt σ x i o') P := hbody i hi o
      have hinc : (Lax808846Proofs.Imp.Expr.add (.var x) (.lit 1)).evalB B (loopAt σ x i o') = some (i+1) := by
        apply evalB_bin (m := i) (n := 1)
        · simpa only [loopAt_counter] using evalB_var (σ := loopAt σ x i o') (x := x)
            (show (loopAt σ x i o').vars x < B by simpa using hi.trans hn)
        · exact evalB_lit hB
        · simpa using (show i+1 < B by omega)
      have hass := Lax808846Proofs.Reasoning.Run.assign (x := x) hinc
      rw [loopAt_twice] at hass
      have he := while_step hc (Lax808846Proofs.Reasoning.Run.seq hwrite hass) (ih (i+1) (by omega) o')
      convert he using 1 <;> simp [step,cond,o',List.range'_succ,List.append_assoc,Nat.mul_succ] <;> ring
  have hrun := iter n 0 (by omega) σ.out
  rw [loopAt_restore σ x h0] at hrun
  let out := σ.out ++ (List.range' 0 n).flatMap f
  have hreset := Lax808846Proofs.Reasoning.Run.assign (σ := loopAt σ x n out) (x := x) (evalB_lit (show 0 < B by omega))
  rw [loopAt_twice,loopAt_restore σ x h0] at hreset
  simpa [Emits,forWrites,cond,step,out,List.range_eq_range',Nat.add_assoc] using Lax808846Proofs.Reasoning.Run.seq hrun hreset

end BackreferenceMatching.OutputRAM
end

section
namespace BackreferenceMatching.InputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open BackreferenceMatching.OutputRAM

def prefixTest : Cond := .eq (.var "digit") (.lit 1)

def prefixStep : Com := .seq (.assign "count" (.add (.var "count") (.lit 1))) (.read "digit")

def countPrefix : Com :=
  .seq (.assign "count" (.lit 0)) (.seq (.read "digit") (.while prefixTest prefixStep))

def digit (r : ℕ) : ℕ := if r = 0 then 0 else 1

def remainder (r : ℕ) (tail : List ℕ) := (List.replicate r 1 ++ 0 :: tail).tail

theorem unary_front (r : ℕ) (tail : List ℕ) :
    List.replicate r 1 ++ 0 :: tail = digit r :: remainder r tail := by
  cases r <;> simp [digit,remainder,List.replicate_succ]

def buffered (σ : Env) (seen left : ℕ) (tail : List ℕ) : Env :=
  {(σ.setVar "count" seen).setVar "digit" (digit left) with inp := remainder left tail}

theorem countPrefix_run {B : ℕ} (σ : Env) (k : ℕ) (tail : List ℕ)
    (hB : 1 < B) (hk : k < B) (hx : σ.inp = List.replicate k 1 ++ 0 :: tail) :
    Lax808846Proofs.Reasoning.Run B countPrefix σ (buffered σ k 0 tail) (9*k+7) := by
  have loop (r j : ℕ) (hjr : j+r=k) :
      Lax808846Proofs.Reasoning.Run B (.while prefixTest prefixStep) (buffered σ j r tail) (buffered σ k 0 tail) (9*r+4) := by
    induction r generalizing j with
    | zero =>
      have heq : j = k := by omega
      subst j
      have he : prefixTest.evalB B (buffered σ k 0 tail) = some false := by
        apply evalB_condEq (m := 0) (n := 1)
        · exact evalB_var (by simp [buffered,digit]; omega)
        · exact evalB_lit hB
      exact Lax808846Proofs.Reasoning.Run.while_false he
    | succ r ih =>
      let τ := buffered σ j (r+1) tail
      have hcount : τ.vars "count" = j := by simp [τ,buffered]
      have htoken : τ.vars "digit" = 1 := by simp [τ,buffered,digit]
      have test : prefixTest.evalB B τ = some true := by
        apply evalB_condEq (m := 1) (n := 1)
        · simpa only [← htoken] using (evalB_var (σ := τ) (x := "digit") (by omega : τ.vars "digit" < B))
        · exact evalB_lit hB
      have inc : (Lax808846Proofs.Imp.Expr.add (.var "count") (.lit 1)).evalB B τ = some (j+1) := by
        apply evalB_bin (m := j) (n := 1)
        · simpa only [hcount] using (evalB_var (σ := τ) (x := "count") (by omega : τ.vars "count" < B))
        · exact evalB_lit hB
        · simpa using (show j+1 < B by omega)
      have next : (τ.setVar "count" (j+1)).inp = digit r :: remainder r tail := by
        simpa [τ,buffered,remainder,List.replicate_succ] using unary_front r tail
      have step₀ := Lax808846Proofs.Reasoning.Run.seq (Lax808846Proofs.Reasoning.Run.assign (x := "count") inc) (Lax808846Proofs.Reasoning.Run.read (x := "digit") next)
      have step : Lax808846Proofs.Reasoning.Run B prefixStep τ (buffered σ (j+1) r tail) 5 := by
        convert step₀ using 1 <;> try rfl
        simp [τ,buffered,Env.setVar]
        funext y
        by_cases hd : y = "digit" <;> by_cases hc : y = "count" <;> simp [hd,hc]
      have result := while_step test step (ih (j+1) (by omega))
      convert result using 1 <;> simp [prefixTest,Nat.mul_succ] <;> omega
  have init := Lax808846Proofs.Reasoning.Run.assign (σ := σ) (x := "count") (evalB_lit (show 0 < B by omega))
  have read := Lax808846Proofs.Reasoning.Run.read (x := "digit") (B := B) (σ := σ.setVar "count" 0) (hx.trans (unary_front k tail))
  have res := Lax808846Proofs.Reasoning.Run.seq init (Lax808846Proofs.Reasoning.Run.seq read (loop k 0 (by omega)))
  convert res using 1 <;> simp [countPrefix] <;> omega

/-- The header reader consumes the terminator and preserves the untouched input and arrays. -/
theorem countPrefix_result (σ : Env) (k : ℕ) (tail : List ℕ) :
    (buffered σ k 0 tail).vars "count" = k ∧ (buffered σ k 0 tail).inp = tail ∧
    (buffered σ k 0 tail).arrs = σ.arrs ∧ (buffered σ k 0 tail).out = σ.out := by
  simp [buffered,remainder]

end BackreferenceMatching.InputRAM
end

section
namespace BackreferenceMatching

theorem scale_fits (n : ℕ) : n+2 < 2^(logFactor n) := by
  simpa [logFactor,Nat.add_comm] using (Nat.lt_log2_self (n := n+2))

theorem polynomial_fits (c d n : ℕ) :
    c * (n+2)^d < 2^(wordBits (c+d) n) := by
  let l := logFactor n
  have hl : 1 ≤ l := by dsimp [l,logFactor]; omega
  have hbase : n+2 ≤ 2^l := (scale_fits n).le
  have hc : c < 2^(c*l+ l) := by
    exact (Nat.lt_two_pow_self (n := c)).trans_le
      (Nat.pow_le_pow_right (by decide) (by nlinarith : c ≤ c*l+l))
  have hpow := Nat.pow_le_pow_left hbase d
  calc
    c * (n+2)^d ≤ c * (2^l)^d := Nat.mul_le_mul_left c hpow
    _ < 2^(c*l+l) * (2^l)^d :=
      Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = 2^(wordBits (c+d) n) := by
      rw [← pow_mul,← pow_add]
      congr 1
      unfold wordBits
      change c*l+l+l*d = (c+d+1)*l
      ring

/-- The same uniform program fits at logarithmic word length whenever all
its intermediate values are bounded by a fixed input polynomial. -/
theorem polynomial_layout_fits (L : Lax808846Proofs.Compile.Layout) (c d : ℕ) :
    ∃ a, ∀ n B, 1 < B → B ≤ c*(n+2)^d → L.FitsWords B (wordBits a n) := by
  let k := L.temps+2+L.scalars.length+L.arrays.length+1
  refine ⟨k*c+d,?_⟩
  intro n B hB hpoly
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hsize : L.span B ≤ k*B := by
    unfold Lax808846Proofs.Compile.Layout.span
    dsimp [k]
    nlinarith [Nat.mul_le_mul_left (L.temps+2+L.scalars.length) (show 1 ≤ B by omega)]
  have hfit : k*B < 2^(wordBits (k*c+d) n) := calc
    k*B ≤ k*(c*(n+2)^d) := Nat.mul_le_mul_left _ hpoly
    _ = (k*c)*(n+2)^d := (Nat.mul_assoc ..).symm
    _ < _ := polynomial_fits .. 
  have hBmul : B ≤ k*B := by simpa using Nat.mul_le_mul_right B hk
  exact ⟨hB,hBmul.trans hfit.le,hsize.trans hfit.le⟩


end BackreferenceMatching
end

section
namespace BackreferenceMatching.Dominating.Machine

open Lax808846Proofs.Imp
open BackreferenceMatching.OutputRAM

abbrev Term := Lax808846Proofs.Imp.Expr

def emit (n : ℕ) : Com := .write (.lit n)
def literalBlock (ns : List ℕ) : Com := prints (ns.map .lit)

def guessTemplate : List Term :=
  [.lit 4,.lit 6,.var "i",.lit 5,.lit 2,.lit 0,.lit 4,.lit 5,.lit 2,.lit 0,.lit 4,.lit 2,.lit 2]

def choiceTemplate : List Term := [.lit 3,.lit 4,.lit 7,.var "i",.lit 2,.lit 1]

def emitExpression : Com :=
  .seq (forWrites "i" (.var "count") (prints guessTemplate))
    (.seq (literalBlock beforeChoice)
      (.seq (forWrites "i" (.var "count") (prints choiceTemplate)) (literalBlock afterChoice)))

/-- Emit one unary field followed by its terminator. -/
def emitField (n : Term) (terminator : ℕ) : Com :=
  .seq (forWrites "z" n (emit 0)) (emit terminator)

def emitHeader : Com := forWrites "i" (.var "count") (emitField (.var "n") 2)

def endpoint (key : String) : Term := .get key (.var "edge")

def emitEdge : Com := .seq
  (.ite (.eq (endpoint "left") (.var "vertex")) (emitField (endpoint "right") 1) .skip)
  (.ite (.eq (endpoint "right") (.var "vertex")) (emitField (endpoint "left") 1) .skip)

def emitRow : Com := .seq (emitField (.var "vertex") 1)
  (.seq (forWrites "edge" (.var "m") emitEdge) (emit 2))

def emitTable : Com := forWrites "vertex" (.var "n") emitRow

def loadOne : Com := .seq (.read "u") (.seq (.read "v")
  (.seq (.store "left" (.var "edge") (.var "u"))
    (.seq (.store "right" (.var "edge") (.var "v"))
      (.assign "edge" (.add (.var "edge") (.lit 1))))))

def loadEdges : Com := .seq (.while (.lt (.var "edge") (.var "m")) loadOne) (.assign "edge" (.lit 0))

def transform : Com := .seq BackreferenceMatching.InputRAM.countPrefix
  (.seq (.read "n") (.seq (.read "m")
    (.ite (.lt (.var "n") (.var "count")) (emit 0)
      (.seq emitExpression (.seq emitHeader (.seq loadEdges emitTable))))))

def layout : Lax808846Proofs.Compile.Layout where
  scalars := ["count","digit","n","m","i","z","edge","vertex","u","v"]
  arrays := ["left","right"]
  temps := 5

def program : BackreferenceMatching.Program := Lax808846Proofs.Compile.compileProgram layout transform

end BackreferenceMatching.Dominating.Machine
end

section
namespace BackreferenceMatching.Dominating.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open BackreferenceMatching.OutputRAM

theorem var_value {B n : ℕ} {σ : Env} {x : String} (hv : σ.vars x = n) (h : n < B) :
    (Lax808846Proofs.Imp.Expr.var x).evalB B σ = some n := by
  simpa only [hv] using evalB_var (σ := σ) (x := x) (show σ.vars x < B by rwa [hv])

theorem literalBlock_spec {B : ℕ} (ns : List ℕ) (σ : Env) (h : ∀ n ∈ ns, n < B) :
    Emits B (literalBlock ns) σ ns (2*ns.length+1) := by
  induction ns generalizing σ with
  | nil => exact emits_skip B σ
  | cons n ns ih =>
    have hfirst := emits_write (σ := σ) (evalB_lit (h n (.head _)))
    have hrest := ih {σ with out := σ.out ++ [n]} (fun v hv => h v (.tail _ hv))
    have hboth := emits_seq hfirst hrest
    convert hboth using 1 <;> simp [literalBlock,prints,Nat.mul_succ] <;> omega

theorem guessTemplate_spec {B i : ℕ} (σ : Env) (hB : 7 < B)
    (hi : i < B) (hv : σ.vars "i" = i) :
    Emits B (prints guessTemplate) σ (guessCode i) 27 := by
  change Emits B _ _ _ (printsCost guessTemplate)
  apply prints_spec
  have he := var_value hv hi
  unfold guessTemplate guessCode
  repeat first | apply List.Forall₂.cons | exact List.Forall₂.nil | exact he | exact evalB_lit (by omega)

theorem choiceTemplate_spec {B i : ℕ} (σ : Env) (hB : 7 < B)
    (hi : i < B) (hv : σ.vars "i" = i) :
    Emits B (prints choiceTemplate) σ (choiceCode i) 13 := by
  change Emits B _ _ _ (printsCost choiceTemplate)
  apply prints_spec
  have he := var_value hv hi
  unfold choiceTemplate choiceCode
  repeat first | apply List.Forall₂.cons | exact List.Forall₂.nil | exact he | exact evalB_lit (by omega)

theorem emitExpression_spec {B k : ℕ} (σ : Env) (hB : 7 < B) (hk : k < B)
    (hvar : σ.vars "count" = k) (hi : σ.vars "i" = 0) :
    Emits B emitExpression σ (exprCode (expression k)) (56*k+56) := by
  let u := (List.range k).flatMap guessCode
  let v := (List.range k).flatMap choiceCode
  have guesses : Emits B (forWrites "i" (.var "count") (prints guessTemplate)) σ u (35*k+6) := by
    apply forWrites_spec (by omega) hk hi
    · intro i _ o; exact var_value (by simpa [loopAt,Env.setVar] using hvar) hk
    · intro i h o; exact guessTemplate_spec _ hB (by omega) (loopAt_counter ..)
  let σ₁ : Env := {σ with out := σ.out ++ u}
  have pre := literalBlock_spec (B := B) beforeChoice σ₁ (by
    simp only [beforeChoice,List.mem_cons,List.not_mem_nil,or_false]
    intro a h; rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega)
  let σ₂ : Env := {σ₁ with out := σ₁.out ++ beforeChoice}
  have choices : Emits B (forWrites "i" (.var "count") (prints choiceTemplate)) σ₂ v (21*k+6) := by
    apply forWrites_spec (σ := σ₂) (P := 13) (by omega) hk (show σ₂.vars "i" = 0 from hi)
    · intro i _ o; exact var_value (by simpa [loopAt,Env.setVar,σ₂,σ₁] using hvar) hk
    · intro i h o; exact choiceTemplate_spec _ hB (by omega) (loopAt_counter ..)
  let σ₃ : Env := {σ₂ with out := σ₂.out ++ v}
  have post := literalBlock_spec (B := B) afterChoice σ₃ (by
    simp only [afterChoice,List.mem_cons,List.not_mem_nil,or_false]
    intro a h; rcases h with h | h | h | h | h | h | h | h | h | h <;> omega)
  have he := emits_seq guesses (emits_seq pre (emits_seq choices post))
  rw [expression_code]
  convert he using 1 <;> simp [emitExpression,u,v,beforeChoice,afterChoice,List.append_assoc] <;> omega

theorem emitField_spec {B n tag : ℕ} (σ : Env) (stop : Term) (hB : 1 < B)
    (hn : n < B) (ht : tag < B) (hz : σ.vars "z" = 0)
    (hstop : ∀ i ≤ n, ∀ o, stop.evalB B (loopAt σ "z" i o) = some n) :
    Emits B (emitField stop tag) σ (fieldData n tag) ((2+stop.size+7)*n+stop.size+7) := by
  let zeros := (List.range n).flatMap (fun _ => [0])
  have hz' : zeros = List.replicate n 0 := by
    simp [zeros,List.flatMap_def,List.map_const']
  have loop : Emits B (forWrites "z" stop (emit 0)) σ zeros ((2+stop.size+7)*n+stop.size+5) := by
    apply forWrites_spec hB hn hz hstop
    intro i _ o
    exact emits_write (evalB_lit (show 0 < B by omega))
  have last := emits_write (σ := {σ with out := σ.out ++ zeros}) (evalB_lit ht)
  have he := emits_seq loop last
  convert he using 1 <;> simp [emitField,emit,fieldData,hz'] <;> omega

theorem emitHeader_spec {B k n : ℕ} (σ : Env) (hB : 2 < B) (hk : k < B) (hn : n < B)
    (hc : σ.vars "count" = k) (hnv : σ.vars "n" = n)
    (hi : σ.vars "i" = 0) (hz : σ.vars "z" = 0) :
    Emits B emitHeader σ (headerData k n) ((10*n+16)*k+6) := by
  have raw := forWrites_spec (B := B) (n := k) (P := 10*n+8) (σ := σ) (x := "i")
    (stop := .var "count") (body := emitField (.var "n") 2) (f := fun _ => fieldData n 2)
    (by omega) hk hi
    (fun i _ o => var_value (by simpa [loopAt,Env.setVar] using hc) hk)
    (fun i _ o => emitField_spec _ _ (by omega) hn (by omega) (by simpa [loopAt,Env.setVar] using hz)
      (fun j _ out => var_value (by simpa [loopAt,Env.setVar] using hnv) hn))
  convert raw using 1 <;> simp [emitHeader,flatMap_constant,headerData] <;> ring

end BackreferenceMatching.Dominating.Machine
end

section
namespace BackreferenceMatching.Dominating.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open BackreferenceMatching.OutputRAM

abbrev Exec := Lax808846Proofs.Reasoning.Run

def pairCode (e : ℕ × ℕ) : List ℕ := [e.1,e.2]

def KeepsScalars (s t : Env) : Prop :=
  ∀ x, x ≠ "u" → x ≠ "v" → x ≠ "edge" → t.vars x = s.vars x

private def afterRead (σ : Env) (x : String) (v : ℕ) (tail : List ℕ) : Env :=
  {σ.setVar x v with inp := tail}

private theorem value_at {B n : ℕ} {s : Env} {x : String} (h : s.vars x = n) (hn : n < B) :
    (Lax808846Proofs.Imp.Expr.var x).evalB B s = some n := by
  simpa only [h] using evalB_var (σ := s) (x := x) (show s.vars x < B by rwa [h])

/-- Reading the edge list fills two columns in the given order and leaves the
suffix of the original sequential input untouched. -/
theorem loadEdges_spec (B : ℕ) (es : List (ℕ × ℕ)) (tail : List ℕ) (s : Env)
    (hB : 1 < B) (hmB : es.length < B)
    (hbits : ∀ e ∈ es, e.1 < B ∧ e.2 < B)
    (hi : s.vars "edge" = 0) (hm : s.vars "m" = es.length)
    (hin : s.inp = es.flatMap pairCode ++ tail)
    (hl : s.arrs "left" = List.replicate es.length 0)
    (hr : s.arrs "right" = List.replicate es.length 0) :
    ∃ t, Exec B loadEdges s t (16*es.length+6) ∧
      t.vars "edge" = 0 ∧ KeepsScalars s t ∧ t.inp = tail ∧ t.out = s.out ∧
      t.arrs "left" = es.map Prod.fst ∧ t.arrs "right" = es.map Prod.snd := by
  let cond := Cond.lt (.var "edge") (.var "m")
  have loop (rest pre : List (ℕ × ℕ)) (τ : Env) (hcat : pre ++ rest = es)
      (hidx : τ.vars "edge" = pre.length) (hmax : τ.vars "m" = es.length)
      (htape : τ.inp = rest.flatMap pairCode ++ tail)
      (hleft : τ.arrs "left" = pre.map Prod.fst ++ List.replicate rest.length 0)
      (hright : τ.arrs "right" = pre.map Prod.snd ++ List.replicate rest.length 0) :
      ∃ t, Exec B (.while cond loadOne) τ t (16*rest.length+4) ∧
        KeepsScalars τ t ∧ t.inp = tail ∧ t.out = τ.out ∧
        t.arrs "left" = es.map Prod.fst ∧ t.arrs "right" = es.map Prod.snd := by
    induction rest generalizing pre τ with
    | nil =>
      have eqpre : pre = es := by simpa using hcat
      subst pre
      have hc : cond.evalB B τ = some false := by
        simpa [cond] using evalB_condLt (value_at hidx hmB) (value_at hmax hmB)
      exact ⟨τ,Lax808846Proofs.Reasoning.Run.while_false hc,fun _ _ _ _ => rfl,
        by simpa using htape,rfl,by simpa using hleft,by simpa using hright⟩
    | cons e rest ih =>
      have hlen : pre.length + (rest.length+1) = es.length := by
        simpa using congrArg List.length hcat
      have hp : pre.length < es.length := by omega
      have hv := hbits e (hcat ▸ (show e ∈ pre ++ e :: rest by simp))
      have hc : cond.evalB B τ = some true := by
        simpa [cond,hp] using evalB_condLt (value_at hidx (hp.trans hmB)) (value_at hmax hmB)
      let remaining := rest.flatMap pairCode ++ tail
      let u := afterRead τ "u" e.1 (e.2 :: remaining)
      let v := afterRead u "v" e.2 remaining
      let l := v.setArr "left" pre.length e.1
      let r := l.setArr "right" pre.length e.2
      let next := r.setVar "edge" (pre.length+1)
      have ru : Exec B (.read "u") τ u 1 := Lax808846Proofs.Reasoning.Run.read (by simpa [pairCode,remaining] using htape)
      have rv : Exec B (.read "v") u v 1 := Lax808846Proofs.Reasoning.Run.read rfl
      have rl : Exec B (.store "left" (.var "edge") (.var "u")) v l 3 := by
        apply Lax808846Proofs.Reasoning.Run.store (idx := pre.length) (v := e.1)
        · apply value_at _ (hp.trans hmB); simpa [v,u,afterRead,Env.setVar] using hidx
        · apply value_at _ hv.1; simp [v,u,afterRead,Env.setVar]
        · simpa [v,u,afterRead,hleft] using (show pre.length < pre.length+(rest.length+1) by omega)
      have rr : Exec B (.store "right" (.var "edge") (.var "v")) l r 3 := by
        apply Lax808846Proofs.Reasoning.Run.store (idx := pre.length) (v := e.2)
        · apply value_at _ (hp.trans hmB); simpa [l,v,u,afterRead,Env.setVar] using hidx
        · apply value_at _ hv.2; simp [l,v,u,afterRead,Env.setVar]
        · simpa [l,v,u,afterRead,Env.setArr,hright] using (show pre.length < pre.length+(rest.length+1) by omega)
      have rinc : Exec B (.assign "edge" (.add (.var "edge") (.lit 1))) r next 4 := by
        apply Lax808846Proofs.Reasoning.Run.assign
        apply evalB_bin (m := pre.length) (n := 1)
        · apply value_at _ (hp.trans hmB); simpa [r,l,v,u,afterRead,Env.setVar] using hidx
        · exact evalB_lit hB
        · simpa using (show pre.length+1 < B by omega)
      have rb : Exec B loadOne τ next 12 :=
        ru.seq (rv.seq (rl.seq (rr.seq rinc)))
      have hpre : (pre ++ [e]) ++ rest = es := by simpa [List.append_assoc] using hcat
      have unchanged : KeepsScalars τ next := by
        intro x hu hv he
        simp [next,r,l,v,u,afterRead,Env.setVar,hu,hv,he]
      have colL : next.arrs "left" =
          (pre ++ [e]).map Prod.fst ++ List.replicate rest.length 0 := by
        simp [next,r,l,v,u,afterRead,Env.setArr,hleft,List.replicate_succ,
          List.append_assoc]
      have colR : next.arrs "right" =
          (pre ++ [e]).map Prod.snd ++ List.replicate rest.length 0 := by
        simp [next,r,l,v,u,afterRead,Env.setArr,hright,List.replicate_succ,
          List.append_assoc]
      obtain ⟨t,rt,hs,ht,ho,hl',hr'⟩ := ih (pre ++ [e]) next hpre
        (by simp [next,Env.setVar]) ((unchanged "m" (by decide) (by decide) (by decide)).trans hmax)
        rfl colL colR
      have run := while_step hc rb rt
      exact ⟨t,by convert run using 1 <;> simp [cond,Nat.mul_succ] <;> omega,
        fun x hu hv he => (hs x hu hv he).trans (unchanged x hu hv he),ht,ho,hl',hr'⟩
  obtain ⟨t,rt,hkeep,ht,ho,hL,hR⟩ := loop es [] s (by simp) hi hm hin (by simpa using hl) (by simpa using hr)
  let z := t.setVar "edge" 0
  have reset : Exec B (.assign "edge" (.lit 0)) t z 2 :=
    Lax808846Proofs.Reasoning.Run.assign (evalB_lit (by omega))
  refine ⟨z,?_,by simp [z,Env.setVar],?_,ht,ho,hL,hR⟩
  · convert rt.seq reset using 1 <;> simp [loadEdges,cond] <;> omega
  · intro x hu hv hx
    simpa [z,Env.setVar,hx] using hkeep x hu hv hx

end BackreferenceMatching.Dominating.Machine
end

section
namespace BackreferenceMatching.Dominating.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open BackreferenceMatching.OutputRAM

private theorem indexed_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    (List.range xs.length).flatMap (fun i => xs[i]?.elim [] f) = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simpa [Function.comp_def] using congrArg (List.append (f x)) ih

private theorem finite_flatMap {n : ℕ} (f : Fin n → List ℕ) :
    (List.range n).flatMap (fun i => if h : i<n then f ⟨i,h⟩ else []) = (List.finRange n).flatMap f := by
  have eq (i : ℕ) : (if h : i<n then f ⟨i,h⟩ else []) = (List.finRange n)[i]?.elim [] f := by
    by_cases hi : i < n
    · have hlen : i < (List.finRange n).length := by simpa using hi
      rw [dif_pos hi,List.getElem?_eq_getElem hlen]
      simp
    · have hlen : (List.finRange n).length ≤ i := by simpa using Nat.le_of_not_gt hi
      rw [dif_neg hi,List.getElem?_eq_none hlen]
      rfl
  simp_rw [eq]
  simpa using indexed_flatMap (List.finRange n) f

private def side (test payload : String) : Com :=
  .ite (.eq (endpoint test) (.var "vertex")) (emitField (endpoint payload) 1) .skip

private theorem side_spec (B bound p u v : ℕ) (σ : Env) (test payload : String)
    (hB : 1 < B) (hbound : bound < B) (hu : u ≤ bound) (hv : v < B)
    (hpos : σ.vars "vertex" = v) (hz : σ.vars "z" = 0)
    (hread : (endpoint test).evalB B σ = some p)
    (hval : ∀ i ≤ u, ∀ o, (endpoint payload).evalB B (loopAt σ "z" i o) = some u) :
    Emits B (side test payload) σ (if p = v then fieldData u 1 else []) (11*bound+14) := by
  have hc := evalB_condEq hread (var_value hpos hv)
  by_cases he : p = v
  · rw [if_pos he]
    have field := emitField_spec σ (endpoint payload) hB (hu.trans_lt hbound) hB hz hval
    have res := Lax808846Proofs.Reasoning.Run.ite_true (b := .eq (endpoint test) (.var "vertex")) (d := .skip) (by simpa [he] using hc) field
    apply res.mono
    simp [endpoint]
    omega
  · rw [if_neg he]
    have hb : (p == v) = false := beq_eq_false_iff_ne.mpr he
    have res := Lax808846Proofs.Reasoning.Run.ite_false (b := .eq (endpoint test) (.var "vertex")) (c := emitField (endpoint payload) 1)
      (by simpa only [hb] using hc) (emits_skip B σ)
    apply res.mono
    simp [endpoint]

private theorem lookup_col {B : ℕ} {g : InputGraph} (j : Fin g.edges.length) (σ : Env)
    (name : String) (col : Fin g.vertices × Fin g.vertices → Fin g.vertices)
    (hi : σ.vars "edge" = j.val) (hm : g.edges.length < B) (hn : g.vertices < B)
    (hcol : σ.arrs name = g.edges.map (fun e => (col e).val)) :
    (endpoint name).evalB B σ = some (col g.edges[j.val]).val := by
  apply evalB_get (var_value hi (j.isLt.trans hm)) _ ((col _).isLt.trans hn)
  simp [hcol,j.isLt]

theorem emitEdge_spec {B : ℕ} (σ : Env) (g : InputGraph) (v : Fin g.vertices) (j : Fin g.edges.length)
    (hB : 1 < B) (hn : g.vertices < B) (hm : g.edges.length < B)
    (hv : σ.vars "vertex" = v.val) (hj : σ.vars "edge" = j.val) (hz : σ.vars "z" = 0)
    (hL : σ.arrs "left" = g.edges.map (fun e => e.1.val))
    (hR : σ.arrs "right" = g.edges.map (fun e => e.2.val)) :
    Emits B emitEdge σ (edgeData v g.edges[j.val]) (22*g.vertices+28) := by
  let e := g.edges[j.val]
  let l := if e.1.val=v.val then fieldData e.2.val 1 else []
  let r := if e.2.val=v.val then fieldData e.1.val 1 else []
  have lhs : Emits B (side "left" "right") σ l (11*g.vertices+14) := by
    apply side_spec B g.vertices e.1.val e.2.val v.val _ _ _ hB hn e.2.isLt.le (v.isLt.trans hn) hv hz
    · exact lookup_col j σ "left" Prod.fst hj hm hn hL
    · intro i _ o
      exact lookup_col j _ "right" Prod.snd (by simpa [loopAt,Env.setVar] using hj) hm hn hR
  let σ' : Env := {σ with out := σ.out ++ l}
  have rhs : Emits B (side "right" "left") σ' r (11*g.vertices+14) := by
    apply side_spec B g.vertices e.2.val e.1.val v.val σ' "right" "left" hB hn e.1.isLt.le (v.isLt.trans hn) hv hz
    · exact lookup_col j σ' "right" Prod.snd hj hm hn hR
    · intro i _ o
      exact lookup_col j _ "left" Prod.fst (by simpa [loopAt,Env.setVar,σ'] using hj) hm hn hL
  have res := emits_seq lhs rhs
  have hw : edgeData v g.edges[j.val] = l ++ r := by simp [edgeData,l,r,e,Fin.val_inj]
  rw [hw]
  exact res.mono (by omega)

theorem emitRow_spec {B : ℕ} (g : InputGraph) (v : Fin g.vertices) (σ : Env)
    (hB : 2 < B) (hn : g.vertices < B) (hm : g.edges.length < B)
    (hv : σ.vars "vertex" = v.val) (hmv : σ.vars "m" = g.edges.length)
    (hz : σ.vars "z" = 0) (hj : σ.vars "edge" = 0)
    (hL : σ.arrs "left" = g.edges.map (fun e => e.1.val))
    (hR : σ.arrs "right" = g.edges.map (fun e => e.2.val)) :
    Emits B emitRow σ (rowData g v) (10*g.vertices+16+(22*g.vertices+36)*g.edges.length) := by
  have self := emitField_spec σ (.var "vertex") (show 1 < B by omega) (v.isLt.trans hn)
    (show 1 < B by omega) hz (fun i _ o => var_value (by simpa [loopAt,Env.setVar] using hv) (v.isLt.trans hn))
  let σ' : Env := {σ with out := σ.out ++ fieldData v.val 1}
  let f (i : ℕ) := g.edges[i]?.elim [] (edgeData v)
  have edges := forWrites_spec (P := 22*g.vertices+28) (σ := σ') (x := "edge")
    (stop := .var "m") (body := emitEdge) (f := f) (by omega) hm hj
    (fun i _ o => var_value (by simpa [loopAt,Env.setVar,σ'] using hmv) hm)
    (fun i hi o => by
      have he := emitEdge_spec (loopAt σ' "edge" i o) g v ⟨i,hi⟩ (by omega) hn hm
        (by simpa [loopAt,Env.setVar,σ'] using hv) (loopAt_counter ..)
        (by simpa [loopAt,Env.setVar,σ'] using hz) hL hR
      simpa [f,hi] using he)
  let σ'' : Env := {σ' with out := σ'.out ++ (List.range g.edges.length).flatMap f}
  have mark := emits_write (σ := σ'') (evalB_lit (n := 2) hB)
  have full := emits_seq self (emits_seq edges mark)
  have eq : (List.range g.edges.length).flatMap f = g.edges.flatMap (edgeData v) :=
    indexed_flatMap .. 
  change Emits B _ _ (fieldData v.val 1 ++ g.edges.flatMap (edgeData v) ++ [2]) _
  rw [← eq,List.append_assoc]
  apply full.mono
  simp
  have hu := v.isLt
  nlinarith

theorem emitTable_spec {B : ℕ} (g : InputGraph) (σ : Env)
    (hB : 2 < B) (hn : g.vertices < B) (hm : g.edges.length < B)
    (hnv : σ.vars "n" = g.vertices) (hmv : σ.vars "m" = g.edges.length)
    (hz : σ.vars "z" = 0) (hj : σ.vars "edge" = 0) (hv : σ.vars "vertex" = 0)
    (hL : σ.arrs "left" = g.edges.map (fun e => e.1.val))
    (hR : σ.arrs "right" = g.edges.map (fun e => e.2.val)) :
    Emits B emitTable σ (tableData g)
      ((10*g.vertices+24+(22*g.vertices+36)*g.edges.length)*g.vertices+6) := by
  let f (i : ℕ) := if h : i<g.vertices then rowData g ⟨i,h⟩ else []
  have res := forWrites_spec (σ := σ) (x := "vertex") (stop := .var "n") (body := emitRow)
    (P := 10*g.vertices+16+(22*g.vertices+36)*g.edges.length) (f := f) (by omega) hn hv
    (fun i _ o => var_value (by simpa [loopAt,Env.setVar] using hnv) hn)
    (fun i hi o => by
      have he := emitRow_spec g ⟨i,hi⟩ (loopAt σ "vertex" i o) hB hn hm
        (loopAt_counter ..) (by simpa [loopAt,Env.setVar] using hmv)
        (by simpa [loopAt,Env.setVar] using hz) (by simpa [loopAt,Env.setVar] using hj) hL hR
      simpa [f,hi] using he)
  have eq : (List.range g.vertices).flatMap f = tableData g := finite_flatMap _
  rw [eq] at res
  exact res.mono (by simp only [size_var]; apply le_of_eq; ring)

end BackreferenceMatching.Dominating.Machine
end

section
namespace BackreferenceMatching.Dominating.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax808846Proofs.Compile
open BackreferenceMatching.InputRAM BackreferenceMatching.OutputRAM

def pairs (g : InputGraph) : List (ℕ × ℕ) := g.edges.map (fun e => (e.1.val,e.2.val))

theorem input_fields (g : InputGraph) (k : ℕ) :
    dominatingInput k g = List.replicate k 1 ++
      0 :: g.vertices :: g.edges.length :: ((pairs g).flatMap pairCode ++ List.range g.vertices) := by
  simp [dominatingInput,InputGraph.code,pairs,pairCode,List.flatMap_map,Function.comp_def,List.append_assoc]

theorem input_length (g : InputGraph) (k : ℕ) :
    (dominatingInput k g).length = k+3+2*g.edges.length+g.vertices := by
  have len (es : List (ℕ × ℕ)) : (es.flatMap pairCode).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [pairCode,ih,Nat.mul_succ]
  rw [input_fields]
  simp [len,pairs]
  omega

private theorem pair_bound {g : InputGraph} {e : ℕ × ℕ} (h : e ∈ pairs g) :
    e.1 < g.vertices ∧ e.2 < g.vertices := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
  exact ⟨u.isLt,v.isLt⟩

theorem input_fits (g : InputGraph) (k : ℕ) (v : ℕ) (h : v ∈ dominatingInput k g) :
    v < (dominatingInput k g).length+16 := by
  rw [input_fields] at h
  rw [input_length]
  rcases List.mem_append.mp h with hp | ht
  · obtain rfl := List.eq_of_mem_replicate hp; omega
  rcases List.mem_cons.mp ht with rfl | ht
  · omega
  rcases List.mem_cons.mp ht with rfl | ht
  · omega
  rcases List.mem_cons.mp ht with rfl | ht
  · omega
  rcases List.mem_append.mp ht with he | hn
  · obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp he
    obtain ⟨hl,hr⟩ := pair_bound he
    simp only [pairCode,List.mem_cons,List.not_mem_nil,or_false] at hv
    omega
  · have := List.mem_range.mp hn; omega

theorem layout_ok : Lax808846Proofs.Compile.Com.Ok layout transform := by
  simp [layout,transform,countPrefix,prefixTest,prefixStep,emitExpression,emitHeader,emitTable,
    emitRow,emitEdge,emitField,endpoint,emit,forWrites,literalBlock,prints,guessTemplate,choiceTemplate,
    beforeChoice,afterChoice,loadEdges,loadOne,Lax808846Proofs.Compile.Com.Ok,
    Lax808846Proofs.Compile.Cond.Ok,Lax808846Proofs.Compile.condExpr,Lax808846Proofs.Compile.Expr.Ok]

private def boundCost (k n m : ℕ) :=
  let ex := 56*k+56
  let head := (10*n+16)*k+6
  let load := 16*m+6
  let table := (10*n+24+(22*n+36)*m)*n+6
  9*k+7+(1+(1+(4+(ex+(head+(load+table))))))

private theorem cost_le {k n m N : ℕ} (hk : k ≤ N) (hn : n ≤ N) (hm : m ≤ N) :
    boundCost k n m ≤ 250*(N+1)^3 := by
  calc
    boundCost k n m ≤ boundCost N N N := by dsimp only [boundCost]; gcongr
    _ ≤ _ := by dsimp only [boundCost]; nlinarith [Nat.zero_le (N^2),Nat.zero_le (N^3)]

/-- The bounded high-level execution is transferred by the verified compiler below. -/
theorem transform_runs (k : ℕ) (g : InputGraph) :
    let input := dominatingInput k g
    ∃ final, Exec (input.length+16) transform
      (initEnv (fun _ => g.edges.length) input) final (250*(input.length+1)^3) ∧
      final.out = regexInput (reduction k g).1 (reduction k g).2 := by
  intro input
  let n := g.vertices
  let m := g.edges.length
  let B := input.length+16
  let tail := (pairs g).flatMap pairCode ++ List.range n
  let s₀ := initEnv (fun _ => m) input
  let s₁ := buffered s₀ k 0 (n :: m :: tail)
  let s₂ : Env := {s₁.setVar "n" n with inp := m :: tail}
  let s₃ : Env := {s₂.setVar "m" m with inp := tail}
  have hlen : input.length = k+3+2*m+n := input_length g k
  have hB : 7 < B := by dsimp [B]; omega
  have hn : n < B := by dsimp [B]; omega
  have hm : m < B := by dsimp [B]; omega
  have hk : k < B := by dsimp [B]; omega
  have header : Exec B countPrefix s₀ s₁ (9*k+7) :=
    countPrefix_run s₀ k _ (by omega) hk (input_fields g k)
  have rn : Exec B (.read "n") s₁ s₂ 1 := Lax808846Proofs.Reasoning.Run.read rfl
  have rm : Exec B (.read "m") s₂ s₃ 1 := Lax808846Proofs.Reasoning.Run.read rfl
  have hc : s₃.vars "count" = k := by simp [s₃,s₂,s₁,buffered,Env.setVar]
  have hnv : s₃.vars "n" = n := by simp [s₃,s₂,Env.setVar]
  have hmv : s₃.vars "m" = m := by simp [s₃,Env.setVar]
  have hz : s₃.vars "z" = 0 := by simp [s₃,s₂,s₁,s₀,buffered,Env.setVar,initEnv]
  have hi : s₃.vars "i" = 0 := by simp [s₃,s₂,s₁,s₀,buffered,Env.setVar,initEnv]
  have hj : s₃.vars "edge" = 0 := by simp [s₃,s₂,s₁,s₀,buffered,Env.setVar,initEnv]
  have hvertex : s₃.vars "vertex" = 0 := by simp [s₃,s₂,s₁,s₀,buffered,Env.setVar,initEnv]
  have test := evalB_condLt (var_value hnv hn) (var_value hc hk)
  by_cases tooMany : n < k
  · have bit := emits_write (σ := s₃) (evalB_lit (show 0 < B by omega))
    have stop := Lax808846Proofs.Reasoning.Run.ite_true (b := .lt (.var "n") (.var "count"))
      (d := .seq emitExpression (.seq emitHeader (.seq loadEdges emitTable))) (by simpa [tooMany] using test) bit
    have res := header.seq (rn.seq (rm.seq stop))
    refine ⟨_,res.mono ?_,?_⟩
    · simp
      have hN : k ≤ input.length := by omega
      nlinarith [Nat.zero_le (input.length^2),Nat.zero_le (input.length^3)]
    · simp [reduction,show ¬k ≤ g.vertices by omega,regexInput,exprCode,exprCodeWith,wordCode,s₃,s₂,s₁,s₀,initEnv,buffered]
  · have good : k ≤ g.vertices := by omega
    let s₄ : Env := {s₃ with out := s₃.out ++ exprCode (expression k)}
    let s₅ : Env := {s₄ with out := s₄.out ++ headerData k n}
    have ex := emitExpression_spec s₃ hB hk hc hi
    have head := emitHeader_spec s₄ (by omega) hk hn hc hnv hi hz
    have lp : (pairs g).length=m := by simp [pairs,m]
    obtain ⟨s₆,load,h0,keep,tape,out,hl,hr⟩ := loadEdges_spec B (pairs g) (List.range n) s₅
      (by omega) (by omega) (fun e he => ⟨(pair_bound he).1.trans hn,(pair_bound he).2.trans hn⟩)
      hj (hmv.trans lp.symm) rfl (by simp [s₅,s₄,s₃,s₂,s₁,s₀,buffered,initEnv,lp])
      (by simp [s₅,s₄,s₃,s₂,s₁,s₀,buffered,initEnv,lp])
    have rows := emitTable_spec g s₆ (by omega) hn hm
      ((keep "n" (by decide) (by decide) (by decide)).trans hnv)
      ((keep "m" (by decide) (by decide) (by decide)).trans hmv)
      ((keep "z" (by decide) (by decide) (by decide)).trans hz) h0
      ((keep "vertex" (by decide) (by decide) (by decide)).trans hvertex)
      (by simpa [pairs,List.map_map,Function.comp_def] using hl)
      (by simpa [pairs,List.map_map,Function.comp_def] using hr)
    have positive := Lax808846Proofs.Reasoning.Run.ite_false (b := .lt (.var "n") (.var "count")) (c := emit 0) (by simpa [tooMany] using test)
      (ex.seq (head.seq (load.seq rows)))
    have res := header.seq (rn.seq (rm.seq positive))
    refine ⟨_,res.mono ?_,?_⟩
    · rw [lp]
      exact cost_le (by omega) (by omega) (by omega)
    · rw [regex_input_data good]
      change s₆.out ++ _ = _
      rw [out]
      simp [s₅,s₄,s₃,s₂,s₁,s₀,buffered,initEnv,n,List.append_assoc]

theorem reduction_native : ∃ a C, ∀ k g, let input := dominatingInput k g
    ∃ t, Lax808846.Ram.RunsTo (wordBits a (input.length+3+8)) program input
      (regexInput (reduction k g).1 (reduction k g).2) t ∧ t ≤ C*(input.length+1)^3 := by
  obtain ⟨a,ha⟩ := polynomial_layout_fits layout 2 1
  refine ⟨a,250*layout.const+1,?_⟩
  intro k g input
  obtain ⟨final,⟨j,hj,he⟩,hout⟩ := transform_runs k g
  have hfit := ha (input.length+3+8) (input.length+16) (by omega) (by simp; omega)
  obtain ⟨t,ht,h⟩ := Lax808846Proofs.Simulation.compileProgram_runsTo hfit layout_ok (input_fits g k) he
  refine ⟨t,hout ▸ h,?_⟩
  have hpos : 0 < (input.length+1)^3 := by positivity
  change j ≤ 250*(input.length+1)^3 at hj
  calc
    t ≤ layout.const*j+1 := ht
    _ ≤ layout.const*(250*(input.length+1)^3)+1 := by gcongr
    _ ≤ _ := by rw [Nat.add_mul,Nat.one_mul]; nlinarith

end BackreferenceMatching.Dominating.Machine

namespace BackreferenceMatching

theorem theorem_3 : DominatingSetReduction := by
  obtain ⟨a,C,h⟩ := Dominating.Machine.reduction_native
  refine ⟨3,Dominating.Machine.program,a,3,fun k => C+13*k+16,?_,?_⟩
  · exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const C)
      (Primrec.nat_mul.comp (Primrec.const 13) Primrec.id)) (Primrec.const 16)).to_comp
  · intro k g input
    obtain ⟨t,hr,ht⟩ := h k g
    refine ⟨(Dominating.reduction k g).1,(Dominating.reduction k g).2,t,hr,?_,?_,
      Dominating.reduction_iff k g⟩
    · exact ht.trans (Nat.mul_le_mul_right _ (show C ≤ C+13*k+16 by omega))
    · change (Dominating.reduction k g).1.size ≤ C+13*k+16
      have hs := Dominating.parameter_size k g
      omega

end BackreferenceMatching
end

theorem solution : BackreferenceMatching.DominatingSetReduction := BackreferenceMatching.theorem_3
