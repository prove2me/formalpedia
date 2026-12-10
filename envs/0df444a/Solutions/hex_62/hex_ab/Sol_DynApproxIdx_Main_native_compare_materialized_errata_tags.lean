-- Prove2me | solution 1 for DynApproxIdx.Main.native_compare_materialized_errata_tags
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:42:56.083484+00:00
-- url     : https://prove2.me/submissions/55b4a4b6-502b-4460-a3d9-909d97827cb8

import Definitions.hex_58.hex_5e.Def_DynApproxIdx_Main_NativeNumericTagOrder

open DynApproxIdx.Main DynApproxIdx.Main.NativeNumericTagOrder DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeMergeCatalog (Model Oracle)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩


private theorem tagRead {m : Model} {base count : ℕ} {tag : ℕ→ℕ} (input : Input m base count tag)
    (s : NatState) (iv : m.valid s) (r p id : ℕ) (sm : r < 64) (baseReg : s.mem 6=m.g)
    (atReg : s.mem r=p) (lo : 128 ≤ p) (pf : p < m.R) (actual : s.mem p=id) (idf : id < m.R) :
    val m.R s (readTag r) (tag (id%count)) := by
  obtain ⟨atBase,atCount,whereTag⟩:=input.layout s iv
  obtain ⟨low,room⟩:=input.scratch
  have nfit : count < m.R := by have := input.region;omega
  have bfit : base < m.R := by have := input.region;omega
  have b:=stored (R:=m.R) s 30 base baseReg low (by omega) atBase bfit
  have n:=stored (R:=m.R) s 25 count baseReg low (by omega) atCount nfit
  have word : val m.R s (.load (reg r)) id := by
    refine ⟨?_,(regVal s r p sm atReg pf).2,?_,?_⟩
    · change s.mem (s.mem r)=id
      rw [atReg,actual]
    · change Outside 64 (s.mem r)
      rw [atReg]
      exact Or.inr lo
    · change s.mem (s.mem r) < m.R
      rw [atReg,actual]
      exact idf
  have jlim := Nat.mod_lt id input.nonempty
  have ⟨storedTag,tagFit⟩:=whereTag (id%count) jlim
  have loc : val m.R s (value 30+(Expr.load (reg r)%value 25)) (base+id%count) := by
    refine ⟨?_,b.2,word.2,n.2⟩
    change (value 30).eval s.mem+(Expr.load (reg r)).eval s.mem%(value 25).eval s.mem=base+id%count
    rw [b.1,word.1,n.1]
  refine ⟨?_,loc.2,?_,?_⟩
  · change s.mem ((value 30+(Expr.load (reg r)%value 25)).eval s.mem)=tag (id%count)
    rw [loc.1,storedTag]
  · rw [loc.1]
    exact Or.inr (by have := input.low;omega)
  · rw [loc.1,storedTag]
    exact tagFit

private theorem singleton (a b : ℕ) : [a] ≤ [b] ↔ a ≤ b := by
  rw [le_iff_lt_or_eq, List.cons_lt_cons_iff,List.cons.injEq, le_iff_lt_or_eq]
  simp

theorem solution : NativeNumericTagOrder.Spec := by
  intro m base count tag input
  constructor
  · intro s l r x y iv g lo ro ll lf rl rf sx sy xf yf
    have left := tagRead input s iv 60 l x (by decide) g lo ll lf sx xf
    have right := tagRead input s iv 61 r y (by decide) g ro rl rf sy yf
    let a:=tag (x%count)
    let b:=tag (y%count)
    have order : m.key x ≤ m.key y ↔ a ≤ b := by rw [input.key,input.key,singleton]
    have big : 1 < m.R := by have := input.region;have := input.low;omega
    by_cases cond : b < a
    · let d:=s.put 22 0
      have call : BEval m.R program s 2 d := .yes ⟨right.2,left.2⟩
        (by rw [right.1,left.1];exact cond) (.set (by change 0 < m.R;omega))
      refine ⟨2,d,input.work,input.code.symm ▸ call,input.stable s 0 iv,?_,rfl,rfl,?_⟩
      · rw [if_neg (fun h=>by have := order.mp h;omega)]
        simp [d,NatState.put]
      · intro j kept
        have away : j≠22 := fun eq=>input.protectedKeys (eq ▸ kept)
        exact Function.update_of_ne away _ _
    · let d:=s.put 22 1
      have call : BEval m.R program s 2 d := .no ⟨right.2,left.2⟩
        (by rw [right.1,left.1];omega) (.set (by change 1 < m.R;exact big))
      refine ⟨2,d,input.work,input.code.symm ▸ call,input.stable s 1 iv,?_,rfl,rfl,?_⟩
      · rw [if_pos (order.mpr (by omega))]
        simp [d,NatState.put]
      · intro j kept
        have away : j≠22 := fun eq=>input.protectedKeys (eq ▸ kept)
        exact Function.update_of_ne away _ _
  · rw [input.code]
    dsimp [program,readTag,value,slot,Cmd.room,Expr.need]
    decide
