-- Prove2me | solution 1 for PPSLattice.uniform_hardwired_compiler
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:59:48.526198+00:00
-- url     : https://prove2.me/submissions/c0bce5e8-2db9-4ee9-8211-9879228a11e4

import Theorems.hex_f4.hex_82.Thm_PPSLattice_uniformNand_code_adapter
import Theorems.hex_5d.hex_61.Thm_PPADSIS_SubexpSIS_Compile_uniform_circuits

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice

private abbrev SourceCircuit := PPADSIS.SubexpSIS.Circuit

private def clockPair (fixed live output : Str → Str) (w : Str) : List Unit × List Unit :=
  ((fixed w).map (fun _ => ()) ++ (live w).map (fun _ => ()), (output w).map (fun _ => ()))

private theorem poly_clockPair (fixed live output : Str → Str)
    (hp : Poly fixed) (hl : Poly live) (ho : Poly output) : Poly (clockPair fixed live output) := by
  have hclock : Poly (fun w : Str => w.map (fun _ => ())) := by fun_prop
  have l : Poly (fun w => (fixed w).map (fun _ => ())) := Poly.comp hclock hp
  have r : Poly (fun w => (live w).map (fun _ => ())) := Poly.comp hclock hl
  have o : Poly (fun w => (output w).map (fun _ => ())) := Poly.comp hclock ho
  exact Poly.pair (Poly.comp Poly.list_append (Poly.pair l r)) o

/-- Turn a uniform source compiler into a uniform NAND compiler with a polynomial-time chosen
physical prefix. Live and output lengths are supplied by explicit polynomial-time clock maps. -/
theorem uniform_hardwired_compiler_of_source (F fixed live output : Str → Str)
    (hp : Poly fixed) (hl : Poly live) (ho : Poly output)
    (hSource : ∃ C : ℕ → ℕ → SourceCircuit,
      Poly (fun u : List Unit × List Unit => (C u.1.length u.2.length).enc) ∧
      ∃ c : ℕ, ∀ n m : ℕ, (C n m).WF ∧ (C n m).nIn = n ∧ (C n m).outs.length = m ∧
        (C n m).size ≤ (n + m + 2) ^ c ∧
        ∀ x : Str, x.length = n → (F x).length = m → (C n m).eval x = F x) :
    ∃ K : Str → RestrictedDec.Circuit, PolyTimeComputable (fun w => (K w).code) ∧
      ∃ c : ℕ, ∀ w : Str,
        (K w).gates.length ≤ ((fixed w).length + (live w).length + (output w).length + 2) ^ c ∧
        ∀ b : Str, b.length = (live w).length → (F (fixed w ++ b)).length = (output w).length →
          (K w).eval b = F (fixed w ++ b) := by
  obtain ⟨C, hgen, c, hC⟩ := hSource
  obtain ⟨adapt, hardwire, ⟨adapter⟩, hAdapt⟩ := uniformNand_code_adapter
  let select := fun w : Str => C ((fixed w).length + (live w).length) (output w).length
  let K := fun w : Str => hardwire (fixed w) (live w).length (select w)
  have hSelect : Poly (fun w : Str => (select w).enc) := by
    have h := Poly.comp hgen (poly_clockPair fixed live output hp hl ho)
    refine ⟨h.program.congr _ ?_⟩
    intro w
    simp [clockPair, select]
  have hW (w : Str) := hC ((fixed w).length + (live w).length) (output w).length
  have hAdapt' (w : Str) := hAdapt (fixed w) (live w) (select w) (hW w).1 (hW w).2.1
  have program : PolyTimeComputable (fun w => (K w).code) := by
    let args := (Poly.pair hp (Poly.pair hl hSelect)).program
    let M := (BooleanLists.packProgram.comp args).comp adapter
    exact ⟨(M.congr _ (fun w => (hAdapt' w).1)).stock⟩
  refine ⟨K, program, c + 3, ?_⟩
  intro w
  let base := (fixed w).length + (live w).length + (output w).length + 2
  have hbase : 2 ≤ base := by dsimp [base]; omega
  have hPow : 1 ≤ base ^ c := Nat.one_le_pow c base (by omega)
  have gBound : (select w).gates.length ≤ base ^ c :=
    (Nat.le_add_left _ _).trans (hW w).2.2.2.1
  constructor
  · change (K w).gates.length ≤ base ^ (c + 3)
    rw [(hAdapt' w).2.1]
    rw [Nat.pow_add]
    have hp8 : 8 ≤ base ^ 3 := Nat.pow_le_pow_left hbase 3
    exact (by omega : 2 + 3 * (select w).gates.length ≤ base ^ c * 8).trans
      (Nat.mul_le_mul_left _ hp8)
  · intro b hb hOut
    rw [(hAdapt' w).2.2 b hb]
    exact (hW w).2.2.2.2 _ (by simp [hb]) hOut

theorem _root_.solution (F fixed live output : Str → Str)
    (P : PolyProgram id id F) (hp : Poly fixed) (hl : Poly live) (ho : Poly output) :
    ∃ K : Str → RestrictedDec.Circuit, PolyTimeComputable (fun w => (K w).code) ∧
      ∃ c : ℕ, ∀ w : Str,
        (K w).gates.length ≤ ((fixed w).length + (live w).length + (output w).length + 2) ^ c ∧
        ∀ b : Str, b.length = (live w).length → (F (fixed w ++ b)).length = (output w).length →
          (K w).eval b = F (fixed w ++ b) :=
  uniform_hardwired_compiler_of_source F fixed live output hp hl ho
    (PPADSIS.SubexpSIS.Compile.uniform_circuits P)

#print axioms solution

end PPSLattice
