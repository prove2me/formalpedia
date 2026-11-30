-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.Runtime.istmt_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:57.93713+00:00
-- url     : https://prove2.me/submissions/0d6b647a-7ea4-42be-9c4c-31bf2c7e7e84

import Mathlib
import Definitions.hex_60.hex_67.Def_IntMul_SS_Defs1
import Definitions.hex_a6.hex_97.Def_IntMul_SS_Defs2
import Definitions.hex_0e.hex_0f.Def_KoanaKPaths_BitStackAdapter
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Theorems.hex_f3.hex_76.Thm_KoanaKPaths_Machine_finite_stack_compilation
import Theorems.hex_64.hex_6d.Thm_NLogN_compile_correct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace NLogN.Steps
variable {S : ℕ} {I : List NLogN.Sym} {code : ℕ → NLogN.Instr S}
lemma one {c c' : NLogN.Cfg S} (h : NLogN.fstep I code c = some c') : NLogN.Steps I code c 1 c' :=
  NLogN.Steps.step h (.refl _)
lemma trans {c c' c'' : NLogN.Cfg S} {m n : ℕ}
    (h : NLogN.Steps I code c m c') (g : NLogN.Steps I code c' n c'') :
    NLogN.Steps I code c (m+n) c'' := by
  induction h with
  | refl _ => simpa using g
  | step hh ht ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using NLogN.Steps.step hh (ih g)
end NLogN.Steps

namespace NLogN
variable {S P : ℕ}
theorem exec_flat_aux {I : List Sym} {prog : Fin P → Stmt S P} {code : ℕ → Instr S}
    {ent : Fin P → ℕ} (hprog : ProgPlaced code prog ent) {s : Stmt S P} {σ σ' : St S} {c : ℕ}
    (h : Exec I prog s σ σ' c) :
    ∀ a e, Placed code ent s a e → ∀ ctl, Steps I code ⟨a, σ, ctl⟩ c ⟨e, σ', ctl⟩ := by
  induction h with
  | skip σ =>
    intro a e hp ctl
    exact Steps.one (by simp [fstep, show code a = _ from hp])
  | push σ i x =>
    intro a e hp ctl
    exact Steps.one (by simp [fstep, show code a = _ from hp])
  | pop σ i =>
    intro a e hp ctl
    exact Steps.one (by simp [fstep, show code a = _ from hp])
  | inRd σ i =>
    intro a e hp ctl
    exact Steps.one (by simp [fstep, show code a = _ from hp])
  | out σ b =>
    intro a e hp ctl
    exact Steps.one (by simp [fstep, show code a = _ from hp])
  | seq _ _ ih₁ ih₂ =>
    intro a e hp ctl
    exact (ih₁ _ _ hp.1 ctl).trans (ih₂ _ _ hp.2 ctl)
  | @iteT i f p q σ σ' c hc _ ih =>
    intro a e hp ctl
    have h1 : Steps I code ⟨a, σ, ctl⟩ 1 ⟨a + 1, σ, ctl⟩ :=
      Steps.one (by simp [fstep, hp.1, hc])
    have := h1.trans (ih _ _ hp.2.1 ctl)
    rwa [Nat.add_comm] at this
  | @iteF i f p q σ σ' c hc _ ih =>
    intro a e hp ctl
    have h1 : Steps I code ⟨a, σ, ctl⟩ 1 ⟨a + 1 + p.size, σ, ctl⟩ :=
      Steps.one (by simp [fstep, hp.1, hc])
    have := h1.trans (ih _ _ hp.2.2 ctl)
    rwa [Nat.add_comm] at this
  | @loopT i f p σ σ₁ σ₂ c₁ c₂ hc _ _ ih₁ ih₂ =>
    intro a e hp ctl
    have h1 : Steps I code ⟨a, σ, ctl⟩ 1 ⟨a + 1, σ, ctl⟩ :=
      Steps.one (by simp [fstep, hp.1, hc])
    have := (h1.trans (ih₁ _ _ hp.2 ctl)).trans (ih₂ a e hp ctl)
    convert this using 1
    omega
  | loopF hc =>
    intro a e hp ctl
    exact Steps.one (by simp [fstep, hp.1, hc])
  | @call j σ σ' c _ ih =>
    intro a e hp ctl
    have h1 : Steps I code ⟨a, σ, ctl⟩ 1 ⟨ent j, σ, e :: ctl⟩ :=
      Steps.one (by simp [fstep, show code a = _ from hp])
    have h2 := ih _ _ (hprog j).1 (e :: ctl)
    have h3 : Steps I code ⟨ent j + (prog j).size, σ', e :: ctl⟩ 1 ⟨e, σ', ctl⟩ :=
      Steps.one (by simp [fstep, (hprog j).2])
    have := (h1.trans h2).trans h3
    convert this using 1
    omega


end NLogN

namespace STOC2027BoolCSP.Approximation.Runtime
open NLogN KoanaKPaths.Machine
variable {S : ℕ}

def closedCode (p : Stmt S 0) (pc : ℕ) : Instr S :=
  (p.instrAt Fin.elim0 0 p.size pc).getD .ret

lemma stmt_size_pos (p : Stmt S 0) : 0 < p.size := by
  induction p <;> simp only [Stmt.size] <;> omega

lemma instrAt_placed (p : Stmt S 0) (code : ℕ → Instr S) (a e : ℕ)
    (hcode : ∀ x, a ≤ x → x < a+p.size → code x = (p.instrAt Fin.elim0 a e x).getD .ret) :
    Placed code Fin.elim0 p a e := by
  induction p generalizing a e with
  | skip => simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp [Stmt.size])
  | push i v => simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp [Stmt.size])
  | pop i => simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp [Stmt.size])
  | inRd i => simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp [Stmt.size])
  | out v => simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp [Stmt.size])
  | seq p q ihp ihq =>
    constructor
    · apply ihp
      intro x hx hx'
      have h := hcode x hx (by simp only [Stmt.size]; omega)
      simpa only [Stmt.instrAt,if_pos hx'] using h
    · apply ihq
      intro x hx hx'
      have h := hcode x (by omega) (by simp only [Stmt.size]; omega)
      simpa only [Stmt.instrAt,if_neg (by omega : ¬ x < a+p.size)] using h
  | ite i f p q ihp ihq =>
    refine ⟨?_,?_,?_⟩
    · simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp only [Stmt.size]; omega)
    · apply ihp
      intro x hx hx'
      have h := hcode x (by omega) (by simp only [Stmt.size]; omega)
      simpa only [Stmt.instrAt,if_neg (by omega : x ≠ a),if_pos hx'] using h
    · apply ihq
      intro x hx hx'
      have h := hcode x (by omega) (by simp only [Stmt.size]; omega)
      simpa only [Stmt.instrAt,if_neg (by omega : x ≠ a),if_neg (by omega : ¬ x < a+1+p.size)] using h
  | loop i f p ih =>
    constructor
    · simpa [Placed,Stmt.instrAt] using hcode a (by omega) (by simp only [Stmt.size]; omega)
    · apply ih
      intro x hx hx'
      have h := hcode x (by omega) (by simp only [Stmt.size]; omega)
      simpa only [Stmt.instrAt,if_neg (by omega : x ≠ a)] using h
  | call j => exact Fin.elim0 j

lemma instrAt_none_ge (p : Stmt S 0) (a e x : ℕ) (hx : a+p.size ≤ x) :
    p.instrAt Fin.elim0 a e x = none := by
  induction p generalizing a e x with
  | skip => simp [Stmt.instrAt,show x ≠ a by simp only [Stmt.size] at hx; omega]
  | push i v => simp [Stmt.instrAt,show x ≠ a by simp only [Stmt.size] at hx; omega]
  | pop i => simp [Stmt.instrAt,show x ≠ a by simp only [Stmt.size] at hx; omega]
  | inRd i => simp [Stmt.instrAt,show x ≠ a by simp only [Stmt.size] at hx; omega]
  | out v => simp [Stmt.instrAt,show x ≠ a by simp only [Stmt.size] at hx; omega]
  | seq p q ihp ihq =>
    simp only [Stmt.size] at hx
    rw [Stmt.instrAt,if_neg (by omega)]
    exact ihq _ _ _ (by omega)
  | ite i f p q ihp ihq =>
    simp only [Stmt.size] at hx
    rw [Stmt.instrAt,if_neg (by omega),if_neg (by omega)]
    exact ihq _ _ _ (by omega)
  | loop i f p ih =>
    simp only [Stmt.size] at hx
    rw [Stmt.instrAt,if_neg (by omega)]
    exact ih _ _ _ (by omega)
  | call j => exact Fin.elim0 j

lemma instrAt_valid (p : Stmt S 0) (a e L : ℕ) (hs : a+p.size < L) (he : e < L) (x : ℕ) :
    Instr.Valid L ((p.instrAt Fin.elim0 a e x).getD .ret) := by
  induction p generalizing a e x with
  | skip => simp only [Stmt.instrAt]; split_ifs <;> simp_all [Instr.Valid]
  | push i v => simp only [Stmt.instrAt]; split_ifs <;> simp_all [Instr.Valid]
  | pop i => simp only [Stmt.instrAt]; split_ifs <;> simp_all [Instr.Valid]
  | inRd i => simp only [Stmt.instrAt]; split_ifs <;> simp_all [Instr.Valid]
  | out v => simp only [Stmt.instrAt]; split_ifs <;> simp_all [Instr.Valid]
  | seq p q ihp ihq =>
    have hq := stmt_size_pos q
    simp only [Stmt.size] at hs
    rw [Stmt.instrAt]
    split_ifs
    · exact ihp a (a+p.size) (by omega) (by omega) x
    · exact ihq (a+p.size) e (by omega) he x
  | ite i f p q ihp ihq =>
    have hq := stmt_size_pos q
    simp only [Stmt.size] at hs
    rw [Stmt.instrAt]
    split_ifs
    · simp only [Option.getD_some,Instr.Valid]
      constructor <;> omega
    · exact ihp (a+1) e (by omega) he x
    · exact ihq (a+1+p.size) e (by omega) he x
  | loop i f p ih =>
    simp only [Stmt.size] at hs
    rw [Stmt.instrAt]
    split_ifs
    · simp only [Option.getD_some,Instr.Valid]
      constructor <;> omega
    · exact ih (a+1) a (by omega) (by omega) x
  | call j => exact Fin.elim0 j

lemma closedCode_placed (p : Stmt S 0) : Placed (closedCode p) Fin.elim0 p 0 p.size :=
  instrAt_placed p _ _ _ (fun _ _ _ => rfl)

lemma closedCode_ret (p : Stmt S 0) : closedCode p p.size = .ret := by
  unfold closedCode
  rw [instrAt_none_ge p 0 p.size p.size (by omega)]
  rfl

lemma closedCode_valid (p : Stmt S 0) : ∀ pc < p.size+1, Instr.Valid (p.size+1) (closedCode p pc) := by
  intro pc _
  exact instrAt_valid p 0 p.size (p.size+1) (by omega) (by omega) pc


lemma closed_program_runsWithin (p : Stmt S 0) :
    ∃ A : ℕ, 0 < A ∧ ∀ input tape σ t,
      Exec (logicalInput input tape) Fin.elim0 p (St.init S) σ t →
      (flatMachine p.size 0 (closedCode p)).RunsWithin input tape (A*(t+σ.out.length+2)) σ.out := by
  obtain ⟨A,hA,hM⟩ := finite_stack_compilation S p.size 0 (closedCode p) (by omega) (closedCode_valid p)
  refine ⟨A,hA,?_⟩
  intro input tape σ t ht
  have hs := NLogN.exec_flat_aux (show ProgPlaced (closedCode p) Fin.elim0 Fin.elim0 from fun j => Fin.elim0 j)
    ht 0 p.size (closedCode_placed p) []
  exact hM input tape ⟨p.size,σ,[]⟩ t hs (closedCode_ret p) rfl

/-- The same Turing machine, viewed as a coin machine of this mission. -/
def toCoin (M : HypergraphUnreliability.FPRAS.CoinMachine) : CoinMachine where
  tm := M.tm
  finiteAlphabet := M.finiteAlphabet
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  kCoin := M.kCoin
  coin_ne_input := M.coin_ne_input
  coin_ne_output := M.coin_ne_output
  coinAlphabet := M.coinAlphabet

lemma toCoin_haltsWithin (M : HypergraphUnreliability.FPRAS.CoinMachine) {input tape out : List Bool}
    {B : ℕ} (h : M.RunsWithin input tape B out) : (toCoin M).HaltsWithin input tape B out := by
  obtain ⟨s, c, hs, hcfg, hl, hout, _⟩ := h
  exact ⟨s, c, hs, hcfg, hl, hout⟩

lemma HaltsWithin.mono {M : CoinMachine} {input tape out : List Bool} {B C : ℕ}
    (h : M.HaltsWithin input tape B out) (hBC : B ≤ C) : M.HaltsWithin input tape C out := by
  obtain ⟨s, c, hs, h1, h2, h3⟩ := h
  exact ⟨s, c, hs.trans hBC, h1, h2, h3⟩

lemma encI_init : encI (⟨fun _ => [], 0, []⟩ : IState S) = St.init (S + 4) := by
  apply St.ext
  · funext x; simp [encI, St.init]
  · rfl
  · rfl

end STOC2027BoolCSP.Approximation.Runtime

open NLogN KoanaKPaths.Machine STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Runtime in
theorem solution {S : ℕ} (p : IStmt S 0) :
    ∃ (M : CoinMachine) (A : ℕ), 0 < A ∧ ∀ (input tape : List Bool) (s' : IState S) (c : ℕ),
      IExec (logicalInput input tape) Fin.elim0 p ⟨fun _ => [], 0, []⟩ s' c →
      M.HaltsWithin input tape (A * (c + s'.out.length + 2)) s'.out := by
  obtain ⟨A, hA, hM⟩ := closed_program_runsWithin (compile p)
  refine ⟨toCoin (flatMachine (compile p).size 0 (closedCode (compile p))), A, hA, ?_⟩
  intro input tape s' c h
  have hc := (compile_correct (prog := (Fin.elim0 : Fin 0 → Stmt (S+4) 0))
    (fun j => Fin.elim0 j) h).1
  obtain ⟨c', hc', hex⟩ := hc
  rw [encI_init] at hex
  have := hM input tape _ _ hex
  refine HaltsWithin.mono (toCoin_haltsWithin _ this) ?_
  simp only [enc_out]
  exact Nat.mul_le_mul_left _ (by omega)
