-- Prove2me | solution 1 for CatalyticLib.logspace_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:44:03.017421+00:00
-- url     : https://prove2.me/submissions/60ae9e55-3eca-400b-b774-4b0554361af0

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction
import Definitions.hex_4d.hex_86.Def_CMatch_COMP
import Theorems.hex_5a.hex_7e.Thm_CatalyticLib_machine_program
import Theorems.hex_21.hex_a7.Thm_CatalyticLib_transducer_virtual_input

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace LsComp

/-! ### Arithmetic -/

theorem lb_facts (n : ℕ) :
    n + 2 < 2 ^ logBudget n ∧ 2 ≤ logBudget n ∧ logBudget n ≤ n + 2 := by
  have h1 : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h4 := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
  refine ⟨h1, ?_, ?_⟩
  · unfold logBudget; omega
  · unfold logBudget; omega

theorem self_le_pow (n K : ℕ) (hn : 2 ≤ n) : K ≤ n ^ K := by
  have h1 : K < 2 ^ K := Nat.lt_two_pow_self
  have h2 : 2 ^ K ≤ n ^ K := Nat.pow_le_pow_left hn K
  omega

theorem len_pow (m n k : ℕ) (hm : m ≤ (n + 2) ^ k) : m + 2 ≤ (n + 2) ^ (k + 2) := by
  have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : 4 ≤ (n + 2) * (n + 2) := by nlinarith
  have h3 : (n + 2) ^ (k + 2) = (n + 2) ^ k * ((n + 2) * (n + 2)) := by ring
  have h4 : (n + 2) ^ k * 4 ≤ (n + 2) ^ k * ((n + 2) * (n + 2)) := Nat.mul_le_mul_left _ h2
  omega

theorem lb_comp (m n k : ℕ) (hm : m ≤ (n + 2) ^ k) :
    logBudget m ≤ (k + 2) * logBudget n := by
  have h1 : n + 2 < 2 ^ logBudget n := (lb_facts n).1
  have h2 := len_pow m n k hm
  have h3 : (n + 2) ^ (k + 2) < (2 ^ logBudget n) ^ (k + 2) :=
    Nat.pow_lt_pow_left h1 (by omega)
  have h4 : m + 2 < 2 ^ ((k + 2) * logBudget n) := by
    rw [pow_mul']; omega
  have h5 : Nat.log 2 (m + 2) < (k + 2) * logBudget n := Nat.log_lt_of_lt_pow (by omega) h4
  have h6 : logBudget m = Nat.log 2 (m + 2) + 1 := rfl
  omega

theorem width_facts (c kf kg st L : ℕ) (hL : 2 ≤ L) :
    c * L ≤ (c + kf * (kg + 2) + st + 3) * L ∧
    L ≤ (c + kf * (kg + 2) + st + 3) * L ∧
    kf * ((kg + 2) * L) + 2 ≤ (c + kf * (kg + 2) + st + 3) * L ∧
    st + 2 ≤ (c + kf * (kg + 2) + st + 3) * L ∧
    1 ≤ (c + kf * (kg + 2) + st + 3) * L := by
  have h1 : (c + kf * (kg + 2) + st + 3) * L =
      c * L + kf * ((kg + 2) * L) + st * L + 3 * L := by ring
  have h2 : st * 2 ≤ st * L := Nat.mul_le_mul_left st hL
  rw [h1]
  omega

theorem stage1 (n K e1 tf t0 : ℕ) (hn : 2 ≤ n) (htf : tf ≤ n ^ e1)
    (ht0 : t0 ≤ K * (tf + 1)) : t0 + 2 ≤ n ^ (2 * K + 2 + e1) := by
  have h1 : 1 ≤ n ^ e1 := Nat.one_le_pow _ _ (by omega)
  have hK : 2 * K + 2 ≤ n ^ (2 * K + 2) := self_le_pow n (2 * K + 2) hn
  have h2 : K * tf ≤ K * n ^ e1 := Nat.mul_le_mul_left K htf
  have h3 : K * 1 ≤ K * n ^ e1 := Nat.mul_le_mul_left K h1
  have h4 : t0 + 2 ≤ (2 * K + 2) * n ^ e1 := by nlinarith
  calc t0 + 2 ≤ (2 * K + 2) * n ^ e1 := h4
    _ ≤ n ^ (2 * K + 2) * n ^ e1 := Nat.mul_le_mul_right _ hK
    _ = n ^ (2 * K + 2 + e1) := (pow_add n _ _).symm

theorem stage2 (n q e2 t0 t' : ℕ) (h0 : t0 + 2 ≤ n ^ e2)
    (ht' : t' ≤ n ^ q * (t0 + 2)) : t' ≤ n ^ (q + e2) := by
  calc t' ≤ n ^ q * (t0 + 2) := ht'
    _ ≤ n ^ q * n ^ e2 := Nat.mul_le_mul_left _ h0
    _ = n ^ (q + e2) := (pow_add n _ _).symm

theorem stage3 (n L A e3 t' t'' : ℕ) (hn : 2 ≤ n) (hL : L ≤ n) (he3 : 1 ≤ e3)
    (ht' : t' ≤ n ^ e3) (ht'' : t'' ≤ A * (L + 1) * (t' + n)) :
    t'' ≤ n ^ (A + e3 + 3) := by
  have hA : 4 * A ≤ n ^ (A + 2) := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ (A + 2) ≤ n ^ (A + 2) := Nat.pow_le_pow_left hn _
    have h3 : 2 ^ (A + 2) = 4 * 2 ^ A := by ring
    omega
  have hn3 : n ≤ n ^ e3 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ e3 := Nat.pow_le_pow_right (by omega) he3
  have h4 : A * (L + 1) * (t' + n) ≤ (4 * A) * (n * n ^ e3) := by
    have h5 : (L + 1) * (t' + n) ≤ (2 * n) * (2 * n ^ e3) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc A * (L + 1) * (t' + n) = A * ((L + 1) * (t' + n)) := by ring
      _ ≤ A * ((2 * n) * (2 * n ^ e3)) := Nat.mul_le_mul_left _ h5
      _ = (4 * A) * (n * n ^ e3) := by ring
  calc t'' ≤ _ := ht''
    _ ≤ (4 * A) * (n * n ^ e3) := h4
    _ ≤ n ^ (A + 2) * (n * n ^ e3) := Nat.mul_le_mul_right _ hA
    _ = n ^ (A + e3 + 3) := by ring

theorem final_time (xl L K A q e1 tf t0 t' t'' : ℕ) (hL : L ≤ xl + 2)
    (htf : tf ≤ (xl + 2) ^ e1) (ht0 : t0 ≤ K * (tf + 1))
    (ht' : t' ≤ (xl + 2) ^ q * (1 + t0 + 1))
    (ht'' : t'' ≤ A * (L + 1) * (t' + xl + 2)) :
    t'' ≤ (xl + 2) ^ (A + q + 2 * K + e1 + 5) := by
  have hn : 2 ≤ xl + 2 := by omega
  have s1 := stage1 (xl + 2) K e1 tf t0 hn htf ht0
  have ht'2 : t' ≤ (xl + 2) ^ q * (t0 + 2) := by
    rw [show 1 + t0 + 1 = t0 + 2 by omega] at ht'; exact ht'
  have s2 := stage2 (xl + 2) q (2 * K + 2 + e1) t0 t' s1 ht'2
  have s3 := stage3 (xl + 2) L A (q + (2 * K + 2 + e1)) t' t'' hn hL (by omega) s2
    (by simpa [Nat.add_assoc] using ht'')
  calc t'' ≤ _ := s3
    _ = (xl + 2) ^ (A + q + 2 * K + e1 + 5) := by ring_nf

/-! ### A machine emits at most one symbol per step -/

theorem toList_len (o : Option Bool) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem step_out (M : Machine) (x : List Bool) (c c' : Configuration M)
    (h : M.step x c = some c') : c'.output.length ≤ c.output.length + 1 := by
  unfold Machine.step at h
  split at h
  · cases h; omega
  · dsimp only at h
    split_ifs at h <;>
      (cases h; rw [List.length_append]; exact Nat.add_le_add_left (toList_len _) _)

theorem run_out_len (M : Machine) (x τ : List Bool) :
    ∀ (t : ℕ) (c : Configuration M), M.run x τ t = some c → c.output.length ≤ t := by
  intro t
  induction t with
  | zero =>
    intro c h
    change some (M.initial τ) = some c at h
    cases h
    simp [Machine.initial]
  | succ t ih =>
    intro c h
    cases hr : M.run x τ t with
    | none =>
      rw [Machine.run, hr] at h
      cases h
    | some c0 =>
      rw [Machine.run, hr] at h
      change M.step x c0 = some c at h
      have h1 := ih c0 hr
      have h2 := step_out M x c0 c h
      omega

theorem eval_len {M : Machine} {x τ out : List Bool} {S T : ℕ}
    (h : Evaluates M x τ out S T) : out.length ≤ T := by
  obtain ⟨t, ht, c, hrun, -, -, hout, -⟩ := h
  rw [← hout]
  exact le_trans (run_out_len M x τ t c hrun) ht

/-! ### Register facts -/

theorem setReg_bound {R w : ℕ} (s : St R) (r0 : Fin R) (v : ℕ) (hv : v < 2 ^ w)
    (hs : ∀ r, s.reg r < 2 ^ w) : ∀ r, (setReg s r0 v).reg r < 2 ^ w := by
  intro r
  simp only [setReg, Function.update_apply]
  split
  · exact hv
  · exact hs r

theorem init_ok {R : ℕ} (w τ : List Bool) (W : ℕ) (hNW : w.length + 2 < 2 ^ W) :
    ∀ r, (initSt w τ : St R).reg r < 2 ^ W := by
  intro r
  simp only [initSt]
  split
  · exact hNW
  · exact Nat.two_pow_pos W

/-- Register `0` of the virtual program. -/
def r0 : Fin 8 := ⟨0, by omega⟩

theorem vrel_init (E : ℕ) (x : List Bool) (W : ℕ) :
    VRel x W (initSt x [] : St 8) (initSt x [] : St (8 + (E + 2))) :=
  ⟨fun r => by simp only [initSt, Fin.val_castAdd],
    by simp only [initSt, Fin.val_natAdd]; rw [if_neg (by omega)],
    rfl, rfl, rfl,
    fun j => by
      simp only [initSt, Fin.val_natAdd]; rw [if_neg (by omega)]; exact Nat.two_pow_pos W,
    by simp [initSt]⟩

end LsComp

open LsComp in
theorem solution (f g : List Bool → List Bool)
    (hf : CatalyticLib.LogspaceComputable f) (hg : CatalyticLib.LogspaceComputable g) :
    CatalyticLib.LogspaceComputable (f ∘ g) := by
  obtain ⟨Uf, kf, hUf⟩ := hf
  obtain ⟨Ug, kg, hUg⟩ := hg
  obtain ⟨P0, K, hP0⟩ := CatalyticLib.machine_program Uf 8 0 (by omega)
  obtain ⟨E, c, q, P', hvirt⟩ :=
    CatalyticLib.transducer_virtual_input Ug kg 8 (.seq (.op (.clr r0)) P0)
  obtain ⟨M, A, B, hM⟩ :=
    compileCorrect (8 + (E + 2)) (c + kf * (kg + 2) + Uf.states + 3) (by omega) (by omega) P'
  refine ⟨M, A + q + 2 * K + (kg + 2) * kf + 5 + B, ?_⟩
  intro x
  show Evaluates M x [] (f (g x)) _ _
  have hgx := hUg x
  have hylen : (g x).length ≤ (x.length + 2) ^ kg := eval_len hgx
  obtain ⟨tf, htf, cfg, hrun, hst, hcat, hout, hwb⟩ := hUf (g x)
  obtain ⟨hx2, hL2, hLn⟩ := lb_facts x.length
  have hlbY := lb_comp (g x).length x.length kg hylen
  obtain ⟨hcW, hLW, hSW0, hstW0, h1W⟩ :=
    width_facts c kf kg Uf.states (logBudget x.length) hL2
  set W := (c + kf * (kg + 2) + Uf.states + 3) * logBudget x.length with hW
  have hxW : x.length + 2 < 2 ^ W :=
    lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by norm_num) hLW)
  have hSW : kf * logBudget (g x).length + 2 ≤ W :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left kf hlbY) 2) hSW0
  have hstW : Uf.states + 2 ≤ 2 ^ W :=
    le_trans (self_le_pow 2 _ le_rfl) (Nat.pow_le_pow_right (by norm_num) hstW0)
  have h02 : 0 + 2 ≤ 2 ^ W := by
    calc 0 + 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) h1W
  -- step 1: the virtual program on the virtual input `g x`
  have hT := hP0 (g x) [] 0 tf (kf * logBudget (g x).length) W cfg (Nat.zero_le _)
    (by rw [List.take_zero]; exact hrun) hst (by rw [List.take_zero]; exact hwb)
    hSW hstW h02 (Op.sem (g x) W (Op.clr r0) (initSt x []))
    (setReg_bound _ _ _ (Nat.two_pow_pos W) (init_ok x [] W hxW))
    (by simp [Op.sem, setReg, r0]) rfl rfl rfl
  obtain ⟨s', t0, hex0, ⟨hscat, hsout, -, -, -, -⟩, ht0⟩ := hT
  have hscat' : s'.cat = [] := by simp [hscat, hcat]
  have hsout' : s'.out = f (g x) := by simp [hsout, hout, Op.sem, setReg, initSt]
  have hexQ : Exec (g x) W (.seq (.op (.clr r0)) P0) (initSt x []) s' (1 + t0) :=
    Exec.seq (Exec.op (Op.clr r0) (initSt x [])) hex0
  -- step 2: lift to the real input `x`
  obtain ⟨ŝ', t', hex', hV', ht'⟩ := hvirt x (g x) hgx W hcW (initSt x []) s' (1 + t0)
    (initSt x []) (vrel_init E x W) (by simp [initSt]) hexQ
  -- step 3: compile
  obtain ⟨t'', ht'', ⟨cfg', hrun', hst', hcc, hco⟩, hwb'⟩ := hM x [] ŝ' t' hex'
  refine ⟨t'', ?_, cfg', hrun', hst', ?_, ?_, ?_⟩
  · have htf' : tf ≤ (x.length + 2) ^ ((kg + 2) * kf) := by
      rw [pow_mul]
      exact le_trans htf (Nat.pow_le_pow_left (len_pow _ _ _ hylen) kf)
    have hft := final_time x.length (logBudget x.length) K A q ((kg + 2) * kf) tf t0 t' t''
      hLn htf' ht0 ht' ht''
    exact le_trans hft (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [hcc, hV'.cat, hscat']
  · rw [hco, hV'.out, hsout']
  · intro s hs cf hcf
    exact lt_of_lt_of_le (hwb' s hs cf hcf) (Nat.mul_le_mul_right _ (by omega))
