-- Prove2me | solution 1 for CatalyticNC2.uniform_near_nc2_in_catalytic_logspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:12:19.52571+00:00
-- url     : https://prove2.me/submissions/d790da96-2fed-4be6-8905-4aa0b0979c5e

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Theorems.hex_18.hex_93.Thm_CatalyticNC2_l1_uniform_program
import Theorems.hex_fd.hex_f7.Thm_CatalyticNC2_wide_compile

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace UniNear

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- `dst := Nat.log 2 src`, clobbering `tmp`. -/
def logProg (src dst tmp : Fin R) : Prog R :=
  .seq (.op (.mov tmp src)) (.seq (.op (.shr tmp)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero tmp)) (.seq (.op (.inc dst)) (.op (.shr tmp))))))

theorem logProg_spec (src dst tmp : Fin R) (hdt : dst ≠ tmp) (s : St R)
    (hv : s.reg src < 2 ^ w) :
    ∃ s' t, Exec x w (logProg src dst tmp) s s' t ∧ s'.reg dst = Nat.log 2 (s.reg src) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * Nat.log 2 (s.reg src) + 6 := by
  generalize hvdef : s.reg src = v at hv ⊢
  have hlv : Nat.log 2 v ≤ v := Nat.log_le_self 2 v
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero tmp))
    (p := .seq (.op (.inc dst)) (.op (.shr tmp)))
    (fun s' => s'.reg dst ≤ Nat.log 2 v ∧ s'.reg tmp = v / 2 ^ (s'.reg dst + 1) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => Nat.log 2 v - s'.reg dst) 2
    (by
      rintro s' ⟨hj, htmp, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hpow : 2 ^ (s'.reg dst + 1) ≤ v := by
        by_contra hlt
        exact hc (by rw [htmp]; exact Nat.div_eq_of_lt (by omega))
      have hj1 : s'.reg dst + 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) hpow
      have hmod : (s'.reg dst + 1) % 2 ^ w = s'.reg dst + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega
      · simp [Op.sem, setReg, Function.update_apply, hdt, hdt.symm, hmod, htmp]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      · intro q h1 h2
        simp [Op.sem, setReg, Function.update_apply, h1, h2]
        exact hfr q h1 h2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega)
  obtain ⟨s', t, he, ⟨⟨hj, htmp, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s)))
    ⟨by simp [Op.sem, setReg],
     by simp [Op.sem, setReg, Function.update_apply, hdt, hdt.symm, hvdef],
     by
      intro q h1 h2
      simp [Op.sem, setReg, Function.update_apply, h1, h2],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) he)), ?_, hfr, hih, hcat, hout, ?_⟩
  · have hlt : v < 2 ^ (s'.reg dst + 1) := by
      by_contra hge
      have := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity : 0 < 2 ^ (s'.reg dst + 1))
      omega
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; simpa using hj
    · have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s))).reg dst
        = 0 := by simp [Op.sem, setReg]
    rw [h0] at ht
    omega

theorem lb_facts (m : ℕ) :
    m + 2 < 2 ^ logBudget m ∧ 2 ^ logBudget m ≤ 2 * (m + 2) ∧ logBudget m ≤ m + 2 ∧
    2 ≤ logBudget m ∧ 1 ≤ Nat.log 2 (logBudget m) ∧
    Nat.log 2 (logBudget m) ≤ logBudget m ∧
    Nat.log 2 (logBudget m + 2) ≤ Nat.log 2 (logBudget m) + 1 := by
  have h1 : m + 2 < 2 ^ logBudget m := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ logBudget m ≤ 2 * (m + 2) := by
    unfold logBudget
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
    omega
  have h3 : logBudget m ≤ m + 2 := by
    have := Nat.log_lt_self 2 (show m + 2 ≠ 0 by omega)
    unfold logBudget; omega
  have h4 : 2 ≤ logBudget m := by
    have : 1 ≤ Nat.log 2 (m + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    unfold logBudget; omega
  have h5 : 1 ≤ Nat.log 2 (logBudget m) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h6 := Nat.log_le_self 2 (logBudget m)
  have h7 : Nat.log 2 (logBudget m + 2) ≤ Nat.log 2 (logBudget m) + 1 := by
    have h := Nat.log_mono_right (b := 2) (show logBudget m + 2 ≤ logBudget m * 2 by omega)
    rwa [Nat.log_mul_base (by norm_num) (by omega)] at h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem lin_le (N c : ℕ) (hN : 2 ≤ N) (hc : c ≤ 32) : c * N ≤ N ^ 6 := by
  have h5 : 2 ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hN 5
  calc c * N ≤ N ^ 5 * N := Nat.mul_le_mul_right _ (by omega)
    _ = N ^ 6 := by ring

theorem sum_le (N X t tw : ℕ) (hN : 2 ≤ N) (hX : 1 ≤ X) (ht : t ≤ X) (htw : tw ≤ N ^ 6) :
    t + tw + N ≤ X * N ^ 8 := by
  have hY : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hNY : N ≤ N ^ 6 := Nat.le_self_pow (by norm_num) N
  have a1 : X ≤ X * N ^ 6 := Nat.le_mul_of_pos_right _ hY
  have a2 : N ^ 6 ≤ X * N ^ 6 := Nat.le_mul_of_pos_left _ hX
  have h4 : 2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have a3 : 3 * (X * N ^ 6) ≤ X * N ^ 8 := by
    calc 3 * (X * N ^ 6) ≤ N ^ 2 * (X * N ^ 6) := Nat.mul_le_mul_right _ (by omega)
      _ = X * N ^ 8 := by ring
  omega

theorem tape_le (N lb a L : ℕ) (hN : 2 ≤ N) (hlb : lb ≤ N) (hL : L ≤ a * lb + 1) :
    L + 1 ≤ N ^ (a + 1) := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a ≤ N ^ a := Nat.pow_le_pow_left hN a
  have h3 : a * lb ≤ a * N := Nat.mul_le_mul_left _ hlb
  have h4 : (a + 1) * N = a * N + N := by ring
  calc L + 1 ≤ (a + 1) * N := by omega
    _ ≤ N ^ a * N := Nat.mul_le_mul_right _ (by omega)
    _ = N ^ (a + 1) := (pow_succ _ _).symm

theorem depth_bound (a lb l lam D : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ lb) (hlam : lam ≤ l + 1)
    (hD : D ≤ a * lb ^ 2 / l) :
    (D + (lb - 1)) / lb * lam ≤ (2 * a + 2) * lb ∧ (D + (lb - 1)) / lb ≤ a * lb + 1 := by
  have hlb : 0 < lb := by omega
  have hQl : a * lb / l * l ≤ a * lb := Nat.div_mul_le_self _ _
  have hQle : a * lb / l ≤ a * lb := Nat.div_le_self _ _
  have hlt : a * lb < l * (a * lb / l + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hD2 : a * lb ^ 2 / l < lb * (a * lb / l) + lb + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have e : l * (a * lb / l + 1) * lb = (lb * (a * lb / l) + lb) * l := by ring
    calc a * lb ^ 2 = a * lb * lb := by ring
      _ < l * (a * lb / l + 1) * lb := Nat.mul_lt_mul_of_pos_right hlt hlb
      _ = (lb * (a * lb / l) + lb) * l := e
      _ ≤ (lb * (a * lb / l) + lb + 1) * l := Nat.mul_le_mul_right _ (by omega)
  have hL : (D + (lb - 1)) / lb ≤ a * lb / l + 1 := by
    have h : (D + (lb - 1)) / lb < a * lb / l + 2 := by
      rw [Nat.div_lt_iff_lt_mul hlb]
      have e : (a * lb / l + 2) * lb = lb * (a * lb / l) + 2 * lb := by ring
      omega
    omega
  refine ⟨?_, by omega⟩
  have h1 := Nat.mul_le_mul hL hlam
  have e1 : (a * lb / l + 1) * (l + 1) = a * lb / l * l + a * lb / l + l + 1 := by ring
  have e2 : (2 * a + 2) * lb = 2 * (a * lb) + 2 * lb := by ring
  have h2 : a * lb / l ≤ a * lb / l * l := Nat.le_mul_of_pos_right _ hl1
  omega

theorem time_le (N lb A q K X t tw t' : ℕ) (hN : 2 ≤ N) (h2 : 2 ^ lb ≤ 2 * N) (hlbN : lb ≤ N)
    (hX : X ≤ K * lb) (ht : t ≤ N ^ q * 2 ^ (q * X)) (htw : tw ≤ N ^ 6)
    (ht' : t' ≤ A * (lb + 1) ^ 2 * (t + tw + N)) :
    t' ≤ N ^ (A + q + 2 * q * K + 12) := by
  have hA : A ≤ N ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ N ^ A := Nat.pow_le_pow_left hN A
    omega
  have h2N : 2 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hN
  have hpow : 2 ^ (q * X) ≤ N ^ (2 * q * K) := by
    calc 2 ^ (q * X) ≤ 2 ^ (q * (K * lb)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hX)
      _ = (2 ^ lb) ^ (q * K) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (N ^ 2) ^ (q * K) := Nat.pow_le_pow_left (h2.trans h2N) _
      _ = N ^ (2 * q * K) := by rw [← pow_mul]; congr 1; ring
  have ht2 : t ≤ N ^ (q + 2 * q * K) := by
    rw [pow_add]; exact ht.trans (Nat.mul_le_mul_left _ hpow)
  have hlb1 : lb + 1 ≤ N ^ 2 := by
    have : N + 1 ≤ 2 * N := by omega
    omega
  have hsum : t + tw + N ≤ N ^ (q + 2 * q * K) * N ^ 8 :=
    sum_le N _ t tw hN (Nat.pow_pos (by omega)) ht2 htw
  calc t' ≤ A * (lb + 1) ^ 2 * (t + tw + N) := ht'
    _ ≤ N ^ A * (N ^ 2) ^ 2 * (N ^ (q + 2 * q * K) * N ^ 8) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hlb1 2)) hsum
    _ = N ^ (A + q + 2 * q * K + 12) := by ring

def progW : Prog 4 := .seq (logProg 0 1 2) (.op (.inc 1))

theorem widthSpec (x τ : List Bool) :
    ∃ (sw : St 4) (tw : ℕ), Exec x (1 * logBudget x.length) progW (initSt x τ) sw tw ∧
      sw.cat = τ ∧ sw.out = [] ∧ sw.reg 1 = logBudget x.length ∧
      tw ≤ (x.length + 2) ^ 6 := by
  obtain ⟨hp1, -, hp3, hp4, -, -, -⟩ := lb_facts x.length
  rw [Nat.one_mul]
  generalize hnd : x.length = n at hp1 hp3 hp4 ⊢
  generalize hwd : logBudget n = w at hp1 hp3 hp4 ⊢
  have a0 : (initSt x τ : St 4).reg 0 = n + 2 := by simp [initSt, hnd]
  obtain ⟨s2, t2, he2, b2, f2, -, c2, o2, ht2⟩ :=
    logProg_spec (R := 4) (x := x) (w := w) 0 1 2 (by decide) (initSt x τ) (by rw [a0]; exact hp1)
  rw [a0] at b2 ht2
  have hlb : (Nat.log 2 (n + 2) + 1) % 2 ^ w = w := by
    have : Nat.log 2 (n + 2) + 1 = w := hwd
    rw [this]; exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have hl3 : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 _
  have h32 := lin_le (n + 2) 32 (by omega) le_rfl
  refine ⟨Op.sem x w (.inc 1) s2, t2 + 1, .seq he2 (.op _ _), ?_, ?_, ?_, ?_⟩
  · simp [Op.sem, setReg, c2, initSt]
  · simp [Op.sem, setReg, o2, initSt]
  · simp [Op.sem, setReg, b2, hlb]
  · omega

end UniNear

open UniNear in
theorem solution (A : List Bool → Prop) (a : ℕ)
    (hA : UniformDepth A fun n =>
      a * (CatalyticMatching.General.logBudget n) ^ 2 /
        Nat.log 2 (CatalyticMatching.General.logBudget n)) :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ (w τ : List Bool), τ.length = (w.length + 2) ^ c →
        ∃ v : Bool, (v = true ↔ A w) ∧
          Evaluates M w τ [v] (c * CatalyticMatching.General.logBudget w.length)
            ((w.length + 2) ^ c) := by
  obtain ⟨U, k, inst, hU, hinst⟩ := hA
  obtain ⟨R, c, e, q, P, hR, hc, hP⟩ := l1_uniform_program U k
  obtain ⟨M, A', B, hM⟩ := wide_compile 4 1 R (c * (1 + (2 * a + 2))) (by norm_num)
    (by norm_num) hR (Nat.mul_pos hc (by omega)) progW 1 P
  refine ⟨M, e + a + 1 + A' + q + 2 * q * (2 * a + 2) + 12 + B, ?_⟩
  intro w τ hτ
  obtain ⟨hval, hdep, hiff⟩ := hinst w
  have hdep' : (inst w).depthBound ≤ a * logBudget w.length ^ 2 /
      Nat.log 2 (logBudget w.length) := hdep
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lb_facts w.length
  obtain ⟨hLX, hL⟩ := depth_bound a _ _ _ _ h5 h6 h7 hdep'
  obtain ⟨sw, tw, hEw, hcatw, houtw, hω, htw⟩ := widthSpec w τ
  have hN : 2 ≤ w.length + 2 := by omega
  have hW : c * (logBudget w.length +
      ((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length *
        Nat.log 2 (logBudget w.length + 2)) ≤ c * (1 + (2 * a + 2)) * sw.reg 1 := by
    rw [hω]
    calc c * (logBudget w.length +
          ((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length *
            Nat.log 2 (logBudget w.length + 2))
        ≤ c * (logBudget w.length + (2 * a + 2) * logBudget w.length) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hLX _)
      _ = c * (1 + (2 * a + 2)) * logBudget w.length := by ring
  have hτ' : (((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length + 1) *
      (w.length + 2) ^ e ≤ τ.length := by
    rw [hτ]
    calc (((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length + 1) *
          (w.length + 2) ^ e
        ≤ (w.length + 2) ^ (a + 1) * (w.length + 2) ^ e :=
          Nat.mul_le_mul_right _ (tape_le _ _ a _ hN h3 hL)
      _ = (w.length + 2) ^ (a + 1 + e) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨s', t, hE, hcat, hout, ht⟩ := hP w (inst w) (hU w) hval _ hW τ hτ'
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ :=
    hM w τ sw tw s' t hEw hcatw houtw (by rw [hω]) hE
  rw [hω] at ht' hwb
  refine ⟨(inst w).value, hiff, ?_⟩
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco, hout], ?_⟩
  · have h := time_le (w.length + 2) (logBudget w.length) A' q (2 * a + 2) _ t tw t' hN h2 h3
      hLX ht htw (ht'.trans (le_of_eq (by ring)))
    exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro s hs cf hcf
    exact lt_of_lt_of_le (hwb s hs cf hcf) (Nat.mul_le_mul_right _ (by omega))
