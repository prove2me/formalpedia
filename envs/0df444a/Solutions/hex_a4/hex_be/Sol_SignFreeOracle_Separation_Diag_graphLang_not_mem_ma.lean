-- Prove2me | solution 1 for SignFreeOracle.Separation.Diag.graphLang_not_mem_ma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:38.804069+00:00
-- url     : https://prove2.me/submissions/e044541a-3a9c-4bf9-a6b0-363fdeb0f70b

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Theorems.hex_8d.hex_ed.Thm_SignFreeOracle_Separation_Diag_conversion
import Theorems.hex_99.hex_0c.Thm_SignFreeOracle_Separation_Diag_base_exists
import Theorems.hex_e5.hex_38.Thm_SignFreeOracle_Separation_Diag_yes_maxDegree
import Theorems.hex_ec.hex_a6.Thm_SignFreeOracle_Separation_proposition_5_3
import Theorems.hex_f6.hex_9a.Thm_SignFreeOracle_Separation_lemma_3_9
import Theorems.hex_5e.hex_95.Thm_SignFreeOracle_Separation_proposition_3_12

set_option autoImplicit false

namespace SignFreeOracle.Separation.DiagProof

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
open SignFreeOracle.Separation.Diag

/-! ### Locality of oracle machines -/

theorem readBits_length_le {g : ℕ} (tape : ℤ → Fin (g + 3)) (hi : ℤ) :
    (OTM.readBits tape hi).length ≤ (hi + 1).toNat := by
  unfold OTM.readBits
  refine (List.reduceOption_length_le _).trans ?_
  refine (List.takeWhile_sublist _).length_le.trans ?_
  simp

theorem step_qh (M : OTM) (O : Oracle) (c : M.Cfg) (h : c.qh ≤ c.qhi) :
    (M.step O c).qh ≤ (M.step O c).qhi ∧ (M.step O c).qhi ≤ c.qhi + 1 := by
  unfold OTM.step
  have := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
  split_ifs
  all_goals (try dsimp only)
  all_goals first
    | exact ⟨h, by omega⟩
    | exact ⟨le_max_right _ _, by omega⟩

theorem step_congr (M : OTM) (O O' : Oracle) (c : M.Cfg)
    (h : ∀ s : Str, s.length ≤ (c.qhi + 1).toNat → O s = O' s) :
    M.step O c = M.step O' c := by
  unfold OTM.step
  rw [h _ (readBits_length_le _ _)]

theorem run_succ (M : OTM) (O : Oracle) (x : Str) (t : ℕ) :
    M.runCfg O x (t + 1) = M.step O (M.runCfg O x t) := by
  simp only [OTM.runCfg]
  exact Function.iterate_succ_apply' _ _ _

theorem run_inv (M : OTM) (O : Oracle) (x : Str) (t : ℕ) :
    (M.runCfg O x t).qh ≤ (M.runCfg O x t).qhi ∧ (M.runCfg O x t).qhi ≤ t := by
  induction t with
  | zero => simp [OTM.runCfg, OTM.init]
  | succ t ih =>
    rw [run_succ]
    have := step_qh M O _ ih.1
    exact ⟨this.1, by push_cast; omega⟩

theorem run_congr (M : OTM) (O O' : Oracle) (x : Str) (T : ℕ)
    (h : ∀ s : Str, s.length ≤ T → O s = O' s) :
    ∀ t ≤ T, M.runCfg O x t = M.runCfg O' x t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [run_succ, run_succ, ← ih (by omega)]
    apply step_congr
    intro s hs
    apply h
    have h1 := (run_inv M O x t).2
    have h2 : (((M.runCfg O x t).qhi + 1).toNat : ℤ) ≤ t + 1 := by
      have : ((M.runCfg O x t).qhi + 1).toNat ≤ t + 1 := by
        rw [Int.toNat_le]; push_cast; omega
      exact_mod_cast this
    omega

theorem accept_congr (V : MAVerifier) (O O' : Oracle) (x w : Str)
    (h : ∀ s : Str, s.length ≤ V.clock.eval x.length → O s = O' s) :
    V.accept O x w = V.accept O' x w := by
  have hr : ∀ y : Str, V.machine.result O y (V.clock.eval x.length) =
      V.machine.result O' y (V.clock.eval x.length) := by
    intro y
    unfold OTM.result
    rw [run_congr V.machine O O' y _ h _ le_rfl]
  unfold MAVerifier.accept
  simp only [hr]

/-! ### Locality of the joined oracle -/

theorem parseNat_length : ∀ (s : Str) (k : ℕ) (rest : Str),
    parseNat s = some (k, rest) → s.length = k + 1 + rest.length
  | [], _, _, h => by simp [parseNat] at h
  | false :: r, k, rest, h => by
    simp only [parseNat, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_cons]; omega
  | true :: r, k, rest, h => by
    simp only [parseNat, Option.map_eq_some_iff] at h
    obtain ⟨⟨k', r'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have := parseNat_length r k' r' h1
    simp only [List.length_cons]
    omega

theorem joined_local (Gs Gs' : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs πs' : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) :
    ∀ s : Str, (∀ M, M < s.length → Gs M = Gs' M ∧ πs M = πs' M) →
      joinedOracle Gs πs s = joinedOracle Gs' πs' s := by
  intro s
  induction s using (measure List.length).wf.induction with
  | _ s ih =>
  intro h
  unfold joinedOracle
  rw [WellFounded.fix_eq, WellFounded.fix_eq]
  rcases hp : parseNat s with _ | ⟨_ | m, rest⟩
  · rfl
  · dsimp only
    congr 1
    funext s'
    split_ifs with hl
    · exact ih s' hl (fun M hM => h M (by omega))
    · rfl
  · dsimp only
    have hl := parseNat_length s _ rest hp
    rw [(h (m + 1) (by omega)).1, (h (m + 1) (by omega)).2]

/-! ### Arithmetic at `n = 4^j` -/

theorem four_pow_eq (j : ℕ) : (4 : ℕ) ^ j = 2 ^ (2 * j) := by
  rw [pow_mul]; norm_num

theorem natlog_four_pow (j : ℕ) : Nat.log 2 (4 ^ j) = 2 * j := by
  rw [four_pow_eq]
  exact Nat.log_pow (by norm_num) _

theorem logN_four_pow (j : ℕ) : logN (4 ^ j) = 2 * j := by
  unfold logN
  rw [four_pow_eq]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

theorem natsqrt_four_pow (j : ℕ) : Nat.sqrt (4 ^ j) = 2 ^ j := by
  rw [show (4 : ℕ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  exact Nat.sqrt_eq _

theorem realsqrt_four_pow (j : ℕ) : Real.sqrt ((4 ^ j : ℕ) : ℝ) = 2 ^ j := by
  rw [show ((4 ^ j : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 2 by
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact Real.sqrt_sq (by positivity)

theorem bits_four_pow (j : ℕ) : bits (4 ^ j) = mOf (4 ^ j) := by
  unfold bits mOf
  rw [logN_four_pow, natlog_four_pow]
  rw [show (15 : ℝ) * ((4 ^ j : ℕ) : ℝ) ^ 3 * (2 * (j : ℝ)) ^ 2 =
      ((15 * (4 ^ j) ^ 3 * (2 * j) ^ 2 : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_natCast _

theorem admissible_four_pow (j : ℕ) (hj : 1 ≤ j) : Admissible (4 ^ j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.one_lt_pow (by omega) (by norm_num)
  · rw [natsqrt_four_pow, ← mul_pow]; norm_num
  · intro k _ _
    unfold depth
    rw [realsqrt_four_pow, logN_four_pow]
    rw [show (k : ℝ) * 10 * ((4 ^ j : ℕ) : ℝ) * 2 ^ j * (2 * (j : ℝ)) =
        ((k * 10 * 4 ^ j * 2 ^ j * (2 * j) : ℕ) : ℝ) by push_cast; ring]
    rw [Nat.floor_natCast]
  · rw [bits_four_pow]
    unfold mOf
    rw [logN_four_pow, natlog_four_pow]
    push_cast; ring

theorem eOf_four_pow (j : ℕ) : 2 ^ eOf (4 ^ j) = 2 * 4 ^ j := by
  unfold eOf
  rw [natlog_four_pow, pow_succ, four_pow_eq]
  ring

theorem le_mOf_four_pow (j : ℕ) (hj : 1 ≤ j) : 4 ^ j ≤ mOf (4 ^ j) := by
  unfold mOf
  rw [natlog_four_pow]
  have h2 : 1 ≤ (2 * j) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc 4 ^ j ≤ (4 ^ j) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ = 1 * (4 ^ j) ^ 3 * 1 := by ring
    _ ≤ 15 * (4 ^ j) ^ 3 * (2 * j) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) le_rfl) h2

/-! ### Degrees and witnesses -/

theorem maxDegree_mono {V : Type} [Fintype V] [Nonempty V] (G H : SimpleGraph V) (hle : G ≤ H) :
    maxDegree G ≤ maxDegree H := by
  unfold maxDegree
  apply ciSup_le
  intro v
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) v)
  refine Nat.card_le_card_of_injective (fun u => ⟨u.1, hle u.2⟩) ?_
  intro a b hab
  simp only [Subtype.mk.injEq] at hab
  exact Subtype.ext hab

theorem take_ofFn_getD (P : ℕ) (w : Str) (h : w.length ≤ P) :
    (List.ofFn (fun k : Fin P => w.getD k false)).take w.length = w := by
  apply List.ext_getElem
  · simp [h]
  · intro k h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

/-! ### One stage of the diagonalization -/

structure St where
  Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m))
  πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))
  bound : ℕ

theorem stage_exists (i : ℕ) (s : St) : ∃ t : St, ∃ m n : ℕ, s.bound < m ∧ m ≤ t.bound ∧
    (maEnum i).clock.eval n ≤ t.bound ∧
    (∀ M, M ≠ m → t.Gs M = s.Gs M ∧ t.πs M = s.πs M) ∧
    m = mOf n ∧ 1024 ≤ n ∧ maxDegree (t.Gs m) ≤ 2 ^ eOf n ∧
    (((n : ℝ) ≤ perron (t.Gs m) ∧ ∀ w : Str, w.length = (maEnum i).witnessLength.eval n →
        (maEnum i).accept (joinedOracle t.Gs t.πs) (List.replicate n false) w < 2 / 3) ∨
     (perron (t.Gs m) ≤ 4 * Real.sqrt n ∧ ∃ w : Str, w.length = (maEnum i).witnessLength.eval n ∧
        1 / 3 < (maEnum i).accept (joinedOracle t.Gs t.πs) (List.replicate n false) w)) := by
  obtain ⟨p, q, hconv⟩ := conversion (maEnum i)
  obtain ⟨n1, h53⟩ := proposition_5_3 p q
  obtain ⟨n2, hbase⟩ := base_exists
  obtain ⟨n3, hyd⟩ := yes_maxDegree
  obtain ⟨n4, h39⟩ := lemma_3_9
  obtain ⟨n5, h312⟩ := proposition_3_12
  have hjn : (n1 + n2 + n3 + n4 + n5 + s.bound + 1024) < 4 ^ (n1 + n2 + n3 + n4 + n5 + s.bound + 1024) :=
    Nat.lt_pow_self (by norm_num)
  have hadm := admissible_four_pow (n1 + n2 + n3 + n4 + n5 + s.bound + 1024) (by omega)
  have hbits := bits_four_pow (n1 + n2 + n3 + n4 + n5 + s.bound + 1024)
  have hmn := le_mOf_four_pow (n1 + n2 + n3 + n4 + n5 + s.bound + 1024) (by omega)
  have he := eOf_four_pow (n1 + n2 + n3 + n4 + n5 + s.bound + 1024)
  generalize 4 ^ (n1 + n2 + n3 + n4 + n5 + s.bound + 1024) = n at hjn hadm hbits hmn he
  rw [← hbits] at hmn
  obtain ⟨NB, B, hB⟩ := hbase n (by omega) hadm
  obtain ⟨hwl, hA⟩ := hconv n (bits n) (by omega) hmn
  obtain ⟨A, hAb, hAeq⟩ := hA s.Gs s.πs
  have hydeg : maxDegree (yesGraph n NB B) ≤ 2 * n :=
    (hyd n (by omega) hadm NB B hB).trans (Nat.sub_le _ _)
  rcases h53 n (by omega) hadm NB B hB A hAb with ⟨π, hπ⟩ | ⟨U, π, w, hU, hw⟩
  · refine ⟨⟨Function.update s.Gs (bits n) (yesGraph n NB B), Function.update s.πs (bits n) π,
      bits n + (maEnum i).clock.eval n⟩, bits n, n, by omega, by dsimp only; omega,
      by dsimp only; omega, ?_, hbits, by omega, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro M hM
      exact ⟨Function.update_of_ne hM _ _, Function.update_of_ne hM _ _⟩
    · dsimp only
      rw [Function.update_self, he]
      exact hydeg
    · dsimp only
      rw [Function.update_self]
      exact (h39 n (by omega) hadm NB B hB).2
    · intro w hwlen
      have key := hAeq (yesGraph n NB B) π hydeg (fun k => w.getD k false)
      rw [← hwlen, take_ofFn_getD _ w (by omega)] at key
      dsimp only
      rw [← key]
      exact hπ _
  · have hle : noGraph n NB B U ≤ yesGraph n NB B := fun u v h => h.1
    have hndeg : maxDegree (noGraph n NB B U) ≤ 2 * n :=
      (maxDegree_mono _ _ hle).trans hydeg
    refine ⟨⟨Function.update s.Gs (bits n) (noGraph n NB B U), Function.update s.πs (bits n) π,
      bits n + (maEnum i).clock.eval n⟩, bits n, n, by omega, by dsimp only; omega,
      by dsimp only; omega, ?_, hbits, by omega, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro M hM
      exact ⟨Function.update_of_ne hM _ _, Function.update_of_ne hM _ _⟩
    · dsimp only
      rw [Function.update_self, he]
      exact hndeg
    · dsimp only
      rw [Function.update_self]
      exact h312 n (by omega) hadm NB B hB U hU
    · refine ⟨(List.ofFn w).take ((maEnum i).witnessLength.eval n), ?_, ?_⟩
      · simp only [List.length_take, List.length_ofFn]
        omega
      · dsimp only
        rw [← hAeq (noGraph n NB B U) π hndeg w]
        exact hw

/-! ### The diagonal sequence -/

noncomputable def seq : ℕ → St
  | 0 => ⟨fun _ => ⊥, fun _ => 1, 0⟩
  | i + 1 => Classical.choose (stage_exists i (seq i))

theorem seq_spec (i : ℕ) : ∃ m n : ℕ, (seq i).bound < m ∧ m ≤ (seq (i + 1)).bound ∧
    (maEnum i).clock.eval n ≤ (seq (i + 1)).bound ∧
    (∀ M, M ≠ m → (seq (i + 1)).Gs M = (seq i).Gs M ∧ (seq (i + 1)).πs M = (seq i).πs M) ∧
    m = mOf n ∧ 1024 ≤ n ∧ maxDegree ((seq (i + 1)).Gs m) ≤ 2 ^ eOf n ∧
    (((n : ℝ) ≤ perron ((seq (i + 1)).Gs m) ∧ ∀ w : Str, w.length = (maEnum i).witnessLength.eval n →
        (maEnum i).accept (joinedOracle (seq (i + 1)).Gs (seq (i + 1)).πs)
          (List.replicate n false) w < 2 / 3) ∨
     (perron ((seq (i + 1)).Gs m) ≤ 4 * Real.sqrt n ∧
      ∃ w : Str, w.length = (maEnum i).witnessLength.eval n ∧
        1 / 3 < (maEnum i).accept (joinedOracle (seq (i + 1)).Gs (seq (i + 1)).πs)
          (List.replicate n false) w)) :=
  Classical.choose_spec (stage_exists i (seq i))

theorem bound_succ (i : ℕ) : (seq i).bound < (seq (i + 1)).bound := by
  obtain ⟨m, n, h1, h2, -⟩ := seq_spec i
  omega

theorem bound_mono {k l : ℕ} (h : k ≤ l) : (seq k).bound ≤ (seq l).bound := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact ih.trans (bound_succ l).le

theorem le_bound (k : ℕ) : k ≤ (seq k).bound := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := bound_succ k; omega

theorem seq_agree {k l : ℕ} (h : k ≤ l) :
    ∀ M ≤ (seq k).bound, (seq l).Gs M = (seq k).Gs M ∧ (seq l).πs M = (seq k).πs M := by
  induction l, h using Nat.le_induction with
  | base => intro M _; exact ⟨rfl, rfl⟩
  | succ l hkl ih =>
    intro M hM
    obtain ⟨m, n, h1, -, -, hupd, -⟩ := seq_spec l
    have hb := bound_mono hkl
    have hne : M ≠ m := by omega
    obtain ⟨e1, e2⟩ := hupd M hne
    obtain ⟨e3, e4⟩ := ih M hM
    exact ⟨e1.trans e3, e2.trans e4⟩

noncomputable def finG : (m : ℕ) → SimpleGraph (Fin (2 ^ m)) := fun M => (seq (M + 1)).Gs M

noncomputable def finπ : (m : ℕ) → Equiv.Perm (Fin (2 ^ m)) := fun M => (seq (M + 1)).πs M

theorem fin_agree (k M : ℕ) (hM : M ≤ (seq k).bound) :
    finG M = (seq k).Gs M ∧ finπ M = (seq k).πs M := by
  unfold finG finπ
  rcases le_total k (M + 1) with h | h
  · exact seq_agree h M hM
  · obtain ⟨e1, e2⟩ := seq_agree h M (by have := le_bound (M + 1); omega)
    exact ⟨e1.symm, e2.symm⟩

theorem main : ∃ (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))), graphLang Gs ∉ MA (joinedOracle Gs πs) := by
  refine ⟨finG, finπ, ?_⟩
  rintro ⟨V, hV⟩
  obtain ⟨i, rfl⟩ := maEnum_surjective V
  obtain ⟨m, n, -, hmb, hTb, -, hm, h1024, hdeg, hgood⟩ := seq_spec i
  have hacc : ∀ w : Str, (maEnum i).accept (joinedOracle finG finπ) (List.replicate n false) w =
      (maEnum i).accept (joinedOracle (seq (i + 1)).Gs (seq (i + 1)).πs)
        (List.replicate n false) w := by
    intro w
    apply accept_congr
    intro s hs
    rw [List.length_replicate] at hs
    exact joined_local _ _ _ _ s (fun M hM => fin_agree (i + 1) M (by omega))
  subst hm
  have hG : finG (mOf n) = (seq (i + 1)).Gs (mOf n) := (fin_agree (i + 1) _ hmb).1
  have hx := hV (List.replicate n false)
  rcases hgood with ⟨hp, hw⟩ | ⟨hp, w, hwl, hw⟩
  · have hyes : List.replicate n false ∈ (graphLang finG).yes := by
      show 1024 ≤ (List.replicate n false).length ∧ _
      rw [List.length_replicate, hG]
      exact ⟨h1024, hdeg, hp⟩
    obtain ⟨w, hwl, hw2⟩ := hx.1 hyes
    rw [List.length_replicate] at hwl
    have := hw w hwl
    rw [← hacc] at this
    linarith
  · have hno : List.replicate n false ∈ (graphLang finG).no := by
      show 1024 ≤ (List.replicate n false).length ∧ _
      rw [List.length_replicate, hG]
      exact ⟨h1024, hdeg, hp⟩
    have := hx.2 hno w (by rw [List.length_replicate]; exact hwl)
    rw [hacc] at this
    linarith

end SignFreeOracle.Separation.DiagProof

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation
  SignFreeOracle.Separation.Diag in
theorem solution : ∃ (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))), graphLang Gs ∉ MA (joinedOracle Gs πs) :=
  SignFreeOracle.Separation.DiagProof.main
