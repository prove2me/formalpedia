-- Prove2me | solution 1 for AIWorkflow.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:34:11.376003+00:00
-- url     : https://prove2.me/submissions/70f922c1-b338-469a-9f73-6965118e84af

import Mathlib
import Definitions.hex_28.hex_e9.Def_AIWorkflow_LongRunData

open AIWorkflow

open RAMInstr

private abbrev Mem := ℕ → ℝ
private noncomputable abbrev addr (r : ℝ) := (⌊r⌋).toNat
private noncomputable abbrev put (s : Mem) (i : ℕ) (x : ℝ) := Function.update s i x

private structure Cmd where
  len : ℕ
  emit : ℕ → List RAMInstr
  length_eq : ∀ p, (emit p).length = len

private def line (xs : List RAMInstr) : Cmd := ⟨xs.length, fun _ => xs, fun _ => rfl⟩
private def seqC (x y : Cmd) : Cmd :=
  ⟨x.len + y.len, fun p => x.emit p ++ y.emit (p + x.len), by simp [Cmd.length_eq]⟩
private def whenGt (a b : ℕ) (x : Cmd) : Cmd :=
  ⟨1 + x.len, fun p => jumpLe a b (p + (1 + x.len)) :: x.emit (p+1),
    by simp [Cmd.length_eq, Nat.add_comm]⟩
private def loopGt (a b : ℕ) (x : Cmd) : Cmd :=
  ⟨1 + x.len + 1, fun p => jumpLe a b (p + (1 + x.len + 1)) ::
      (x.emit (p+1) ++ [jumpLe 0 0 p]), by simp [Cmd.length_eq]; omega⟩

local infixr:55 " ;; " => seqC

private def Runs (x : Cmd) (s t : Mem) (n : ℕ) : Prop :=
  ∀ (P : List RAMInstr) (p : ℕ) (r : List RAMInstr), P.drop p = x.emit p ++ r →
    ∃ j ≤ n, (ramStep P)^[j] ⟨p,s⟩ = ⟨p + x.len,t⟩

private theorem Runs.mono {x : Cmd} {s t : Mem} {n k : ℕ} (h : Runs x s t n) (e : n ≤ k) :
    Runs x s t k := by
  intro P p r hr
  obtain ⟨j,hj,step⟩ := h P p r hr
  exact ⟨j,hj.trans e,step⟩

private theorem drop_code {P r : List RAMInstr} {p : ℕ} {x : Cmd}
    (h : P.drop p = x.emit p ++ r) : P.drop (p + x.len) = r := by
  rw [← List.drop_drop, h, ← x.length_eq p, List.drop_left]

private theorem fetch {P r : List RAMInstr} {p : ℕ} {i : RAMInstr}
    (h : P.drop p = i :: r) : P[p]? = some i := by
  have h' : (P.drop p)[0]? = some i := by rw [h]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at h'
  exact h'

private theorem Runs.seq {x y : Cmd} {s t u : Mem} {n k : ℕ}
    (h : Runs x s t n) (g : Runs y t u k) : Runs (x ;; y) s u (n + k) := by
  intro P p r hr
  change P.drop p = (x.emit p ++ y.emit (p+x.len)) ++ r at hr
  rw [List.append_assoc] at hr
  obtain ⟨a,ha,ea⟩ := h P p _ hr
  obtain ⟨b,hb,eb⟩ := g P (p+x.len) r (drop_code hr)
  refine ⟨b+a, by omega, ?_⟩
  rw [Function.iterate_add_apply, ea, eb]
  simp [seqC, Nat.add_assoc]

private theorem branch {P r : List RAMInstr} {p a b z : ℕ} {s : Mem}
    (h : P.drop p = jumpLe a b z :: r) :
    ramStep P ⟨p,s⟩ = if s a ≤ s b then ⟨z,s⟩ else ⟨p+1,s⟩ := by
  simp only [ramStep, fetch h]

private theorem Runs.yes {x : Cmd} {a b : ℕ} {s t : Mem} {n : ℕ}
    (e : s b < s a) (h : Runs x s t n) : Runs (whenGt a b x) s t (n+1) := by
  intro P p r hr
  simp only [whenGt, List.cons_append] at hr
  obtain ⟨j,hj,hj'⟩ := h P (p+1) r (by rw [← List.drop_drop, hr]; rfl)
  exact ⟨j+1, by omega, by rw [Function.iterate_succ_apply, branch hr, if_neg (not_le.mpr e), hj']; simp [whenGt,Nat.add_assoc]⟩

private theorem Runs.no {x : Cmd} {a b : ℕ} {s : Mem} (e : s a ≤ s b) :
    Runs (whenGt a b x) s s 1 := by
  intro P p r hr
  simp only [whenGt, List.cons_append] at hr
  exact ⟨1, le_rfl, by rw [Function.iterate_one, branch hr, if_pos e]; rfl⟩

private theorem Runs.stop {x : Cmd} {a b : ℕ} {s : Mem} (e : s a ≤ s b) :
    Runs (loopGt a b x) s s 1 := by
  intro P p r hr
  simp only [loopGt, List.cons_append] at hr
  exact ⟨1, le_rfl, by rw [Function.iterate_one, branch hr, if_pos e]; rfl⟩

private theorem Runs.more {x : Cmd} {a b : ℕ} {s t u : Mem} {n k : ℕ}
    (e : s b < s a) (h : Runs x s t n) (g : Runs (loopGt a b x) t u k) :
    Runs (loopGt a b x) s u (n+k+2) := by
  intro P p r hr
  obtain ⟨j,hj,ej⟩ := g P p r hr
  simp only [loopGt, List.cons_append,List.append_assoc] at hr
  have cut : P.drop (p+1) = x.emit (p+1) ++ (jumpLe 0 0 p :: r) := by
    rw [← List.drop_drop,hr]; rfl
  obtain ⟨i,hi,ei⟩ := h P (p+1) _ cut
  have back : P.drop (p + 1 + x.len) = jumpLe 0 0 p :: r := drop_code cut
  refine ⟨j + (1 + (i+1)), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      Function.iterate_succ_apply, branch hr, if_neg (not_le.mpr e), ei, branch back, if_pos le_rfl, ej]

private noncomputable def stepMem (i : RAMInstr) (s : Mem) : Mem :=
  match i with
  | .const d q => put s d q
  | .add d a b => put s d (s a + s b)
  | .sub d a b => put s d (s a - s b)
  | .mul d a b => put s d (s a * s b)
  | .div d a b => put s d (s a / s b)
  | .log d a => put s d (Real.log (s a))
  | .floor d a => put s d (⌊s a⌋ : ℤ)
  | .load d a => put s d (s (addr (s a)))
  | .store a b => put s (addr (s a)) (s b)
  | _ => s

private def straight : RAMInstr → Bool
  | .jumpLe .. | .halt => false
  | _ => true

private theorem linear_run (xs : List RAMInstr) (ok : xs.all straight = true) (s : Mem) :
    Runs (line xs) s (xs.foldl (fun t i => stepMem i t) s) xs.length := by
  induction xs generalizing s with
  | nil =>
    intro P p r _
    exact ⟨0,le_rfl,rfl⟩
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    intro P p r h
    change P.drop p = i :: (is ++ r) at h
    have e : ramStep P ⟨p,s⟩ = ⟨p+1, stepMem i s⟩ := by
      have hi := ok.1
      have hfetch := fetch h
      cases i <;> simp only [straight, Bool.false_eq_true, ramStep, hfetch, stepMem, put, addr] at hi ⊢ <;> contradiction
    obtain ⟨n,hn,en⟩ := ih ok.2 (stepMem i s) P (p+1) r (by rw [← List.drop_drop,h]; rfl)
    refine ⟨n+1,Nat.succ_le_succ hn,?_⟩
    rw [Function.iterate_succ_apply,e,en]
    simp [line,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem halt_run {x : Cmd} {s t : Mem} {n : ℕ} (h : Runs x s t n)
    {T : ℝ} (ht : (n:ℝ) ≤ T) {post : Mem → Prop} (hp : post t) :
    RAMHaltsWithin (x.emit 0) s T post := by
  obtain ⟨j,hj,ej⟩ := h (x.emit 0) 0 [] (by simp)
  refine ⟨j, le_trans (Nat.cast_le.mpr hj) ht, ?_⟩
  unfold ramRun
  rw [ej]
  exact ⟨Or.inl (List.getElem?_eq_none (by simp [Cmd.length_eq])), hp⟩

@[simp] private theorem addr_nat (i : ℕ) : addr (i:ℝ) = i := by simp [addr]
private theorem addr_eq {x : ℝ} {i : ℕ} (h : x = (i:ℝ)) : addr x = i := by rw [h,addr_nat]

private theorem put_eq (s : Mem) (i : ℕ) (x : ℝ) : put s i x i = x := Function.update_self _ _ _
private theorem put_ne {s : Mem} {i j : ℕ} {x : ℝ} (h : j ≠ i) : put s i x j = s j :=
  Function.update_of_ne h _ _

private def initCode : Cmd :=
  (((((((line [.add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0] ;;
  line [.store 0 1, .add 0 0 0]) ;;
  line [.store 0 2, .add 0 0 0]) ;;
  line [.store 0 3, .add 0 0 0]) ;;
  line [.store 0 4, .add 0 0 0]) ;;
  line [.store 0 5, .add 0 0 0]) ;;
  line [.store 0 6, .add 0 0 0]) ;;
  line [.const 1 4096, .div 0 0 1, .const 1 1, .const 2 6, .const 3 8, .mul 3 0 3, .const 4 48])
private def copyIn := line [.load 6 3, .add 5 3 4, .store 5 6, .sub 3 3 1]
private def restoreCode : Cmd :=
  ((((((line [.const 5 64, .mul 5 5 0] ;;
  line [.load 49 5, .add 5 5 5]) ;;
  line [.load 50 5, .add 5 5 5]) ;;
  line [.load 51 5, .add 5 5 5]) ;;
  line [.load 52 5, .add 5 5 5]) ;;
  line [.load 53 5, .add 5 5 5]) ;;
  line [.load 54 5, .add 5 5 5])
private def prepare := initCode ;; loopGt 3 2 copyIn ;; restoreCode

variable {m : ℕ}

private theorem save_run (s : Mem) (a k : ℕ) (hs : s 0 = (k:ℝ)) (hk : 0 < k) :
    Runs (line [.store 0 a,.add 0 0 0]) s (put (put s k (s a)) 0 ((2*k:ℕ):ℝ)) 2 := by
  have run := linear_run [.store 0 a, .add 0 0 0] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne, hs, addr_nat] at run
  have e : (k:ℝ) + k = ((2*k:ℕ):ℝ) := by push_cast; ring
  rw [e] at run
  exact run

private theorem restore_run (s : Mem) (a k : ℕ) (hs : s 5 = (k:ℝ)) (ha : a ≠ 5) :
    Runs (line [.load a 5,.add 5 5 5]) s (put (put s a (s k)) 5 ((2*k:ℕ):ℝ)) 2 := by
  have run := linear_run [.load a 5, .add 5 5 5] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne, hs, addr_nat] at run
  have e : (k:ℝ) + k = ((2*k:ℕ):ℝ) := by push_cast; ring
  rw [e] at run
  exact run

private structure Invariant (src s : Mem) (m k : ℕ) : Prop where
  size : s 0 = m
  one : s 1 = 1
  six : s 2 = 6
  atK : s 3 = k
  offset : s 4 = 48
  saved : s (64*m) = src 1 ∧ s (128*m) = src 2 ∧ s (256*m) = src 3 ∧ s (512*m) = src 4 ∧ s (1024*m) = src 5 ∧ s (2048*m) = src 6
  low : ∀ i, 6 < i → i ≤ k → s i = src i
  high : ∀ i, k < i → i ≤ 8*m → s (48+i) = src i

private theorem config_run (s : Mem) (m : ℕ) (h0 : s 0 = ((4096*m:ℕ):ℝ)) :
    Runs (line [.const 1 4096, .div 0 0 1, .const 1 1, .const 2 6, .const 3 8, .mul 3 0 3, .const 4 48]) s
      (put (put (put (put (put (put (put s 1 4096) 0 m) 1 1) 2 6) 3 8) 3 ((8*m:ℕ):ℝ)) 4 48) 7 := by
  have run := linear_run [.const 1 4096, .div 0 0 1, .const 1 1, .const 2 6, .const 3 8, .mul 3 0 3, .const 4 48] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne,h0] at run
  have e : ((4096*m:ℕ):ℝ) / 4096 = (m:ℝ) := by push_cast; ring
  have f : (m:ℝ)*8 = ((8*m:ℕ):ℝ) := by push_cast; ring
  norm_num only [Rat.cast_ofNat, Rat.cast_one, e, f] at run
  exact run

private theorem init_run (s : Mem) (hm : 0 < m) (hs : s 0 = m) :
    ∃ t, Runs initCode s t 25 ∧ Invariant s t m (8*m) := by
  have run := linear_run [.add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne, hs] at run
  have r0 := run
  have r1 := r0.seq (save_run _ 1 (64*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r2 := r1.seq (save_run _ 2 (128*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r3 := r2.seq (save_run _ 3 (256*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r4 := r3.seq (save_run _ 4 (512*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r5 := r4.seq (save_run _ 5 (1024*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r6 := r5.seq (save_run _ 6 (2048*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have result := r6.seq (config_run _ m (by simp only [put_eq]; push_cast; ring))
  refine ⟨_, result, ?_⟩
  constructor
  · simp (disch := omega) only [put_eq, put_ne]
  · simp (disch := omega) only [put_eq, put_ne]
  · simp (disch := omega) only [put_eq, put_ne]
  · simp (disch := omega) only [put_eq, put_ne]
  · simp (disch := omega) only [put_eq, put_ne]
  · simp (disch := omega) only [put_eq, put_ne]; simp
  · intro i hi hj; simp (disch := omega) only [put_eq, put_ne]
  · intro i hi hj; omega

private theorem copy_in (src s : Mem) (hm : 0 < m) (k : ℕ) (hk : k ≤ 8*m)
    (h : Invariant src s m k) :
    ∃ t, Runs (loopGt 3 2 copyIn) s t (6*k+1) ∧ t 0 = m ∧
      (t (64*m) = src 1 ∧ t (128*m) = src 2 ∧ t (256*m) = src 3 ∧ t (512*m) = src 4 ∧ t (1024*m) = src 5 ∧ t (2048*m) = src 6) ∧
      ∀ i, 6 < i → i ≤ 8*m → t (48+i) = src i := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases h6 : 6 < k
    · have e : s 2 < s 3 := by rw [h.atK,h.six]; exact_mod_cast h6
      have ea : (k:ℝ) + 48 = ((48+k:ℕ):ℝ) := by push_cast; ring
      have eb : (k:ℝ) - 1 = ((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have run := linear_run [.load 6 3, .add 5 3 4, .store 5 6, .sub 3 3 1] rfl s
      simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
      simp (disch := omega) only [put_eq, put_ne, h.atK,h.one,h.offset,ea,eb,addr_nat] at run
      let t := put (put (put (put s 6 (s k)) 5 ((48+k:ℕ):ℝ)) (48+k) (s k)) 3 ((k-1:ℕ):ℝ)
      have ht : Invariant src t m (k-1) := by
        constructor
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.size
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.one
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.six
        · unfold t; simp (disch := omega) only [put_eq, put_ne]
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.offset
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.saved
        · intro i hi hj; unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.low i hi (by omega)
        · intro i hi hj; unfold t
          by_cases eq : i = k
          · subst i; simp (disch := omega) only [put_eq, put_ne]; exact h.low k h6 le_rfl
          · simp (disch := omega) only [put_eq, put_ne]; exact h.high i (by omega) hj
      obtain ⟨u,hu,post⟩ := ih (k-1) (by omega) t (by omega) ht
      exact ⟨u, (Runs.more e (show Runs copyIn s t 4 from run) hu).mono (by omega), post⟩
    · exact ⟨s, (Runs.stop (by rw [h.atK,h.six]; exact_mod_cast le_of_not_gt h6)).mono
        (by omega), h.size,h.saved, fun i hi => h.high i (by omega)⟩

private theorem restore_code (src s : Mem) (hm : 0 < m) (hs : s 0 = (m:ℝ))
    (saved : s (64*m) = src 1 ∧ s (128*m) = src 2 ∧ s (256*m) = src 3 ∧ s (512*m) = src 4 ∧ s (1024*m) = src 5 ∧ s (2048*m) = src 6)
    (high : ∀ i, 6 < i → i ≤ 8*m → s (48+i) = src i) :
    ∃ t, Runs restoreCode s t 14 ∧ t 0 = m ∧ ∀ i, 1 ≤ i → i ≤ 8*m → t (48+i) = src i := by
  have run := linear_run [.const 5 64, .mul 5 5 0] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne,hs] at run
  norm_num only [Rat.cast_ofNat] at run
  have r0 := run
  have r1 := r0.seq (restore_run _ 49 (64*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r2 := r1.seq (restore_run _ 50 (128*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r3 := r2.seq (restore_run _ 51 (256*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r4 := r3.seq (restore_run _ 52 (512*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r5 := r4.seq (restore_run _ 53 (1024*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r6 := r5.seq (restore_run _ 54 (2048*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  refine ⟨_, r6, ?_, ?_⟩
  · simp (disch := omega) only [put_eq, put_ne]; exact hs
  · intro i hi hj
    by_cases e : 6 < i
    · simp (disch := omega) only [put_eq, put_ne]; exact high i e hj
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := saved
      interval_cases i <;> simp (disch := omega) only [put_eq,put_ne,s1,s2,s3,s4,s5,s6, Nat.reduceAdd]

private theorem prepare_run (s : Mem) (hm : 0 < m) (hs : s 0 = (m:ℝ)) :
    ∃ t, Runs prepare s t (48*m+40) ∧ t 0 = m ∧ ∀ i, 1 ≤ i → i ≤ 8*m → t (48+i) = s i := by
  obtain ⟨u,h1,h2⟩ := init_run s hm hs
  obtain ⟨v,h3,h4,h5,h6⟩ := copy_in s u hm _ le_rfl h2
  obtain ⟨t,h7,h8⟩ := restore_code s v hm h4 h5 h6
  exact ⟨t, (h1.seq (h3.seq h7)).mono (by omega),h8⟩

private def outBase (m : ℕ) := 50+3*m
private def copyOut := line [.add 5 3 4, .load 6 5, .store 3 6, .sub 3 3 1]
private def finishCode := line [.const 1 1, .const 2 6, .const 3 0, .add 3 3 0] ;; loopGt 3 2 copyOut ;; line [.const 0 1, .add 6 4 0, .load 1 6, .add 6 6 0, .load 2 6, .add 6 6 0, .load 3 6, .add 6 6 0, .load 4 6, .add 6 6 0, .load 5 6, .add 6 6 0, .load 6 6]

private structure OutInv (word s : Mem) (m k : ℕ) : Prop where
  one : s 1 = 1
  six : s 2 = 6
  atK : s 3 = k
  offset : s 4 = (outBase m:ℝ)
  low : ∀ i, 1 ≤ i → i ≤ k → s (outBase m+i) = word i
  high : ∀ i, k < i → i ≤ m → s i = word i

private theorem copy_out (word s : Mem) (k : ℕ) (hk : k ≤ m) (hmin : 6 ≤ k ∨ k = m) (h : OutInv word s m k) :
    ∃ t, Runs (loopGt 3 2 copyOut) s t (6*k+1) ∧ t 4 = (outBase m:ℝ) ∧
      (∀ i, 1 ≤ i → i ≤ m → i ≤ 6 → t (outBase m+i) = word i) ∧
      ∀ i, 6 < i → i ≤ m → t i = word i := by
  have big : m + 6 < outBase m := by unfold outBase; omega
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases h6 : 6 < k
    · have e : s 2 < s 3 := by rw [h.atK,h.six]; exact_mod_cast h6
      have ea : (k:ℝ) + outBase m = ((outBase m+k:ℕ):ℝ) := by push_cast; ring
      have eb : (k:ℝ) - 1 = ((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have run := linear_run [.add 5 3 4, .load 6 5, .store 3 6, .sub 3 3 1] (by decide) s
      simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
      simp (disch := omega) only [put_eq, put_ne, h.atK,h.one,h.offset,ea,eb,addr_nat] at run
      let t := put (put (put (put s 5 ((outBase m+k:ℕ):ℝ)) 6 (s (outBase m+k))) k (s (outBase m+k))) 3 ((k-1:ℕ):ℝ)
      have ht : OutInv word t m (k-1) := by
        constructor
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.one
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.six
        · unfold t; simp (disch := omega) only [put_eq, put_ne]
        · unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.offset
        · intro i hi hj; unfold t; simp (disch := omega) only [put_eq, put_ne]; exact h.low i hi (by omega)
        · intro i hi hj; unfold t
          by_cases eq : i = k
          · subst i; simp (disch := omega) only [put_eq, put_ne]; exact h.low k (by omega) le_rfl
          · simp (disch := omega) only [put_eq, put_ne]; exact h.high i (by omega) hj
      obtain ⟨u,hu,post⟩ := ih (k-1) (by omega) t (by omega) (by omega) ht
      exact ⟨u, (Runs.more e (show Runs copyOut s t 4 from run) hu).mono (by omega), post⟩
    · have kmin : ∀ i, 1 ≤ i → i ≤ m → i ≤ 6 → s (outBase m + i) = word i := by
        intro i hi hm hi6
        exact h.low i hi (by omega)
      exact ⟨s, (Runs.stop (by rw [h.atK,h.six]; exact_mod_cast le_of_not_gt h6)).mono
        (by omega), h.offset,kmin, fun i hi => h.high i (by omega)⟩

private theorem last_six (s : Mem) (h4 : s 4 = (outBase m:ℝ)) :
    ∃ t, Runs (line [.const 0 1, .add 6 4 0, .load 1 6, .add 6 6 0, .load 2 6, .add 6 6 0, .load 3 6, .add 6 6 0, .load 4 6, .add 6 6 0, .load 5 6, .add 6 6 0, .load 6 6]) s t 13 ∧
      (∀ i, 1 ≤ i → i ≤ 6 → t i = s (outBase m+i)) ∧ ∀ i, 6 < i → t i = s i := by
  have big : 6 < outBase m := by unfold outBase; omega
  have e0 : ((outBase m):ℝ) + 1 = ((outBase m + 1:ℕ):ℝ) := by push_cast; ring
  have e1 : ((outBase m + 1:ℕ):ℝ) + 1 = ((outBase m + 2:ℕ):ℝ) := by push_cast; ring
  have e2 : ((outBase m + 2:ℕ):ℝ) + 1 = ((outBase m + 3:ℕ):ℝ) := by push_cast; ring
  have e3 : ((outBase m + 3:ℕ):ℝ) + 1 = ((outBase m + 4:ℕ):ℝ) := by push_cast; ring
  have e4 : ((outBase m + 4:ℕ):ℝ) + 1 = ((outBase m + 5:ℕ):ℝ) := by push_cast; ring
  have e5 : ((outBase m + 5:ℕ):ℝ) + 1 = ((outBase m + 6:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.const 0 1, .add 6 4 0, .load 1 6, .add 6 6 0, .load 2 6, .add 6 6 0, .load 3 6, .add 6 6 0, .load 4 6, .add 6 6 0, .load 5 6, .add 6 6 0, .load 6 6] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne, h4,Rat.cast_one,e0,e1,e2,e3,e4,e5,addr_nat] at run
  refine ⟨_,run,?_,?_⟩
  · intro i hi hj
    interval_cases i <;> simp (disch := omega) only [put_eq, put_ne]
  · intro i hi; simp (disch := omega) only [put_eq, put_ne]

private theorem finish_run (s word : Mem) (hs : s 0 = (m:ℝ)) (h4 : s 4 = (outBase m:ℝ))
    (hword : ∀ i, 1 ≤ i → i ≤ m → s (outBase m+i) = word i) :
    ∃ t, Runs finishCode s t (6*m+18) ∧ ∀ i, 1 ≤ i → i ≤ m → t i = word i := by
  have big : 6 < outBase m := by unfold outBase; omega
  have run := linear_run [.const 1 1, .const 2 6, .const 3 0, .add 3 3 0] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne, hs,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero,zero_add] at run
  let u := put (put (put (put s 1 1) 2 6) 3 0) 3 m
  have hu : OutInv word u m m := by
    constructor
    · unfold u; simp (disch := omega) only [put_eq, put_ne]
    · unfold u; simp (disch := omega) only [put_eq, put_ne]
    · unfold u; simp (disch := omega) only [put_eq, put_ne]
    · unfold u; simp (disch := omega) only [put_eq, put_ne]; exact h4
    · intro i hi hj; unfold u; simp (disch := omega) only [put_eq, put_ne]; exact hword i hi hj
    · intro i hi hj; omega
  obtain ⟨v,hv,off,low,high⟩ := copy_out word u m le_rfl (Or.inr rfl) hu
  obtain ⟨t,ht,a,b⟩ := last_six v off
  refine ⟨t,(run.seq (hv.seq ht)).mono (by omega), ?_⟩
  intro i hi hj
  rcases le_or_gt i 6 with h|h
  · exact (a i hi h).trans (low i hi hj h)
  · exact (b i h).trans (high i h hj)

open Finset

namespace LRProof

private inductive Path {m : ℕ} : ℕ → ℕ → List (Task m) → Prop where
  | nil (k : ℕ) : Path k k []
  | cons (t : Task m) {j : ℕ} {ts : List (Task m)} (p : Path (t.finish.val+1) j ts) :
      Path t.start.val j (t :: ts)

private theorem Path.le {a b : ℕ} {ts : List (Task m)} (p : Path a b ts) : a ≤ b := by
  induction p with
  | nil => exact le_rfl
  | cons t _ ih => have := t.start_le_finish; omega

private theorem Path.lt {a b : ℕ} {ts : List (Task m)} (p : Path a b ts) (h : ts ≠ []) : a < b := by
  cases p with
  | nil => contradiction
  | cons t p => have := t.start_le_finish; have := p.le; omega

private theorem Path.append {a b c : ℕ} {s t : List (Task m)} (p : Path a b s) (q : Path b c t) :
    Path a c (s ++ t) := by
  induction p with
  | nil => exact q
  | cons u _ ih => exact .cons u (ih q)

private theorem split_path {a b : ℕ} {s t : List (Task m)} (p : Path a b (s ++ t)) :
    ∃ j, Path a j s ∧ Path j b t := by
  induction s generalizing a with
  | nil => exact ⟨a,.nil _,p⟩
  | cons u s ih =>
    simp only [List.cons_append] at p
    cases p with
    | cons _ tail =>
      obtain ⟨j,l,r⟩ := ih tail
      exact ⟨j,.cons u l,r⟩

private theorem path_segment (W : Workflow m) {a b : ℕ} {ts : List (Task m)} (p : Path a b ts) (e : m = b) :
    (a = m ∧ ts = []) ∨ ∃ t rest, ts = t :: rest ∧ t.start.val = a ∧
      ConsecutiveTasks ts ∧ ts.getLast?.map Task.finish = some W.last := by
  induction p with
  | nil => exact .inl ⟨e.symm,rfl⟩
  | cons u _ ih =>
    right
    rcases ih e with ⟨h,rfl⟩ | ⟨v,rest,rfl,h,c,l⟩
    · exact ⟨u,[],rfl,rfl,.single u,by simp [show u.finish = W.last from Fin.ext (by simp [Workflow.last]; omega)]⟩
    · exact ⟨u,v::rest,rfl,rfl,.cons u v rest h.symm c,by simpa using l⟩

private theorem strategy_path (W : Workflow m) {ts : List (Task m)} (h : IsStrategy W ts) :
    Path 0 m ts := by
  obtain ⟨hc,ha,hb⟩ := h
  have suff : ∀ (l : List (Task m)), ConsecutiveTasks l →
      ∀ k, l.head?.map (fun t => t.start.val) = some k → l.getLast?.map Task.finish = some W.last →
      Path k m l := by
    intro l hl
    induction hl with
    | single t =>
      intro k hk he
      simp at hk he
      subst k
      have e : t.finish.val + 1 = m := by rw [he]; simp [Workflow.last]; have := W.nonempty; omega
      exact .cons t (by rw [e]; exact .nil _)
    | cons t u rest adj _ ih =>
      intro k hk he
      simp at hk
      subst k
      have p := ih u.start.val rfl (by simpa using he)
      rw [← adj] at p
      exact .cons t p
  refine suff ts hc 0 ?_ hb
  simpa [Option.map_map, Function.comp_def, Workflow.first] using congrArg (Option.map Fin.val) ha

private theorem path_mem {a b : ℕ} {ts : List (Task m)} (p : Path a b ts) {t : Task m} (h : t ∈ ts) :
    a ≤ t.start.val ∧ t.finish.val < b ∧ (ts.getLast? = some t ↔ t.finish.val+1=b) := by
  induction p with
  | nil => simp at h
  | @cons u j rest p ih =>
    have le := u.start_le_finish
    have le' := p.le
    rcases List.mem_cons.mp h with eq|mem
    · subst t
      refine ⟨le_rfl,by omega,?_⟩
      cases rest with
      | nil =>
        have e : ∀ a b, Path (m := m) a b [] → a = b := by intro a b h; cases h; rfl
        simp [e _ _ p]
      | cons v rest =>
        have lt := p.lt (by simp)
        have diff : (v::rest).getLast? ≠ some u := by
          intro e
          have hm : u ∈ v :: rest := by
            rw [List.getLast?_eq_getLast (by simp)] at e
            rw [← Option.some.inj e]
            exact List.getLast_mem _
          have := (ih hm).1
          omega
        simpa [diff] using (show ¬ u.finish.val+1 = j by omega)
    · obtain ⟨l,r,e⟩ := ih mem
      have hn : rest ≠ [] := by rintro rfl; simp at mem
      exact ⟨by omega,r,by cases rest <;> simp_all⟩

private theorem path_last (W : Workflow m) {a b : ℕ} {ts : List (Task m)} (p : Path a b ts)
    (h : ts ≠ []) : ∃ t, ts.getLast? = some t ∧ t.finish.val+1 = b := by
  exact ⟨ts.getLast h,List.getLast?_eq_getLast h,
    (path_mem p (List.getLast_mem h)).2.2.mp (List.getLast?_eq_getLast h)⟩

private noncomputable def fee {W : Workflow m} (L : LongRunData W) (j : ℕ) :=
  if h : j-1 < m then L.handoffTime ⟨j-1,h⟩ else 0

private theorem fee_eq {W : Workflow m} (L : LongRunData W) {i j : ℕ} {ts : List (Task m)}
    (p : Path i j ts) (h : ts ≠ []) : jobHandoff L ts = fee L j := by
  obtain ⟨t,e,rfl⟩ := path_last W p h
  simp [jobHandoff,e,fee]

private noncomputable def singleCost {W : Workflow m} (L : LongRunData W) (ts : List (Task m)) :=
  jobSkill L ts * (jobTaskTime W ts + jobHandoff L ts)

private noncomputable def totalCost {W : Workflow m} (L : LongRunData W) (js : List (List (Task m))) :=
  (js.map (singleCost L)).sum

private theorem total_eq {W : Workflow m} (L : LongRunData W) {i : ℕ} {js : List (List (Task m))}
    (p : Path i m js.flatten) (ne : ∀ u ∈ js, u ≠ []) : totalCost L js = longRunCost W L js := by
  induction js generalizing i with
  | nil => simp [totalCost,longRunCost]
  | cons u js ih =>
    cases js with
    | nil =>
      have pu : Path i m u := by simpa using p
      have hh : jobHandoff L u = 0 := by
        obtain ⟨t,e,h⟩ := path_last W pu (ne u (by simp))
        have ht : t.finish = W.last := Fin.ext (by simp [Workflow.last]; omega)
        simp [jobHandoff,e,ht,L.final_handoff]
      simp [totalCost,longRunCost,singleCost,finalJobCost,hh]
    | cons v rest =>
      rw [List.flatten_cons] at p
      obtain ⟨j,_,q⟩ := split_path p
      rw [longRunCost, ← ih q (fun t h => ne _ (by simp [h]))]
      simp [totalCost,singleCost,nonfinalJobCost,add_comm]

private theorem skill_nn {W : Workflow m} (L : LongRunData W) (t : Task m) : 0 ≤ taskSkill L t := by
  unfold taskSkill; split
  · exact L.verifySkill_nonneg _
  · exact L.manualSkill_nonneg _

private theorem time_nn (W : Workflow m) (t : Task m) : 0 ≤ taskTime W t := by
  unfold taskTime
  split
  · exact div_nonneg (W.verifyTime_pos _).le (prod_nonneg fun i _ => (W.success_pos i).le)
  · exact W.manualTime_nonneg _

private theorem fee_nn {W : Workflow m} (L : LongRunData W) (ts : List (Task m)) : 0 ≤ jobHandoff L ts := by
  unfold jobHandoff; split
  · exact le_rfl
  · exact L.handoffTime_nonneg _

private theorem job_nn {W : Workflow m} (L : LongRunData W) (ts : List (Task m)) :
    0 ≤ jobSkill L ts ∧ 0 ≤ jobTaskTime W ts := by
  induction ts with
  | nil => simp [jobSkill,jobTaskTime]
  | cons t ts ih => exact ⟨add_nonneg (skill_nn L t) ih.1, add_nonneg (time_nn W t) ih.2⟩

private theorem cost_nn {W : Workflow m} (L : LongRunData W) (ts : List (Task m)) :
    0 ≤ singleCost L ts := mul_nonneg (job_nn L ts).1 (add_nonneg (job_nn L ts).2 (fee_nn L ts))

private theorem total_nn {W : Workflow m} (L : LongRunData W) (js : List (List (Task m))) :
    0 ≤ totalCost L js := by
  induction js with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (cost_nn L t) ih

private theorem manual_list {W : Workflow m} (L : LongRunData W) {B : ℝ}
    (hb : 0 < B) (h : CostsBounded W L B) (k : ℕ) (hk : k ≤ m) :
    ∃ ts, Path k m ts ∧ jobSkill L ts ≤ ((m-k:ℕ):ℝ) * B ∧ jobTaskTime W ts ≤ ((m-k:ℕ):ℝ) * B := by
  rcases hk.eq_or_lt with eq|lt
  · subst k; exact ⟨[],.nil _,by simp [jobSkill],by simp [jobTaskTime]⟩
  let i : Fin m := ⟨k,lt⟩
  let t : Task m := ⟨i,i,le_rfl,false,fun _ => rfl⟩
  obtain ⟨ts,p,x,y⟩ := manual_list L hb h (k+1) lt
  have r : ((m-k:ℕ):ℝ) = ((m-(k+1):ℕ):ℝ) + 1 := by rw [show m-k = m-(k+1)+1 by omega]; push_cast; rfl
  refine ⟨t::ts,.cons t p,?_,?_⟩
  · change L.manualSkill i + jobSkill L ts ≤ _
    rw [r]; linarith [(h.2.2.1 i).2]
  · change W.manualTime i + jobTaskTime W ts ≤ _
    rw [r]; linarith [(h.1 i).2]
termination_by m-k

private theorem opt_bound {W : Workflow m} (L : LongRunData W) {B opt : ℝ} (hb : 0 < B)
    (h : CostsBounded W L B) (ho : IsLongRunMinimum W L opt) : opt ≤ ((m:ℝ)*B)^2 := by
  obtain ⟨ts,p,x,y⟩ := manual_list L hb h 0 (Nat.zero_le _)
  have strat : IsStrategy W ts := by
    rcases path_segment W p rfl with ⟨e,_⟩ | ⟨u,rest,rfl,he,hc,hl⟩
    · have := W.nonempty; omega
    · exact ⟨hc,by simp [show u.start = W.first from Fin.ext he],hl⟩
  have ne : ts ≠ [] := by intro e; subst ts; simp [IsStrategy] at strat
  have hopt := ho.2 ts [ts] strat ⟨by simp,by simpa,by simp⟩
  rw [longRunCost,finalJobCost] at hopt
  simp only [Nat.sub_zero] at x y
  rw [sq]
  exact hopt.trans (mul_le_mul x y (job_nn L ts).2 (by positivity))

private theorem lower_task {W : Workflow m} (L : LongRunData W) {B : ℝ} (hb : 0 < B)
    (h : CostsBounded W L B) (t : Task m) :
    1 / B ≤ taskSkill L t ∧ 1 / B ≤ taskTime W t := by
  cases e : t.ai with
  | false => simpa [taskSkill,taskTime,e] using And.intro (h.2.2.1 t.start).1 (h.1 t.start).1
  | true =>
    have cp : 0 < chainSuccess W t := prod_pos fun i _ => W.success_pos i
    have cl : chainSuccess W t ≤ 1 := prod_le_one (fun i _ => (W.success_pos i).le) (fun i _ => W.success_le_one i)
    simp only [taskSkill,taskTime,e,↓reduceIte]
    refine ⟨(h.2.2.2.1 _).1, (le_div_iff₀ cp).mpr ?_⟩
    exact (mul_le_of_le_one_right (by positivity) cl).trans (h.2.1 _).1

private theorem lower_job {W : Workflow m} (L : LongRunData W) {B : ℝ} (hb : 0 < B)
    (h : CostsBounded W L B) {ts : List (Task m)} (ne : ts ≠ []) :
    1/B ≤ jobSkill L ts ∧ 1/B ≤ jobTaskTime W ts + jobHandoff L ts := by
  cases ts with
  | nil => contradiction
  | cons u rest =>
    obtain ⟨x,y⟩ := lower_task L hb h u
    exact ⟨x.trans (le_add_of_nonneg_right (job_nn L rest).1),
      (y.trans (le_add_of_nonneg_right (job_nn L rest).2)).trans (le_add_of_nonneg_right (fee_nn _ _))⟩

private noncomputable def count (U ε : ℝ) : ℕ := ⌊8 * Real.log U / Real.log (1+ε)⌋₊ + 1
private noncomputable def weight (U ε : ℝ) (n : ℕ) := 1 / U^4 * (1+ε)^n
private noncomputable def estimate (a x : ℝ) := x^2 / (4*a)

private theorem count_le {U ε : ℝ} (hu : 1 ≤ U) (he : 0 < ε) :
    (count U ε:ℝ) ≤ 17 * accuracyFactor ε * complexityLog U := by
  have hp := Real.log_pos (show 1 < 1+ε by linarith)
  have nn := Real.log_nonneg hu
  have ha : 1 ≤ accuracyFactor ε := le_max_left _ _
  have hc : 1 ≤ complexityLog U := le_max_left _ _
  have prod : 1 ≤ accuracyFactor ε * complexityLog U := one_le_mul_of_one_le_of_one_le ha hc
  have ae : 1 ≤ accuracyFactor ε * ε := by
    rw [← div_le_iff₀ he,one_div]
    exact le_max_right _ _
  have hl : 1 ≤ 2 * accuracyFactor ε * Real.log (1+ε) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg he.le) (by linarith))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ha he.le]
  have b : 8 * Real.log U / Real.log (1+ε) ≤ 16 * accuracyFactor ε * complexityLog U := by
    rw [div_le_iff₀ hp]
    have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ complexityLog U by linarith)
    linarith [show Real.log U ≤ complexityLog U from le_max_right _ _]
  unfold count
  push_cast
  linarith [Nat.floor_le (show 0 ≤ 8 * Real.log U / Real.log (1+ε) by positivity)]

private theorem grid_hi {U ε : ℝ} (hu : 1 ≤ U) (he : 0 < ε) : U^4 < weight U ε (count U ε) := by
  have hp := Real.log_pos (show 1 < 1+ε by linarith)
  have up : 0 < U := by linarith
  have h : 8 * Real.log U / Real.log (1+ε) < (count U ε:ℝ) := by
    unfold count; push_cast; exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hp] at h
  have hh : U^8 < (1+ε)^(count U ε) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow, Real.log_pow]
    norm_num; exact h
  unfold weight
  rw [one_div, lt_inv_mul_iff₀ (by positivity)]
  rw [← pow_add]
  exact hh

private theorem ratio_aux {x y U B : ℝ} (hb : 0 < B) (hU : B ≤ U)
    (hx : 1/B ≤ x) (hxy : x*y ≤ U^2) : y ≤ U^4*x := by
  have xp := (one_div_pos.mpr hb).trans_le hx
  have up := hb.trans_le hU
  have h1 : 1 ≤ U*x := by rw [mul_comm]; exact (div_le_iff₀ up).mp ((one_div_le_one_div_of_le hb hU).trans hx)
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 2)) (sq_nonneg U)
  apply le_of_mul_le_mul_left _ xp
  nlinarith only [hxy, h2]

private theorem grid_point {U ε B x y : ℝ} (hu : 1 ≤ U) (hb : 0 < B) (hU : B ≤ U) (he : 0 < ε)
    (hx : 1/B ≤ x) (hy : 1/B ≤ y) (hxy : x*y ≤ U^2) :
    ∃ n < count U ε, estimate (weight U ε n) (weight U ε n * x + y) ≤ (1+ε)*(x*y) := by
  have up := hb.trans_le hU
  have xp := (one_div_pos.mpr hb).trans_le hx
  have yp := (one_div_pos.mpr hb).trans_le hy
  have high := (ratio_aux hb hU hx hxy).trans_lt (mul_lt_mul_of_pos_right (grid_hi hu he) xp)
  have low : weight U ε 0 * x ≤ y := by
    simp only [weight,pow_zero,mul_one,one_div]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact ratio_aux hb hU hy (by rwa [mul_comm])
  have ex : ∃ n : ℕ, y < weight U ε n * x := ⟨_,high⟩
  let k := Nat.find ex
  have hk : y < weight U ε k * x := Nat.find_spec ex
  have kn : k ≤ count U ε := Nat.find_min' ex high
  have kz : k ≠ 0 := by rintro h; rw [h] at hk; linarith
  let n := k-1
  have eq : k = n+1 := by unfold n; omega
  have le : weight U ε n * x ≤ y := le_of_not_gt (Nat.find_min ex (show n < k by omega))
  have lt : y < weight U ε n * x * (1+ε) := by
    rw [eq] at hk
    simpa [weight,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hk
  refine ⟨n,by omega,?_⟩
  have wp : 0 < weight U ε n := by unfold weight; positivity
  unfold estimate
  rw [div_le_iff₀ (by positivity)]
  have h1 : (weight U ε n * x + y)^2 ≤ (2*y)^2 := by gcongr; linarith
  nlinarith only [h1, mul_lt_mul_of_pos_right lt yp]

private noncomputable def shift (x : ℝ) : ℝ := (⌊x / 8⌋ : ℤ)
private noncomputable def rem8 (x : ℝ) : ℝ := x - 8 * shift x
private noncomputable def jobBit (d : ℝ) : ℝ := (⌊d / 4⌋ : ℤ)
private noncomputable def taskBit (d : ℝ) : ℝ := d - 4 * jobBit d
private noncomputable def atDigit (x : ℝ) (n : ℕ) := rem8 (shift^[n] x)
private def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = (z:ℝ)
private noncomputable def pushDigit (d z : ℝ) : ℝ := d + 8*z
private noncomputable def prefixOnes (n : ℕ) (z : ℝ) := (pushDigit 1)^[n] z

private theorem push_whole {z d : ℝ} (hz : Whole z) (hd : Whole d) : Whole (pushDigit d z) := by
  obtain ⟨i,rfl⟩ := hz
  obtain ⟨j,rfl⟩ := hd
  exact ⟨j+8*i,by simp [pushDigit]⟩

private theorem shift_push {z d : ℝ} (hz : Whole z) (h0 : 0 ≤ d) (h8 : d < 8) :
    shift (pushDigit d z) = z := by
  obtain ⟨i,rfl⟩ := hz
  unfold shift pushDigit
  rw [Int.floor_eq_iff.mpr (show (i:ℝ) ≤ (d+8*i)/8 ∧ (d+8*i)/8 < i+1 by constructor <;> linarith)]

private theorem rem_push {z d : ℝ} (hz : Whole z) (h0 : 0 ≤ d) (h8 : d < 8) :
    rem8 (pushDigit d z) = d := by
  rw [rem8,shift_push hz h0 h8,pushDigit]; ring

private theorem ones_whole {z : ℝ} (hz : Whole z) (n : ℕ) : Whole (prefixOnes n z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [prefixOnes,Function.iterate_succ_apply']
    exact push_whole ih ⟨1,by simp⟩

private theorem ones_shift {z : ℝ} (hz : Whole z) (n : ℕ) : shift^[n] (prefixOnes n z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : prefixOnes (n+1) z = pushDigit 1 (prefixOnes n z) := Function.iterate_succ_apply' _ _ _
    rw [hs,Function.iterate_succ_apply,shift_push (ones_whole hz n) (by norm_num) (by norm_num),ih]

private theorem ones_digit {z : ℝ} (hz : Whole z) (n k : ℕ) (hk : k < n) :
    atDigit (prefixOnes n z) k = 1 := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  rw [show n = k+(a+1) by omega, atDigit, prefixOnes, Function.iterate_add_apply]
  change rem8 (shift^[k] (prefixOnes k (prefixOnes (a+1) z))) = _
  rw [ones_shift (ones_whole hz _),prefixOnes,Function.iterate_succ_apply']
  exact rem_push (ones_whole hz a) (by norm_num) (by norm_num)

private theorem ones_linear (n : ℕ) (z : ℝ) : prefixOnes n z = prefixOnes n 0 + 8^n*z := by
  induction n with
  | zero => simp [prefixOnes]
  | succ n ih =>
    have e (a : ℝ) : prefixOnes (n+1) a = 1 + 8 * prefixOnes n a := Function.iterate_succ_apply' _ _ _
    rw [e,e,ih,pow_succ]; ring

private theorem ones_next (n : ℕ) : prefixOnes (n+1) 0 = prefixOnes n 0 + 8^n := by
  rw [prefixOnes,Function.iterate_succ_apply]
  change prefixOnes n (1+8*0) = _
  rw [ones_linear]; ring

private noncomputable def tagTask (t : Task m) (i : Fin m) : ℝ :=
  if t.ai = false then 0 else if i = t.finish then 2 else 1
private noncomputable def combined (t : Task m) (i : Fin m) (j : ℕ) : ℝ :=
  tagTask t i + if i.val+1=j then 4 else 0
private noncomputable def extendWord (t : Task m) (z : ℝ) :=
  prefixOnes (t.finish.val-t.start.val) (pushDigit (tagTask t t.finish) z)

private def Packed (a j : ℕ) (ts : List (Task m)) (z tail : ℝ) : Prop :=
  (a = j → z = tail+1/2) ∧
  (a < j → Whole z ∧ shift^[j-a] z = tail) ∧
  ∀ t ∈ ts, ∀ i : Fin m, t.start ≤ i → i ≤ t.finish →
    atDigit z (i.val-a) = combined t i j

private theorem push_word {a : ℕ} {ts : List (Task m)} {z tail : ℝ}
    (t : Task m) (p : Path (t.finish.val+1) a ts) (hp : Packed (t.finish.val+1) a ts z tail)
    (ht : Whole tail) : Packed t.start.val a (t :: ts) (extendWord t z) tail := by
  have hi := t.start_le_finish
  have hj := p.le
  let n := t.finish.val - t.start.val
  let d := combined t t.finish a
  let w := if t.finish.val+1=a then tail else z
  have eq : pushDigit (tagTask t t.finish) z = pushDigit d w := by
    unfold d w combined pushDigit
    by_cases h : t.finish.val+1=a
    · rw [if_pos h,if_pos h,hp.1 h]; ring
    · simp [h]
  have hw : Whole w := by
    unfold w; split
    · exact ht
    next h => exact (hp.2.1 (by omega)).1
  have hd : Whole d ∧ 0 ≤ d ∧ d < 8 := by
    unfold d combined tagTask
    simp only [if_true]
    split_ifs <;> norm_num [Whole]
    all_goals first | (refine ⟨0,?_⟩; norm_num; done) | (refine ⟨2,?_⟩; norm_num; done) | (refine ⟨4,?_⟩; norm_num; done) | (refine ⟨6,?_⟩; norm_num; done)
  have hpush := push_whole hw hd.1
  have hs : shift^[n+1] (extendWord t z) = w := by
    rw [extendWord,eq,Function.iterate_succ_apply',ones_shift hpush, shift_push hw hd.2.1 hd.2.2]
  refine ⟨fun h => by omega,fun _ => ⟨?_,?_⟩,?_⟩
  · rw [extendWord,eq]; exact ones_whole hpush _
  · rw [show a-t.start.val = (a-(t.finish.val+1))+(n+1) by unfold n; omega,
        Function.iterate_add_apply,hs]
    unfold w; split
    next e => simp [e]
    next e => exact (hp.2.1 (by omega)).2
  · intro u hu i lo hi'
    rcases List.mem_cons.mp hu with eu|mem
    · subst u
      rcases hi'.eq_or_lt with e|e
      · subst i; rw [extendWord,eq,atDigit,ones_shift hpush]; exact rem_push hw hd.2.1 hd.2.2
      · have ha : t.ai ≠ false := fun h => by have := t.manual_singleton h; omega
        have hne : i.val+1 ≠ a := by omega
        rw [extendWord,eq,ones_digit hpush _ _ (by omega)]
        simp [combined,tagTask,ha,e.ne,hne]
    · obtain ⟨hs',he,_⟩ := path_mem p mem
      have hne : t.finish.val+1 ≠ a := by have := u.start_le_finish; omega
      rw [atDigit,show i.val-t.start.val = (i.val-(t.finish.val+1))+(n+1) by unfold n; omega,
        Function.iterate_add_apply,hs,show w = z by simp [w,hne]]
      exact hp.2.2 _ mem _ lo hi'


open scoped Classical

private def Jobs (m k : ℕ) (js : List (List (Task m))) : Prop :=
  Path k m js.flatten ∧ ∀ ts ∈ js, ts ≠ []

private def EncJobs (k : ℕ) (js : List (List (Task m))) (z : ℝ) : Prop :=
  ∀ ts ∈ js, ∀ u ∈ ts, ∀ i : Fin m, u.start ≤ i → i ≤ u.finish →
    atDigit z (i.val-k) = tagTask u i + if ts.getLast? = some u ∧ i = u.finish then 4 else 0

private def Feas {W : Workflow m} (L : LongRunData W) (i : ℕ) (v z : ℝ) : Prop :=
  Whole z ∧ ∃ js, Jobs m i js ∧ totalCost L js ≤ v ∧ EncJobs i js z

private theorem feas_end {W : Workflow m} (L : LongRunData W) : Feas L m 0 0 :=
  ⟨⟨0,by simp⟩,[],⟨.nil m,by simp⟩,le_rfl,by simp [EncJobs]⟩

private theorem feas_push {W : Workflow m} {L : LongRunData W} {i j : ℕ} {ts : List (Task m)}
    {x z v tail : ℝ} (p : Path i j ts) (lt : i < j) (pack : Packed i j ts z tail)
    (hx : singleCost L ts ≤ x) (f : Feas L j v tail) : Feas L i (x+v) z := by
  obtain ⟨_,js,⟨path,ne⟩,le,enc⟩ := f
  refine ⟨(pack.2.1 lt).1,ts::js,⟨p.append path,?_⟩,add_le_add hx le,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with eq|h
    · subst t; intro e; subst ts; cases p; omega
    · exact ne _ h
  · intro t ht u hu k a b
    rcases List.mem_cons.mp ht with eq|h
    · subst t
      obtain ⟨_,he,hl⟩ := path_mem p hu
      rw [pack.2.2 _ hu k a b,combined]
      have e : k.val+1=j ↔ u.finish.val+1=j ∧ k=u.finish := by omega
      simp only [e,hl]
    · have mem : u ∈ js.flatten := List.mem_flatten.mpr ⟨_,h,hu⟩
      have st := (path_mem path mem).1
      rw [atDigit,show k.val-i=k.val-j+(j-i) by omega,Function.iterate_add_apply,(pack.2.1 lt).2]
      exact enc _ h _ hu k a b

private noncomputable def linear {W : Workflow m} (L : LongRunData W) (a : ℝ)
    (ts : List (Task m)) := a * jobSkill L ts + jobTaskTime W ts

private noncomputable def addCost {W : Workflow m} (L : LongRunData W) (a : ℝ) (t : Task m) :=
  a * taskSkill L t + taskTime W t

private theorem linear_cons {W : Workflow m} (L : LongRunData W) (a : ℝ) (t : Task m)
    (ts : List (Task m)) : linear L a (t::ts) = addCost L a t + linear L a ts := by
  simp [linear,jobSkill,jobTaskTime,addCost]; ring

private def Inner {W : Workflow m} (L : LongRunData W) (a tail : ℝ) (j i : ℕ) (v z : ℝ) : Prop :=
  (∃ ts, Path i j ts ∧ linear L a ts = v ∧ Packed i j ts z tail) ∧
  ∀ ts, Path i j ts → v ≤ linear L a ts

private theorem inner_base {W : Workflow m} (L : LongRunData W) (a tail : ℝ) (j : ℕ) :
    Inner L a tail j j 0 (tail+1/2) := by
  refine ⟨⟨[],.nil _,by simp [linear,jobSkill,jobTaskTime],by simp [Packed]⟩,?_⟩
  intro ts p
  have eq : ts = [] := by by_contra h; exact lt_irrefl _ (p.lt h)
  simp [eq,linear,jobSkill,jobTaskTime]

private def RowBest {W : Workflow m} (L : LongRunData W) (a tail : ℝ) (j : ℕ) (i : Fin m)
    (r : ℕ) (v z : ℝ) : Prop :=
  (∃ ts, Path i.val j ts ∧ linear L a ts = v ∧ Packed i.val j ts z tail) ∧
  ∀ (t : Task m) (ts : List (Task m)), t.start = i → Path (t.finish.val+1) j ts →
    t.ai = false ∨ t.finish.val < r → v ≤ linear L a (t::ts)

private theorem row_init {W : Workflow m} (L : LongRunData W) (a tail : ℝ) (j : ℕ) (i : Fin m)
    {v z : ℝ} (h : Inner L a tail j (i.val+1) v z) (ht : Whole tail) :
    RowBest L a tail j i i.val (a * L.manualSkill i + W.manualTime i + v) (0 + 8*z) := by
  constructor
  · obtain ⟨ts,p,e,enc⟩ := h.1
    let t : Task m := ⟨i,i,le_rfl,false,fun _ => rfl⟩
    refine ⟨t::ts,.cons t p, ?_, ?_⟩
    · rw [linear_cons,e]; rfl
    · simpa [extendWord,t,tagTask,prefixOnes,pushDigit] using push_word t p enc ht
  · intro t ts st path ok
    have := t.start_le_finish
    have ha : t.ai = false := ok.resolve_right (by omega)
    have hf := (t.manual_singleton ha).symm.trans st
    rw [hf] at path
    rw [linear_cons]
    simp only [addCost,taskTime,taskSkill,ha,Bool.false_eq_true,↓reduceIte,st]
    exact add_le_add le_rfl (h.2 _ path)

private noncomputable def optionVal {W : Workflow m} (L : LongRunData W) (a : ℝ)
    (i r : Fin m) (v : ℝ) := a * L.verifySkill r +
    W.verifyTime r / (∏ k ∈ Icc i r, W.success k) + v
private noncomputable def optionWord (n : ℕ) (z : ℝ) := prefixOnes n 0 + 8^n * (2+8*z)

private theorem row_next {W : Workflow m} (L : LongRunData W) (a tail : ℝ) (j : ℕ)
    (i r : Fin m) (hir : i ≤ r) {v z x y v' z' : ℝ}
    (h : RowBest L a tail j i r.val v z) (b : Inner L a tail j (r.val+1) x y) (ht : Whole tail)
    (pick : (v ≤ optionVal L a i r x ∧ v'=v ∧ z'=z) ∨
      (optionVal L a i r x < v ∧ v'=optionVal L a i r x ∧ z'=optionWord (r.val-i.val) y)) :
    RowBest L a tail j i (r.val+1) v' z' := by
  constructor
  · rcases pick with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact h.1
    obtain ⟨ts,p,e,enc⟩ := b.1
    let t : Task m := ⟨i,r,hir,true,by simp⟩
    refine ⟨t::ts,.cons t p, ?_, ?_⟩
    · rw [linear_cons,e]; rfl
    · have eq : extendWord t y = optionWord (r.val-i.val) y := by
        rw [extendWord,ones_linear]; simp [t,tagTask,pushDigit,optionWord]
      exact eq ▸ push_word t p enc ht
  · intro t ts st path ok
    by_cases e : t.ai = false ∨ t.finish.val < r.val
    · have le := h.2 t ts st path e
      rcases pick with ⟨_,rfl,_⟩|⟨lo,rfl,_⟩
      · exact le
      · exact lo.le.trans le
    have na : t.ai ≠ false := fun ha => e (.inl ha)
    have hi := ok.resolve_left na
    have lo := not_lt.mp (show ¬ t.finish.val < r.val from fun h => e (.inr h))
    have eq : t.finish = r := Fin.ext (by omega)
    have ha : t.ai = true := by simpa using na
    rw [eq] at path
    have hv : v' ≤ optionVal L a i r x := by
      rcases pick with ⟨h,rfl,_⟩|⟨_,rfl,_⟩ <;> first | assumption | exact le_rfl
    apply hv.trans
    rw [linear_cons]
    simp only [optionVal,addCost,taskSkill,taskTime,chainSuccess,ha,eq,st,↓reduceIte]
    exact add_le_add le_rfl (b.2 _ path)

private theorem row_done {W : Workflow m} {L : LongRunData W} {a tail : ℝ} {j : ℕ} {i : Fin m}
    {v z : ℝ} (h : RowBest L a tail j i j v z) (hi : i.val < j) : Inner L a tail j i.val v z := by
  refine ⟨h.1,?_⟩
  intro ts p
  generalize e : i.val = k at p
  cases p with
  | nil => omega
  | cons t path => exact h.2 t _ (Fin.ext e.symm) path (Or.inr path.le)


private structure Model (m : ℕ) where
  W : Workflow m
  L : LongRunData W
  B : ℝ
  ε : ℝ
  bp : 0 < B
  ep : 0 < ε
  costs : CostsBounded W L B

private noncomputable def Model.U (M : Model m) := (m:ℝ) * M.B
private noncomputable def Model.N (M : Model m) := count M.U M.ε
private noncomputable def Model.A (M : Model m) (n : ℕ) := weight M.U M.ε n

private theorem Model.bu (M : Model m) : M.B ≤ M.U :=
  le_mul_of_one_le_left M.bp.le (by exact_mod_cast M.W.nonempty)
private theorem Model.up (M : Model m) : 1 ≤ M.U := by
  apply le_trans _ M.bu
  have h := M.costs.1 M.W.first
  nlinarith [(div_le_iff₀ M.bp).mp (h.1.trans h.2),M.bp]
private theorem Model.ap (M : Model m) (n : ℕ) : 0 < M.A n := by
  have hu := M.bp.trans_le M.bu
  have he := M.ep
  unfold Model.A weight
  positivity
private theorem Model.np (M : Model m) : 0 < M.N := Nat.succ_pos _

private def Final (M : Model m) (i : ℕ) (v z : ℝ) : Prop := Feas M.L i v z ∧
  ∀ js, Jobs m i js → totalCost M.L js ≤ M.U^2 → v ≤ (1+M.ε)*totalCost M.L js

private theorem final_end (M : Model m) : Final M m 0 0 := by
  exact ⟨feas_end _,fun js _ _ => mul_nonneg (by linarith [M.ep]) (total_nn _ _)⟩

private def Predict (M : Model m) (i j : ℕ) (v : ℝ) :=
  ∀ ts js, Path i j ts → Jobs m j js → singleCost M.L ts + totalCost M.L js ≤ M.U^2 →
    v ≤ (1+M.ε)*(singleCost M.L ts + totalCost M.L js)

private structure Best (M : Model m) (j n i : ℕ) (v z : ℝ) : Prop where
  live : j < m ∨ 0 < n → 0 ≤ v
  feasible : 0 ≤ v → Feas M.L i v z
  above : ∀ b, j < b → b ≤ m → Predict M i b v
  here : ∀ k, k < n → ∀ ts js, Path i j ts → Jobs m j js →
    singleCost M.L ts + totalCost M.L js ≤ M.U^2 →
    v ≤ estimate (M.A k) (linear M.L (M.A k) ts + fee M.L j) + (1+M.ε)*totalCost M.L js

private theorem best_init (M : Model m) (i : ℕ) (z : ℝ) : Best M m 0 i (-1) z := by
  constructor
  · intro h; omega
  · intro h; norm_num at h
  · intro b h e; omega
  · intro k h; omega

private theorem best_close (M : Model m) {j i : ℕ} {v z : ℝ} (ij : i < j)
    (h : Best M j M.N i v z) : Predict M i j v := by
  intro ts js p _hjs c
  have ne : ts ≠ [] := by rintro rfl; cases p; omega
  obtain ⟨x,y⟩ := lower_job M.L M.bp M.costs ne
  have lim : singleCost M.L ts ≤ M.U^2 := (le_add_of_nonneg_right (total_nn _ _)).trans c
  obtain ⟨k,hk,est⟩ := grid_point M.up M.bp M.bu M.ep x y lim
  have b := h.here k hk ts js p _hjs c
  rw [linear,← fee_eq M.L p ne,add_assoc] at b
  change estimate (M.A k) _ ≤ (1+M.ε)*singleCost M.L ts at est
  rw [mul_add]
  exact b.trans (add_le_add est le_rfl)

private theorem best_down (M : Model m) {j i : ℕ} {v z : ℝ} (ij : i < j+1)
    (h : Best M (j+1) M.N i v z) : Best M j 0 i v z := by
  constructor
  · exact fun _ => h.live (.inr M.np)
  · exact h.feasible
  · intro b jb bm
    rcases (Nat.succ_le_of_lt jb).eq_or_lt with rfl|e
    · exact best_close M ij h
    · exact h.above _ e bm
  · intro k hk; omega

private theorem best_final (M : Model m) {i : ℕ} {v z : ℝ} (hi : i < m)
    (h : Best M i 0 i v z) : Final M i v z := by
  refine ⟨h.feasible (h.live (.inl hi)),?_⟩
  intro js hj hc
  obtain ⟨p,ne⟩ := hj
  cases js with
  | nil =>
    simp only [List.flatten_nil] at p
    generalize e : i = k at p; cases p; omega
  | cons ts js =>
    rw [List.flatten_cons] at p
    obtain ⟨j,a,b⟩ := split_path p
    exact h.above j (a.lt (ne _ (by simp))) b.le ts js a ⟨b,fun t h => ne _ (by simp [h])⟩ hc

private theorem estimate_bound {a x y : ℝ} (ha : 0 < a) : x*y ≤ estimate a (a*x+y) := by
  rw [estimate,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a*x-y)]

private theorem best_step (M : Model m) {j n i : ℕ} {v z x y tailVal tail : ℝ}
    (ij : i < j) (jm : j ≤ m) (h : Best M j n i v z) (f : Final M j tailVal tail)
    (inner : Inner M.L (M.A n) tail j i x y)
    {v' z' : ℝ} (pick : let c := estimate (M.A n) (x + fee M.L j) + tailVal
      (v < 0 ∧ v'=c ∧ z'=y) ∨ (0 ≤ v ∧ c < v ∧ v'=c ∧ z'=y) ∨ (0 ≤ v ∧ v ≤ c ∧ v'=v ∧ z'=z)) :
    Best M j (n+1) i v' z' := by
  let c := estimate (M.A n) (x + fee M.L j) + tailVal
  obtain ⟨ts,p,val,pack⟩ := inner.1
  have ne : ts ≠ [] := by rintro rfl; cases p; omega
  have low : singleCost M.L ts ≤ estimate (M.A n) (x + fee M.L j) := by
    rw [← val,linear,← fee_eq M.L p ne,add_assoc]
    exact estimate_bound (M.ap n)
  have new : Feas M.L i c y := feas_push p ij pack low f.1
  have nn : 0 ≤ c := by
    obtain ⟨_,js,_,le,_⟩ := new
    exact (total_nn _ _).trans le
  have cmp : v' ≤ c ∧ (0 ≤ v → v' ≤ v) ∧ 0 ≤ v' ∧ Feas M.L i v' z' := by
    dsimp only at pick
    rcases pick with ⟨lt,rfl,rfl⟩|⟨_,lt,rfl,rfl⟩|⟨hv,le,rfl,rfl⟩
    · exact ⟨le_rfl,fun h => (not_le.mpr lt h).elim,nn,new⟩
    · exact ⟨le_rfl,fun _ => lt.le,nn,new⟩
    · exact ⟨le,fun _ => le_rfl,hv,h.feasible hv⟩
  refine ⟨fun _ => cmp.2.2.1,fun _ => cmp.2.2.2,?_,?_⟩
  · intro b jb bm tasks js path jobs lim
    exact (cmp.2.1 (h.live (.inl (by omega)))).trans (h.above b jb bm _ _ path jobs lim)
  · intro k hk tasks js path jobs lim
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with eq|lt
    · subst k
      apply cmp.1.trans
      apply add_le_add _ (f.2 js jobs (by linarith [cost_nn M.L tasks]))
      have hpos : 0 ≤ x + fee M.L j := by
        rw [← val,linear,← fee_eq M.L p ne]
        exact add_nonneg (add_nonneg (mul_nonneg (M.ap _).le (job_nn M.L ts).1) (job_nn M.L ts).2) (fee_nn _ _)
      unfold estimate
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos (add_le_add (inner.2 tasks path) le_rfl) 2)
        (by have := M.ap n; positivity)
    · exact (cmp.2.1 (h.live (.inr (by omega)))).trans (h.here k lt _ _ path jobs lim)


private def V (m k : ℕ) := 51+6*m+k
private def Z (m k : ℕ) := 52+7*m+k
private def X (m k : ℕ) := 53+8*m+k
private def Y (m k : ℕ) := 54+9*m+k

private structure Base (M : Model m) (s : Mem) : Prop where
  m0 : s 0 = m
  z : s 1 = 0
  one : s 2 = 1
  two : s 3 = 2
  four : s 4 = 4
  eight : s 5 = 8
  man : s 6 = 51
  ver : s 7 = ((51+m:ℕ):ℝ)
  prob : s 8 = ((51+2*m:ℕ):ℝ)
  ms : s 9 = ((51+3*m:ℕ):ℝ)
  vs : s 10 = ((51+4*m:ℕ):ℝ)
  fee : s 11 = ((51+5*m:ℕ):ℝ)
  dv : s 12 = ((51+6*m:ℕ):ℝ)
  dz : s 13 = ((52+7*m:ℕ):ℝ)
  av : s 14 = ((53+8*m:ℕ):ℝ)
  az : s 15 = ((54+9*m:ℕ):ℝ)
  half : s 16 = 1/2
  grow : s 17 = 1+M.ε
  count : s 18 = M.N
  initial : s 19 = M.A 0
  neg : s 20 = -1
  d0 : ∀ i : Fin m, s (51+i.val) = M.W.manualTime i
  d1 : ∀ i : Fin m, s (51+1*m+i.val) = M.W.verifyTime i
  d2 : ∀ i : Fin m, s (51+2*m+i.val) = M.W.success i
  d3 : ∀ i : Fin m, s (51+3*m+i.val) = M.L.manualSkill i
  d4 : ∀ i : Fin m, s (51+4*m+i.val) = M.L.verifySkill i
  d5 : ∀ i : Fin m, s (51+5*m+i.val) = M.L.handoffTime i

private theorem Base.keep {M : Model m} {s t : Mem} (h : Base M s)
    (e : ∀ k, k < 21 ∨ (48 ≤ k ∧ k < 51+6*m) → t k = s k) : Base M t := by
  constructor
  · exact (e 0 (by omega)).trans h.m0
  · exact (e 1 (by omega)).trans h.z
  · exact (e 2 (by omega)).trans h.one
  · exact (e 3 (by omega)).trans h.two
  · exact (e 4 (by omega)).trans h.four
  · exact (e 5 (by omega)).trans h.eight
  · exact (e 6 (by omega)).trans h.man
  · exact (e 7 (by omega)).trans h.ver
  · exact (e 8 (by omega)).trans h.prob
  · exact (e 9 (by omega)).trans h.ms
  · exact (e 10 (by omega)).trans h.vs
  · exact (e 11 (by omega)).trans h.fee
  · exact (e 12 (by omega)).trans h.dv
  · exact (e 13 (by omega)).trans h.dz
  · exact (e 14 (by omega)).trans h.av
  · exact (e 15 (by omega)).trans h.az
  · exact (e 16 (by omega)).trans h.half
  · exact (e 17 (by omega)).trans h.grow
  · exact (e 18 (by omega)).trans h.count
  · exact (e 19 (by omega)).trans h.initial
  · exact (e 20 (by omega)).trans h.neg
  · intro i; exact (e _ (by omega)).trans (h.d0 i)
  · intro i; exact (e _ (by omega)).trans (h.d1 i)
  · intro i; exact (e _ (by omega)).trans (h.d2 i)
  · intro i; exact (e _ (by omega)).trans (h.d3 i)
  · intro i; exact (e _ (by omega)).trans (h.d4 i)
  · intro i; exact (e _ (by omega)).trans (h.d5 i)

private structure Edge (M : Model m) (s : Mem) (j : ℕ) : Prop where
  base : Base M s
  jp : s 22 = j
  final : Final M j (s (V m j)) (s (Z m j))
  old : ∀ k, k < j → Best M j 0 k (s (V m k)) (s (Z m k))

private structure Grid (M : Model m) (s : Mem) (j n : ℕ) : Prop where
  base : Base M s
  jp : s 22 = j
  a : s 23 = M.A n
  left : s 25 = ((M.N-n:ℕ):ℝ)
  final : Final M j (s (V m j)) (s (Z m j))
  old : ∀ k, k < j → Best M j n k (s (V m k)) (s (Z m k))

private structure Plane (M : Model m) (s : Mem) (j n i : ℕ) : Prop where
  base : Base M s
  jp : s 22 = j
  a : s 23 = M.A n
  left : s 25 = ((M.N-n:ℕ):ℝ)
  final : Final M j (s (V m j)) (s (Z m j))
  old : ∀ k, k < i → Best M j n k (s (V m k)) (s (Z m k))
  new : ∀ k, i ≤ k → k < j → Best M j (n+1) k (s (V m k)) (s (Z m k))
  inside : ∀ k, i ≤ k → k ≤ j → Inner M.L (M.A n) (s (Z m j)) j k (s (X m k)) (s (Y m k))

private theorem Plane.keep {M : Model m} {s t : Mem} {j n i : ℕ} (h : Plane M s j n i)
    (e : ∀ k, k < 24 ∨ k = 25 ∨ 48 ≤ k → t k = s k) : Plane M t j n i := by
  have ev (k) := e (V m k) (by unfold V; omega)
  have ez (k) := e (Z m k) (by unfold Z; omega)
  have ex (k) := e (X m k) (by unfold X; omega)
  have ey (k) := e (Y m k) (by unfold Y; omega)
  refine ⟨h.base.keep (fun k hk => e k (by omega)), (e _ (by omega)).trans h.jp,
    (e _ (by omega)).trans h.a, (e _ (by omega)).trans h.left,?_,?_,?_,?_⟩
  · rw [ev,ez]; exact h.final
  · intro k hk; rw [ev,ez]; exact h.old k hk
  · intro k hk kj; rw [ev,ez]; exact h.new k hk kj
  · intro k hk kj; rw [ez,ex,ey]; exact h.inside k hk kj

private def constants := line [.const 1 0, .const 2 1, .const 3 2, .const 4 4, .const 5 8, .div 16 2 3, .add 17 2 50, .mul 19 0 49, .log 18 19, .mul 18 5 18, .log 20 17, .div 18 18 20, .floor 18 18, .add 18 18 2, .mul 19 19 19, .mul 19 19 19, .div 19 2 19, .sub 20 1 2, .add 22 0 1]
private def addresses := line [.const 6 51, .add 7 6 0, .add 8 7 0, .add 9 8 0, .add 10 9 0, .add 11 10 0, .add 12 11 0, .add 13 12 0, .add 13 13 2, .add 14 13 0, .add 14 14 2, .add 15 14 0, .add 15 15 2]

private structure Initial (M : Model m) (s : Mem) : Prop where
  m0 : s 0 = m
  z : s 1 = 0
  one : s 2 = 1
  two : s 3 = 2
  four : s 4 = 4
  eight : s 5 = 8
  half : s 16 = 1/2
  grow : s 17 = 1+M.ε
  count : s 18 = M.N
  initial : s 19 = M.A 0
  neg : s 20 = -1
  jp : s 22 = m
  data : ∀ k, 3 ≤ k → k ≤ 8*m → s (48+k) = longRunInput M.W M.L M.B M.ε k

private theorem constants_run (M : Model m) (s : Mem) (sm : s 0 = m)
    (h : ∀ i, 1 ≤ i → i ≤ 8*m → s (48+i) = longRunInput M.W M.L M.B M.ε i) :
    ∃ t, Runs constants s t 19 ∧ Initial M t := by
  have hm := M.W.nonempty
  have b : s 49 = M.B := by simpa [longRunInput] using h 1 (by decide) (by omega)
  have e : s 50 = M.ε := by simpa [longRunInput] using h 2 (by decide) (by omega)
  have hp := Real.log_pos (show 1 < 1+M.ε by linarith [M.ep])
  have hn := Real.log_nonneg M.up
  have eq : (⌊8 * Real.log M.U / Real.log (1+M.ε)⌋ : ℤ) + (1:ℝ) = (M.N:ℝ) := by
    unfold Model.N count
    rw [← Int.natCast_floor_eq_floor (by positivity)]
    simp
  have u : (m:ℝ)*M.B = M.U := rfl
  have init : 1 / (M.U*M.U*(M.U*M.U)) = M.A 0 := by unfold Model.A weight; rw [pow_zero,mul_one]; ring
  have run := linear_run [.const 1 0, .const 2 1, .const 3 2, .const 4 4, .const 5 8, .div 16 2 3, .add 17 2 50, .mul 19 0 49, .log 18 19, .mul 18 5 18, .log 20 17, .div 18 18 20, .floor 18 18, .add 18 18 2, .mul 19 19 19, .mul 19 19 19, .div 19 2 19, .sub 20 1 2, .add 22 0 1] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,sm,b,e,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,u,eq,init,zero_sub,add_zero] at run
  refine ⟨_,run,?_⟩
  constructor
  · simp (disch := decide) only [put_eq,put_ne]; exact sm
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · intro k h1 h2; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h k (by omega) h2

set_option maxHeartbeats 1200000 in
private theorem addresses_run (M : Model m) (s : Mem) (h : Initial M s) :
    ∃ t, Runs addresses s t 13 ∧ Base M t ∧ t 22 = m := by
  have e0 : (51:ℝ) + m = ((51+m:ℕ):ℝ) := by push_cast; ring
  have e1 : ((51+m:ℕ):ℝ) + m = ((51+2*m:ℕ):ℝ) := by push_cast; ring
  have e2 : ((51+2*m:ℕ):ℝ) + m = ((51+3*m:ℕ):ℝ) := by push_cast; ring
  have e3 : ((51+3*m:ℕ):ℝ) + m = ((51+4*m:ℕ):ℝ) := by push_cast; ring
  have e4 : ((51+4*m:ℕ):ℝ) + m = ((51+5*m:ℕ):ℝ) := by push_cast; ring
  have e5 : ((51+5*m:ℕ):ℝ) + m = ((51+6*m:ℕ):ℝ) := by push_cast; ring
  have e6 : ((51+6*m:ℕ):ℝ) + m = ((51+7*m:ℕ):ℝ) := by push_cast; ring
  have u6 : ((51+7*m:ℕ):ℝ) + 1 = ((52+7*m:ℕ):ℝ) := by push_cast; ring
  have e7 : ((52+7*m:ℕ):ℝ) + m = ((52+8*m:ℕ):ℝ) := by push_cast; ring
  have u7 : ((52+8*m:ℕ):ℝ) + 1 = ((53+8*m:ℕ):ℝ) := by push_cast; ring
  have e8 : ((53+8*m:ℕ):ℝ) + m = ((53+9*m:ℕ):ℝ) := by push_cast; ring
  have u8 : ((53+9*m:ℕ):ℝ) + 1 = ((54+9*m:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.const 6 51, .add 7 6 0, .add 8 7 0, .add 9 8 0, .add 10 9 0, .add 11 10 0, .add 12 11 0, .add 13 12 0, .add 13 13 2, .add 14 13 0, .add 14 14 2, .add 15 14 0, .add 15 15 2] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.m0,h.one,Rat.cast_ofNat,e0,e1,e2,e3,e4,e5,e6,e7,e8,u6,u7,u8] at run
  refine ⟨_,run,?_,by simp (disch := decide) only [put_eq,put_ne]; exact h.jp⟩
  constructor
  · simp (disch := decide) only [put_eq,put_ne]; exact h.m0
  · simp (disch := decide) only [put_eq,put_ne]; exact h.z
  · simp (disch := decide) only [put_eq,put_ne]; exact h.one
  · simp (disch := decide) only [put_eq,put_ne]; exact h.two
  · simp (disch := decide) only [put_eq,put_ne]; exact h.four
  · simp (disch := decide) only [put_eq,put_ne]; exact h.eight
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]; exact h.half
  · simp (disch := decide) only [put_eq,put_ne]; exact h.grow
  · simp (disch := decide) only [put_eq,put_ne]; exact h.count
  · simp (disch := decide) only [put_eq,put_ne]; exact h.initial
  · simp (disch := decide) only [put_eq,put_ne]; exact h.neg
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 51+i.val = 48+(3+0*m+i.val) by omega,h.data (3+0*m+i.val) (by omega) (by omega)]
    unfold longRunInput
    split_ifs <;> first | omega | (congr 1; ext; simp <;> omega)
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 51+1*m+i.val = 48+(3+1*m+i.val) by omega,h.data (3+1*m+i.val) (by omega) (by omega)]
    unfold longRunInput
    split_ifs <;> first | omega | (congr 1; ext; simp <;> omega)
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 51+2*m+i.val = 48+(3+2*m+i.val) by omega,h.data (3+2*m+i.val) (by omega) (by omega)]
    unfold longRunInput
    split_ifs <;> first | omega | (congr 1; ext; simp <;> omega)
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 51+3*m+i.val = 48+(3+3*m+i.val) by omega,h.data (3+3*m+i.val) (by omega) (by omega)]
    unfold longRunInput
    split_ifs <;> first | omega | (congr 1; ext; simp <;> omega)
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 51+4*m+i.val = 48+(3+4*m+i.val) by omega,h.data (3+4*m+i.val) (by omega) (by omega)]
    unfold longRunInput
    split_ifs <;> first | omega | (congr 1; ext; simp <;> omega)
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 51+5*m+i.val = 48+(3+5*m+i.val) by omega,h.data (3+5*m+i.val) (by omega) (by omega)]
    unfold longRunInput
    split_ifs <;> first | omega | (congr 1; ext; simp <;> omega)


private def endState := line [.add 24 0 1, .add 40 12 0, .store 40 1, .add 40 13 0, .store 40 1]
private def clearOne := line [.sub 24 24 2, .add 40 12 24, .store 40 20]
private def setup := prepare ;; constants ;; addresses ;; endState ;; loopGt 24 1 clearOne

private theorem clear_run (M : Model m) (s : Mem) (k : ℕ) (hk : k ≤ m)
    (h : Base M s) (j : s 22 = m) (a : s 24 = k) (v : s (V m m) = 0) (z : s (Z m m) = 0)
    (low : ∀ i, k ≤ i → i < m → s (V m i) = -1) :
    ∃ t, Runs (loopGt 24 1 clearOne) s t (5*k+1) ∧ Edge M t m := by
  induction k generalizing s with
  | zero =>
    refine ⟨s,(Runs.stop (by rw [h.z,a]; simp)).mono (by omega),h,j,?_,?_⟩
    · rw [v,z]; exact final_end M
    · intro i hi; rw [low i (by omega) hi]; exact best_init _ _ _
  | succ k ih =>
    have gt : s 1 < s 24 := by rw [h.z,a]; positivity
    have e : ((k+1:ℕ):ℝ) - 1 = k := by push_cast; ring
    have d : ((51+6*m:ℕ):ℝ) + k = ((V m k):ℝ) := by unfold V; push_cast; ring
    have big : 40 < V m k := by unfold V; omega
    have run := linear_run [.sub 24 24 2, .add 40 12 24, .store 40 20] rfl s
    simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
    simp (disch := first | decide | omega) only [put_eq, put_ne,a,h.one,h.dv,h.neg,e,d,addr_nat] at run
    let u := put (put (put s 24 k) 40 (V m k)) (V m k) (-1)
    have bu : Base M u := by apply h.keep; intro i hi; unfold u V; simp (disch := first | decide | omega) only [put_ne,put_eq]
    have ju : u 22 = m := by unfold u; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact j
    have ku : u 24 = k := by unfold u; simp (disch := first | decide | omega) only [put_ne,put_eq]
    have vu : u (V m m) = 0 := by unfold u V; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact v
    have zu : u (Z m m) = 0 := by unfold u V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact z
    have lu : ∀ i, k ≤ i → i < m → u (V m i) = -1 := by
      intro i hi im
      rcases hi.eq_or_lt with e|lt
      · subst i; exact put_eq _ _ _
      · unfold u V; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact low i lt im
    obtain ⟨t,ht,post⟩ := ih u (by omega) bu ju ku vu zu lu
    exact ⟨t,(Runs.more gt run ht).mono (by omega),post⟩

private theorem end_run (M : Model m) (s : Mem) (h : Base M s) (j : s 22 = m) :
    ∃ t, Runs (endState ;; loopGt 24 1 clearOne) s t (5*m+6) ∧ Edge M t m := by
  have a : ((51+6*m:ℕ):ℝ) + m = ((V m m):ℝ) := by unfold V; push_cast; ring
  have b : ((52+7*m:ℕ):ℝ) + m = ((Z m m):ℝ) := by unfold Z; push_cast; ring
  have big : 40 < V m m := by unfold V; omega
  have run := linear_run [.add 24 0 1, .add 40 12 0, .store 40 1, .add 40 13 0, .store 40 1] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.m0,h.dv,h.dz,h.z,a,b,add_zero,addr_nat] at run
  let u := put (put (put (put (put s 24 m) 40 (V m m)) (V m m) 0) 40 (Z m m)) (Z m m) 0
  have bu : Base M u := by apply h.keep; intro i hi; unfold u V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]
  have ju : u 22 = m := by unfold u V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact j
  have ku : u 24 = m := by unfold u V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]
  have vu : u (V m m) = 0 := by unfold u V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]
  have zu : u (Z m m) = 0 := put_eq _ _ _
  obtain ⟨t,ht,post⟩ := clear_run M u m le_rfl bu ju ku vu zu (by intros; omega)
  exact ⟨t,(run.seq ht).mono (by omega),post⟩

private theorem setup_run (M : Model m) : ∃ t, Runs setup (longRunInput M.W M.L M.B M.ε)
    t (53*m+78) ∧ Edge M t m := by
  obtain ⟨s,hs,sm,inp⟩ := prepare_run (longRunInput M.W M.L M.B M.ε) M.W.nonempty (by simp [longRunInput])
  obtain ⟨u,hu,b⟩ := constants_run M s sm inp
  obtain ⟨v,hv,c,j⟩ := addresses_run M u b
  obtain ⟨t,ht,post⟩ := end_run M v c j
  exact ⟨t,(hs.seq (hu.seq (hv.seq ht))).mono (by omega),post⟩

private def startRow := line [.add 40 14 24, .load 34 40, .add 40 15 24, .load 35 40, .sub 24 24 2, .add 26 24 1, .add 40 9 24, .load 32 40, .mul 30 23 32, .add 40 6 24, .load 32 40, .add 30 30 32, .add 30 30 34, .mul 31 5 35, .const 27 1, .const 28 1, .const 29 0]
private def tryChain := line [.add 40 8 26, .load 32 40, .mul 27 27 32, .add 40 10 26, .load 32 40, .mul 34 23 32, .add 40 7 26, .load 32 40, .div 32 32 27, .add 34 34 32, .add 26 26 2, .add 40 14 26, .load 32 40, .add 34 34 32, .add 40 15 26, .load 32 40, .mul 35 5 32, .add 35 3 35, .mul 35 28 35, .add 35 29 35, .add 29 29 28, .mul 28 28 5]
private def takeChain := line [.add 30 34 1, .add 31 35 1]
private def scan := loopGt 22 26 (tryChain ;; whenGt 30 34 takeChain)

private noncomputable def qprod (W : Workflow m) (i : Fin m) (j : ℕ) :=
  ∏ k ∈ univ.filter (fun k : Fin m => i ≤ k ∧ k.val < j), W.success k

private theorem qstep (W : Workflow m) (i j : Fin m) (h : i ≤ j) :
    qprod W i j.val * W.success j = ∏ k ∈ Icc i j, W.success k := by
  have eq : univ.filter (fun k : Fin m => i ≤ k ∧ k.val < j.val) = (Icc i j).erase j := by
    ext k; simp only [mem_filter,mem_univ,true_and,mem_erase,mem_Icc]; omega
  rw [qprod,eq,prod_erase_mul _ _ (mem_Icc.mpr ⟨h,le_rfl⟩)]

private theorem qsucc (W : Workflow m) (i j : Fin m) :
    qprod W i (j.val+1) = ∏ k ∈ Icc i j, W.success k := by
  have eq : univ.filter (fun k : Fin m => i ≤ k ∧ k.val < j.val+1) = Icc i j := by
    ext k; simp only [mem_filter,mem_univ,true_and,mem_Icc]; omega
  rw [qprod,eq]


private structure Trial (M : Model m) (s : Mem) (j n : ℕ) (i : Fin m) (r : ℕ) : Prop where
  table : Plane M s j n (i.val+1)
  ix : s 24 = i.val
  rx : s 26 = r
  prob : s 27 = qprod M.W i r
  pow : s 28 = 8^(r-i.val)
  ones : s 29 = prefixOnes (r-i.val) 0
  best : RowBest M.L (M.A n) (s (Z m j)) j i r (s 30) (s 31)

set_option maxHeartbeats 1200000 in
private theorem start_run (M : Model m) (s : Mem) (i : Fin m) (j n : ℕ) (ij : i.val < j)
    (h : Plane M s j n (i.val+1)) (atI : s 24 = ((i.val+1:ℕ):ℝ)) :
    ∃ t, Runs startRow s t 17 ∧ Trial M t j n i i.val := by
  have g := h.base
  have ei : ((i.val+1:ℕ):ℝ) - 1 = i.val := by push_cast; ring
  have x : ((53+8*m:ℕ):ℝ) + ((i.val+1:ℕ):ℝ) = (X m (i.val+1):ℝ) := by unfold X; push_cast; ring
  have y : ((54+9*m:ℕ):ℝ) + ((i.val+1:ℕ):ℝ) = (Y m (i.val+1):ℝ) := by unfold Y; push_cast; ring
  have sm : ((51+3*m:ℕ):ℝ) + i.val = ((51+3*m+i.val:ℕ):ℝ) := by push_cast; ring
  have tm : (51:ℝ) + i.val = ((51+i.val:ℕ):ℝ) := by push_cast; ring
  have bx : 48 ≤ X m (i.val+1) := by unfold X; omega
  have by' : 48 ≤ Y m (i.val+1) := by unfold Y; omega
  have bz : 48 ≤ Z m j := by unfold Z; omega
  have run := linear_run [.add 40 14 24, .load 34 40, .add 40 15 24, .load 35 40, .sub 24 24 2, .add 26 24 1, .add 40 9 24, .load 32 40, .mul 30 23 32, .add 40 6 24, .load 32 40, .add 30 30 32, .add 30 30 34, .mul 31 5 35, .const 27 1, .const 28 1, .const 29 0] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,g.av,g.az,g.one,g.z,g.ms,g.man,g.eight,h.a,atI,ei,x,y,sm,tm,addr_nat,g.d3,g.d0,add_zero,Rat.cast_one,Rat.cast_zero] at run
  refine ⟨_,run,?_,?_,?_,?_,?_,?_,?_⟩
  · apply h.keep; intro l hl; simp (disch := first | decide | omega) only [put_ne,put_eq]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
    have eq : univ.filter (fun k : Fin m => i ≤ k ∧ k.val < i.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h => not_lt_of_ge h.1 h.2
    rw [qprod,eq,prod_empty]
  · simp (disch := decide) only [put_eq,put_ne]; simp
  · simp (disch := decide) only [put_eq,put_ne]; simp [prefixOnes]
  · simp (disch := first | decide | omega) only [put_ne,put_eq]
    simpa only [zero_add] using row_init M.L (M.A n) (s (Z m j)) j i (h.inside _ le_rfl ij) h.final.1.1

set_option maxHeartbeats 1200000 in
private theorem try_run (M : Model m) (s : Mem) (i r : Fin m) (j n : ℕ) (ir : i ≤ r)
    (h : Trial M s j n i r.val) :
    ∃ t, Runs tryChain s t 22 ∧ Plane M t j n (i.val+1) ∧ t 24 = i.val ∧ t 26 = ((r.val+1:ℕ):ℝ) ∧
      t 27 = qprod M.W i (r.val+1) ∧ t 28 = 8^(r.val+1-i.val) ∧
      t 29 = prefixOnes (r.val+1-i.val) 0 ∧ t 30 = s 30 ∧ t 31 = s 31 ∧
      t 34 = optionVal M.L (M.A n) i r (s (X m (r.val+1))) ∧
      t 35 = optionWord (r.val-i.val) (s (Y m (r.val+1))) ∧ t (Z m j) = s (Z m j) := by
  have g := h.table.base
  have er : (r.val:ℝ)+1 = ((r.val+1:ℕ):ℝ) := by push_cast; ring
  have x : ((53+8*m:ℕ):ℝ) + ((r.val+1:ℕ):ℝ) = (X m (r.val+1):ℝ) := by unfold X; push_cast; ring
  have y : ((54+9*m:ℕ):ℝ) + ((r.val+1:ℕ):ℝ) = (Y m (r.val+1):ℝ) := by unfold Y; push_cast; ring
  have a : ((51+2*m:ℕ):ℝ) + r.val = ((51+2*m+r.val:ℕ):ℝ) := by push_cast; ring
  have b : ((51+4*m:ℕ):ℝ) + r.val = ((51+4*m+r.val:ℕ):ℝ) := by push_cast; ring
  have c : ((51+m:ℕ):ℝ) + r.val = ((51+1*m+r.val:ℕ):ℝ) := by push_cast; ring
  have bx : 48 ≤ X m (r.val+1) := by unfold X; omega
  have by' : 48 ≤ Y m (r.val+1) := by unfold Y; omega
  have bz : 48 ≤ Z m j := by unfold Z; omega
  have diff : r.val+1-i.val = r.val-i.val+1 := by omega
  have run := linear_run [.add 40 8 26, .load 32 40, .mul 27 27 32, .add 40 10 26, .load 32 40, .mul 34 23 32, .add 40 7 26, .load 32 40, .div 32 32 27, .add 34 34 32, .add 26 26 2, .add 40 14 26, .load 32 40, .add 34 34 32, .add 40 15 26, .load 32 40, .mul 35 5 32, .add 35 3 35, .mul 35 28 35, .add 35 29 35, .add 29 29 28, .mul 28 28 5] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,g.av,g.az,g.one,g.two,g.prob,g.ver,g.vs,g.eight,h.table.a,h.rx,h.prob,h.ones,h.pow,er,x,y,a,b,c,addr_nat,g.d2,g.d4,g.d1,qstep M.W i r ir] at run
  refine ⟨_,run,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply h.table.keep; intro l hl; simp (disch := first | decide | omega) only [put_ne,put_eq]
  · simp (disch := decide) only [put_eq,put_ne]; exact h.ix
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]; exact (qsucc M.W i r).symm
  · simp (disch := decide) only [put_eq,put_ne]; rw [diff,pow_succ]
  · simp (disch := decide) only [put_eq,put_ne]; rw [diff,ones_next]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]; rfl
  · simp (disch := decide) only [put_eq,put_ne]; rfl
  · simp (disch := first | decide | omega) only [put_ne,put_eq]

private theorem take_run (M : Model m) (s : Mem) (i r : Fin m) (j n : ℕ) (ir : i ≤ r) (rj : r.val < j)
    (h : Trial M s j n i r.val) :
    ∃ t, Runs (tryChain ;; whenGt 30 34 takeChain) s t 25 ∧ Trial M t j n i (r.val+1) := by
  obtain ⟨t,rt,p,ix,rx,pr,pow,ones,v,z,x,y,tail⟩ := try_run M s i r j n ir h
  have inn := h.table.inside (r.val+1) (by omega) rj
  rcases le_or_gt (t 30) (t 34) with le|gt
  · refine ⟨t,(rt.seq (Runs.no le)).mono (by decide),p,ix,rx,pr,pow,ones,?_⟩
    rw [tail]
    exact row_next M.L (M.A n) _ j i r ir h.best inn h.table.final.1.1 (Or.inl ⟨by rwa [v,x] at le,v,z⟩)
  · have up := linear_run [.add 30 34 1, .add 31 35 1] rfl t
    simp (disch := decide) only [List.foldl_cons,List.foldl_nil,stepMem,put_eq,put_ne,p.base.z,add_zero,x,y] at up
    refine ⟨_,rt.seq (Runs.yes gt up),?_,?_,?_,?_,?_,?_,?_⟩
    · apply p.keep; intro l hl; simp (disch := first | decide | omega) only [put_ne,put_eq]
    · simp (disch := decide) only [put_eq,put_ne]; exact ix
    · simp (disch := decide) only [put_eq,put_ne]; exact rx
    · simp (disch := decide) only [put_eq,put_ne]; exact pr
    · simp (disch := decide) only [put_eq,put_ne]; exact pow
    · simp (disch := decide) only [put_eq,put_ne]; exact ones
    · have bz : 48 ≤ Z m j := by unfold Z; omega
      simp (disch := first | decide | omega) only [put_ne,put_eq]
      rw [tail]
      exact row_next M.L (M.A n) _ j i r ir h.best inn h.table.final.1.1 (Or.inr ⟨by rwa [v,x] at gt,rfl,rfl⟩)

private theorem scan_run (M : Model m) (s : Mem) (i : Fin m) (j n r : ℕ)
    (jm : j ≤ m) (ij : i.val < j) (lo : i.val ≤ r) (hi : r ≤ j) (h : Trial M s j n i r) :
    ∃ t, Runs scan s t (27*(j-r)+1) ∧ Plane M t j n (i.val+1) ∧ t 24 = i.val ∧
      Inner M.L (M.A n) (t (Z m j)) j i.val (t 30) (t 31) := by
  rcases hi.eq_or_lt with eq|lt
  · subst r
    exact ⟨s,(Runs.stop (by rw [h.table.jp,h.rx])).mono (by omega),h.table,h.ix,row_done h.best ij⟩
  · let a : Fin m := ⟨r,by omega⟩
    obtain ⟨t,rt,ht⟩ := take_run M s i a j n lo lt h
    obtain ⟨u,ru,hu⟩ := scan_run M t i j n (r+1) jm ij (by omega) lt ht
    have cmp : s 26 < s 22 := by rw [h.rx,h.table.jp]; exact_mod_cast lt
    exact ⟨u,(Runs.more cmp rt ru).mono (by omega),hu⟩
termination_by j-r


private def scoreRow := line [.sub 40 22 2, .add 40 11 40, .load 32 40, .add 34 30 32, .mul 34 34 34, .mul 32 4 23, .div 34 34 32, .add 40 12 22, .load 32 40, .add 34 34 32, .add 40 12 24, .load 36 40, .add 40 13 24, .load 37 40]
private def updatePair := line [.add 36 34 1, .add 37 31 1]
private def pickPair := whenGt 1 36 updatePair ;; whenGt 36 34 updatePair
private def storeRow := line [.add 40 12 24, .store 40 36, .add 40 13 24, .store 40 37, .add 40 14 24, .store 40 30, .add 40 15 24, .store 40 31]
private def row := startRow ;; scan ;; scoreRow ;; pickPair ;; storeRow

private theorem update_pair (s : Mem) (h : s 1 = 0) :
    Runs updatePair s (put (put s 36 (s 34)) 37 (s 31)) 2 := by
  have run := linear_run [.add 36 34 1, .add 37 31 1] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h,add_zero] at run
  exact run

private theorem pick_pair (s : Mem) (h : s 1 = 0) :
    ∃ t, Runs pickPair s t 6 ∧ (∀ l, l ≠ 36 → l ≠ 37 → t l = s l) ∧
      ((s 36 < 0 ∧ t 36 = s 34 ∧ t 37 = s 31) ∨
      (0 ≤ s 36 ∧ s 34 < s 36 ∧ t 36 = s 34 ∧ t 37 = s 31) ∨
      (0 ≤ s 36 ∧ s 36 ≤ s 34 ∧ t 36 = s 36 ∧ t 37 = s 37)) := by
  rcases lt_or_ge (s 36) (s 1) with neg|nn
  · have e : (put (put s 36 (s 34)) 37 (s 31)) 36 ≤ (put (put s 36 (s 34)) 37 (s 31)) 34 := by
      simp (disch := decide) only [put_eq,put_ne]; exact le_rfl
    refine ⟨_,((Runs.yes neg (update_pair s h)).seq (Runs.no e)).mono (by decide),?_,.inl ⟨by rwa [h] at neg,?_,?_⟩⟩
    · intro l hl hl'; simp (disch := first | decide | omega) only [put_ne,put_eq]
    · simp (disch := decide) only [put_eq,put_ne]
    · simp (disch := decide) only [put_eq,put_ne]
  · rcases lt_or_ge (s 34) (s 36) with lt|le
    · refine ⟨_,((Runs.no nn).seq (Runs.yes lt (update_pair s h))).mono (by decide),?_,
        .inr (.inl ⟨by rwa [h] at nn,lt,?_,?_⟩)⟩
      · intro l hl hl'; simp (disch := first | decide | omega) only [put_ne,put_eq]
      · simp (disch := decide) only [put_eq,put_ne]
      · simp (disch := decide) only [put_eq,put_ne]
    · exact ⟨_,((Runs.no nn).seq (Runs.no le)).mono (by decide), fun _ _ _ => rfl,
        .inr (.inr ⟨by rwa [h] at nn,le,rfl,rfl⟩)⟩

private noncomputable def trialCost (M : Model m) (s : Mem) (j n : ℕ) :=
  estimate (M.A n) (s 30 + fee M.L j) + s (V m j)

set_option maxHeartbeats 1200000 in
private theorem score_run (M : Model m) (s : Mem) (j n i : ℕ) (ij : i < j) (jm : j ≤ m)
    (p : Plane M s j n (i+1)) (e : s 24 = i) :
    ∃ t, Runs scoreRow s t 14 ∧ (∀ k, k < 32 ∨ 48 ≤ k → t k = s k) ∧
      t 34 = trialCost M s j n ∧ t 36 = s (V m i) ∧ t 37 = s (Z m i) := by
  have g := p.base
  have sub : (j:ℝ)-1 = ((j-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have a : ((51+5*m:ℕ):ℝ) + ((j-1:ℕ):ℝ) = ((51+5*m+(j-1):ℕ):ℝ) := by push_cast; ring
  have ch : s (51+5*m+(j-1)) = fee M.L j := by
    unfold fee
    rw [dif_pos (by omega)]
    exact g.d5 ⟨j-1,by omega⟩
  have b : ((51+6*m:ℕ):ℝ) + j = ((V m j):ℝ) := by unfold V; push_cast; ring
  have c : ((51+6*m:ℕ):ℝ) + i = ((V m i):ℝ) := by unfold V; push_cast; ring
  have d : ((52+7*m:ℕ):ℝ) + i = ((Z m i):ℝ) := by unfold Z; push_cast; ring
  have bv : 48 ≤ V m j := by unfold V; omega
  have bi : 48 ≤ V m i := by unfold V; omega
  have bz : 48 ≤ Z m i := by unfold Z; omega
  have run := linear_run [.sub 40 22 2, .add 40 11 40, .load 32 40, .add 34 30 32, .mul 34 34 34, .mul 32 4 23, .div 34 34 32, .add 40 12 22, .load 32 40, .add 34 34 32, .add 40 12 24, .load 36 40, .add 40 13 24, .load 37 40] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,g.one,p.jp,g.fee,g.four,p.a,g.dv,g.dz,e,sub,a,b,c,d,addr_nat,ch] at run
  refine ⟨_,run,?_,?_,?_,?_⟩
  · intro k hk; simp (disch := first | decide | omega) only [put_ne,put_eq]
  · simp (disch := decide) only [put_eq,put_ne]; rw [trialCost,estimate,sq]
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]

private theorem choose_run (M : Model m) (s : Mem) (j n i : ℕ) (ij : i < j) (jm : j ≤ m)
    (p : Plane M s j n (i+1)) (e : s 24 = i)
    (inn : Inner M.L (M.A n) (s (Z m j)) j i (s 30) (s 31)) :
    ∃ t, Runs (scoreRow ;; pickPair) s t 20 ∧ Plane M t j n (i+1) ∧ t 24 = i ∧
      Inner M.L (M.A n) (t (Z m j)) j i (t 30) (t 31) ∧ Best M j (n+1) i (t 36) (t 37) := by
  obtain ⟨v,r,keep,val,old,word⟩ := score_run M s j n i ij jm p e
  obtain ⟨t,ht,save,pick⟩ := pick_pair v ((keep 1 (by omega)).trans p.base.z)
  have same (k) (hk : k < 32 ∨ 48 ≤ k) : t k = s k := (save k (by omega) (by omega)).trans (keep _ hk)
  refine ⟨t,r.seq ht,p.keep (fun k hk => same k (by omega)),(same 24 (by omega)).trans e,?_,?_⟩
  · rw [same (Z m j) (by unfold Z; omega),same 30 (by omega),same 31 (by omega)]
    exact inn
  · rw [val,old,word,keep 31 (by omega)] at pick
    exact best_step M ij jm (p.old i (by omega)) p.final inn pick

set_option maxHeartbeats 1200000 in
private theorem store_run (M : Model m) (s : Mem) (j n i : ℕ) (ij : i < j) (jm : j ≤ m)
    (p : Plane M s j n (i+1)) (e : s 24 = i)
    (inn : Inner M.L (M.A n) (s (Z m j)) j i (s 30) (s 31)) (b : Best M j (n+1) i (s 36) (s 37)) :
    ∃ t, Runs storeRow s t 8 ∧ Plane M t j n i ∧ t 24 = i := by
  have a0 : ((51+6*m:ℕ):ℝ) + i = ((V m i):ℝ) := by unfold V; push_cast; ring
  have b0 : 48 ≤ V m i := by unfold V; omega
  have a1 : ((52+7*m:ℕ):ℝ) + i = ((Z m i):ℝ) := by unfold Z; push_cast; ring
  have b1 : 48 ≤ Z m i := by unfold Z; omega
  have a2 : ((53+8*m:ℕ):ℝ) + i = ((X m i):ℝ) := by unfold X; push_cast; ring
  have b2 : 48 ≤ X m i := by unfold X; omega
  have a3 : ((54+9*m:ℕ):ℝ) + i = ((Y m i):ℝ) := by unfold Y; push_cast; ring
  have b3 : 48 ≤ Y m i := by unfold Y; omega
  have g := p.base
  have run := linear_run [.add 40 12 24, .store 40 36, .add 40 13 24, .store 40 37, .add 40 14 24, .store 40 30, .add 40 15 24, .store 40 31] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,g.dv,g.dz,g.av,g.az,e,a0,a1,a2,a3,addr_nat] at run
  refine ⟨_,run,?_,?_⟩
  · constructor
    · apply g.keep; intro k hk; unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.jp
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.a
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.left
    · unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.final
    · intro k hk; unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.old k (by omega)
    · intro k hk kj
      rcases hk.eq_or_lt with eq|lt
      · subst k; unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact b
      · unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.new k lt kj
    · intro k hk kj
      rcases hk.eq_or_lt with eq|lt
      · subst k; unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact inn
      · unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact p.inside k lt kj
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact e

private theorem row_run (M : Model m) (s : Mem) (j n i : ℕ) (ij : i < j) (jm : j ≤ m)
    (p : Plane M s j n (i+1)) (e : s 24 = ((i+1:ℕ):ℝ)) :
    ∃ t, Runs row s t (27*m+46) ∧ Plane M t j n i ∧ t 24 = i := by
  let k : Fin m := ⟨i,by omega⟩
  obtain ⟨u,ru,hu⟩ := start_run M s k j n ij p e
  obtain ⟨v,rv,hv,ev,inn⟩ := scan_run M u k j n i jm ij le_rfl ij.le hu
  obtain ⟨w,rw,hw,ew,y,b⟩ := choose_run M v j n i ij jm hv ev inn
  obtain ⟨t,rt,post⟩ := store_run M w j n i ij jm hw ew y b
  exact ⟨t,(ru.seq (rv.seq (rw.seq rt))).mono (by omega),post⟩

private theorem rows_run (M : Model m) (s : Mem) (j n i : ℕ) (ij : i ≤ j) (jm : j ≤ m)
    (p : Plane M s j n i) (e : s 24 = i) :
    ∃ t, Runs (loopGt 24 1 row) s t ((27*m+48)*i+1) ∧ Plane M t j n 0 := by
  induction i generalizing s with
  | zero =>
    exact ⟨s,(Runs.stop (by rw [e,p.base.z];simp)).mono (by omega),p⟩
  | succ i ih =>
    obtain ⟨u,ru,hu,eu⟩ := row_run M s j n i ij jm p e
    obtain ⟨v,rv,hv⟩ := ih u (by omega) hu eu
    have gt : s 1 < s 24 := by rw [e,p.base.z]; positivity
    exact ⟨v,(Runs.more gt ru rv).mono (by rw [Nat.mul_succ]; omega),hv⟩

private def startPlane := line [.add 24 22 1, .add 40 13 22, .load 32 40, .add 32 32 16, .add 40 14 22, .store 40 1, .add 40 15 22, .store 40 32]
private def nextWeight := line [.mul 23 23 17, .sub 25 25 2]
private def layer := startPlane ;; loopGt 24 1 row ;; nextWeight
private def startGrid := line [.add 23 19 1, .add 25 18 1]
private def down := line [.sub 22 22 2]
private def edge := startGrid ;; loopGt 25 1 layer ;; down
private def dp := loopGt 22 1 edge

private theorem plane_run (M : Model m) (s : Mem) (j n : ℕ) (jm : j ≤ m)
    (h : Grid M s j n) : ∃ t, Runs startPlane s t 8 ∧ Plane M t j n j ∧ t 24 = j := by
  have g := h.base
  have a0 : ((52+7*m:ℕ):ℝ) + j = ((Z m j):ℝ) := by unfold Z; push_cast; ring
  have b0 : 48 ≤ Z m j := by unfold Z; omega
  have a1 : ((53+8*m:ℕ):ℝ) + j = ((X m j):ℝ) := by unfold X; push_cast; ring
  have b1 : 48 ≤ X m j := by unfold X; omega
  have a2 : ((54+9*m:ℕ):ℝ) + j = ((Y m j):ℝ) := by unfold Y; push_cast; ring
  have b2 : 48 ≤ Y m j := by unfold Y; omega
  have run := linear_run [.add 24 22 1, .add 40 13 22, .load 32 40, .add 32 32 16, .add 40 14 22, .store 40 1, .add 40 15 22, .store 40 32] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,g.dz,g.av,g.az,g.half,g.z,h.jp,a0,a1,a2,addr_nat,add_zero] at run
  refine ⟨_,run,?_,?_⟩
  · constructor
    · apply g.keep; intro k hk; unfold X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.jp
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.a
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.left
    · unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.final
    · intro k hk; unfold V Z X Y; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.old k hk
    · intro k hk kj; omega
    · intro k hk kj
      have eq : k = j := by omega
      subst k; unfold X Y Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact inner_base _ _ _ _
  · simp (disch := first | decide | omega) only [put_ne,put_eq]

private theorem next_run (M : Model m) (s : Mem) (j n : ℕ) (nj : n < M.N)
    (h : Plane M s j n 0) : ∃ t, Runs nextWeight s t 2 ∧ Grid M t j (n+1) := by
  have sub : ((M.N-n:ℕ):ℝ)-1 = ((M.N-(n+1):ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring
  have mul : M.A n * (1+M.ε) = M.A (n+1) := by
    unfold Model.A weight
    rw [pow_succ (1+M.ε) n, mul_assoc]
  have run := linear_run [.mul 23 23 17, .sub 25 25 2] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.a,h.base.grow,h.left,h.base.one,sub,mul] at run
  refine ⟨_,run,?_,?_,?_,?_,?_,?_⟩
  · apply h.base.keep; intro k hk; simp (disch := first | decide | omega) only [put_ne,put_eq]
  · simp (disch := decide) only [put_eq,put_ne]; exact h.jp
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]
  · unfold V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.final
  · intro k hk; unfold V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.new k (by omega) hk

private theorem layer_run (M : Model m) (s : Mem) (j n : ℕ) (jm : j ≤ m) (nn : n < M.N)
    (h : Grid M s j n) : ∃ t, Runs layer s t ((27*m+48)*m+11) ∧ Grid M t j (n+1) := by
  obtain ⟨u,ru,hu,eu⟩ := plane_run M s j n jm h
  obtain ⟨v,rv,hv⟩ := rows_run M u j n j le_rfl jm hu eu
  obtain ⟨t,rt,ht⟩ := next_run M v j n nn hv
  have := Nat.mul_le_mul_left (27*m+48) jm
  exact ⟨t,(ru.seq (rv.seq rt)).mono (by omega),ht⟩

private def layerTime (m : ℕ) := (27*m+48)*m+13

private theorem layers_run (M : Model m) (s : Mem) (j n : ℕ) (jm : j ≤ m) (nn : n ≤ M.N)
    (h : Grid M s j n) :
    ∃ t, Runs (loopGt 25 1 layer) s t (layerTime m*(M.N-n)+1) ∧ Grid M t j M.N := by
  rcases nn.eq_or_lt with e|e
  · subst n
    exact ⟨s,(Runs.stop (by rw [h.base.z,h.left]; simp)).mono (by omega),h⟩
  · have gt : s 1 < s 25 := by rw [h.base.z,h.left]; exact_mod_cast (show 0 < M.N-n by omega)
    obtain ⟨u,ru,hu⟩ := layer_run M s j n jm e h
    obtain ⟨v,rv,hv⟩ := layers_run M u j (n+1) jm e hu
    refine ⟨v,(Runs.more gt ru rv).mono ?_,hv⟩
    rw [show M.N-n = M.N-(n+1)+1 by omega,Nat.mul_succ]
    unfold layerTime; omega
termination_by M.N-n

private theorem start_grid_run (M : Model m) (s : Mem) (j : ℕ) (h : Edge M s j) :
    ∃ t, Runs startGrid s t 2 ∧ Grid M t j 0 := by
  have run := linear_run [.add 23 19 1, .add 25 18 1] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.base.initial,h.base.z,h.base.count,add_zero] at run
  refine ⟨_,run,?_,?_,?_,?_,?_,?_⟩
  · apply h.base.keep; intro k hk; simp (disch := first | decide | omega) only [put_ne,put_eq]
  · simp (disch := decide) only [put_eq,put_ne]; exact h.jp
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]; rfl
  · unfold V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.final
  · intro k hk; unfold V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.old k hk

private theorem down_run (M : Model m) (s : Mem) (j : ℕ) (jm : j < m) (h : Grid M s (j+1) M.N) :
    ∃ t, Runs down s t 1 ∧ Edge M t j := by
  have inner (k) (hk : k ≤ j) := best_down M (show k < j+1 by omega) (h.old k (by omega))
  have sub : ((j+1:ℕ):ℝ)-1 = j := by push_cast; ring
  have run := linear_run [.sub 22 22 2] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.jp,h.base.one,sub] at run
  refine ⟨_,run,?_,?_,?_,?_⟩
  · apply h.base.keep; intro k hk; simp (disch := first | decide | omega) only [put_ne,put_eq]
  · simp (disch := decide) only [put_eq,put_ne]
  · unfold V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact best_final M jm (inner j le_rfl)
  · intro k hk; unfold V Z; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact inner k hk.le

private theorem dp_run (M : Model m) (s : Mem) (j : ℕ) (jm : j ≤ m) (h : Edge M s j) :
    ∃ t, Runs dp s t ((layerTime m * M.N + 6)*j+1) ∧ Edge M t 0 := by
  induction j generalizing s with
  | zero => exact ⟨s,(Runs.stop (by rw [h.jp,h.base.z]; simp)).mono (by omega),h⟩
  | succ j ih =>
    have lt : s 1 < s 22 := by rw [h.base.z,h.jp]; positivity
    obtain ⟨u,ru,hu⟩ := start_grid_run M s (j+1) h
    obtain ⟨v,rv,hv⟩ := layers_run M u (j+1) 0 jm (Nat.zero_le _) hu
    obtain ⟨w,rw,hw⟩ := down_run M v j jm hv
    obtain ⟨t,rt,ht⟩ := ih w (by omega) hw
    refine ⟨t,(Runs.more lt (ru.seq (rv.seq rw)) rt).mono ?_,ht⟩
    rw [Nat.mul_succ,Nat.sub_zero]; omega

private theorem bits (t : Task m) (i : Fin m) (p : Prop) [Decidable p] :
    let d : ℝ := tagTask t i + if p then 4 else 0
    taskBit d = tagTask t i ∧ jobBit d = (if p then 1 else 0) := by
  dsimp only
  unfold taskBit jobBit tagTask
  split_ifs <;> norm_num

private theorem output_correct (M : Model m) (s : Mem) (h : Edge M s 0) {opt : ℝ}
    (ho : IsLongRunMinimum M.W M.L opt) (out : Mem)
    (task : ∀ i : Fin m, out (i.val+1) = taskBit (atDigit (s (Z m 0)) i.val))
    (job : ∀ i : Fin m, out (m+1+i.val) = jobBit (atDigit (s (Z m 0)) i.val)) :
    ∃ tasks jobs, IsStrategy M.W tasks ∧ IsJobDesign tasks jobs ∧
      EncodesStrategy tasks out ∧ EncodesJobs jobs out ∧ longRunCost M.W M.L jobs ≤ (1+M.ε)*opt := by
  obtain ⟨_,js,⟨p,ne⟩,cost,enc⟩ := h.final.1
  have strat : IsStrategy M.W js.flatten := by
    rcases path_segment M.W p rfl with ⟨e,_⟩ | ⟨u,rest,hf,he,hc,hl⟩
    · have := M.W.nonempty; omega
    · exact ⟨hc,by rw [hf]; simp [show u.start = M.W.first from Fin.ext he],hl⟩
  have empty : js ≠ [] := by intro e; subst js; simp [IsStrategy] at strat
  refine ⟨js.flatten,js,strat,⟨empty,ne,rfl⟩,?_,?_,?_⟩
  · intro t ht i lo hi
    obtain ⟨ts,hts,mem⟩ := List.mem_flatten.mp ht
    rw [task]
    have d := enc ts hts t mem i lo hi
    rw [Nat.sub_zero] at d
    rw [d]
    exact (bits t i (ts.getLast? = some t ∧ i = t.finish)).1
  · intro ts hts t mem i lo hi
    rw [job]
    have d := enc ts hts t mem i lo hi
    rw [Nat.sub_zero] at d
    rw [d]
    exact (bits t i (ts.getLast? = some t ∧ i = t.finish)).2
  · rw [← total_eq M.L p ne]
    obtain ⟨tasks,jobs,st,design,eq⟩ := ho.1
    have path : Path 0 m jobs.flatten := by rw [design.2.2]; exact strategy_path _ st
    rw [← total_eq M.L path design.2.1] at eq
    have lim : totalCost M.L jobs ≤ M.U^2 := eq.le.trans (opt_bound M.L M.bp M.costs ho)
    exact cost.trans ((h.final.2 jobs ⟨path,design.2.1⟩ lim).trans (by rw [eq]))

private def openWord := line [.load 23 13, .add 22 1 1, .add 13 12 0]
private def unpackOne := line [.div 24 23 5, .floor 24 24, .mul 25 5 24, .sub 25 23 25, .div 26 25 4, .floor 26 26, .mul 27 4 26, .sub 27 25 27, .add 40 12 22, .store 40 27, .add 40 13 22, .store 40 26, .add 23 24 1, .add 22 22 2]
private def recenter := line [.sub 4 12 2, .add 0 0 0]
private def writeOut := openWord ;; loopGt 0 22 unpackOne ;; recenter ;; finishCode

private structure Peel (m k : ℕ) (s : Mem) (z : ℝ) : Prop where
  size : s 0 = m
  zero : s 1 = 0
  one : s 2 = 1
  four : s 4 = 4
  eight : s 5 = 8
  task : s 12 = ((51+6*m:ℕ):ℝ)
  job : s 13 = ((51+7*m:ℕ):ℝ)
  ix : s 22 = k
  word : s 23 = shift^[k] z
  tasks : ∀ i, i < k → s (51+6*m+i) = taskBit (atDigit z i)
  jobs : ∀ i, i < k → s (51+7*m+i) = jobBit (atDigit z i)

private theorem open_word (M : Model m) (s : Mem) (h : Edge M s 0) :
    ∃ t, Runs openWord s t 3 ∧ Peel m 0 t (s (Z m 0)) := by
  have g := h.base
  have a : ((51+6*m:ℕ):ℝ)+m = ((51+7*m:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.load 23 13, .add 22 1 1, .add 13 12 0] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,g.z,g.dz,g.dv,g.m0,a,addr_nat,add_zero] at run
  refine ⟨_,run,?_⟩
  constructor
  · simp (disch := decide) only [put_eq,put_ne]; exact g.m0
  · simp (disch := decide) only [put_eq,put_ne]; exact g.z
  · simp (disch := decide) only [put_eq,put_ne]; exact g.one
  · simp (disch := decide) only [put_eq,put_ne]; exact g.four
  · simp (disch := decide) only [put_eq,put_ne]; exact g.eight
  · simp (disch := decide) only [put_eq,put_ne]; exact g.dv
  · simp (disch := decide) only [put_eq,put_ne]
  · simp (disch := decide) only [put_eq,put_ne]; simp
  · simp (disch := decide) only [put_eq,put_ne]; rfl
  · intro i hi; omega
  · intro i hi; omega

set_option maxHeartbeats 1200000 in
private theorem peel_run (s : Mem) (z : ℝ) (k : ℕ) (hk : k < m) (h : Peel m k s z) :
    ∃ t, Runs unpackOne s t 14 ∧ Peel m (k+1) t z := by
  have a : ((51+6*m:ℕ):ℝ)+k = ((51+6*m+k:ℕ):ℝ) := by push_cast; ring
  have b : ((51+7*m:ℕ):ℝ)+k = ((51+7*m+k:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.div 24 23 5, .floor 24 24, .mul 25 5 24, .sub 25 23 25, .div 26 25 4, .floor 26 26, .mul 27 4 26, .sub 27 25 27, .add 40 12 22, .store 40 27, .add 40 13 22, .store 40 26, .add 23 24 1, .add 22 22 2] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.eight,h.four,h.ix,h.task,h.job,h.word,h.zero,h.one,a,b,addr_nat,add_zero] at run
  refine ⟨_,run,?_⟩
  constructor
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.size
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.zero
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.one
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.four
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.eight
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.task
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.job
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; push_cast; rfl
  · simp (disch := first | decide | omega) only [put_ne,put_eq]; rw [Function.iterate_succ_apply']; rfl
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; rfl
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.tasks i lt
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; rfl
    · simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.jobs i lt

private theorem peel_all (s : Mem) (z : ℝ) (k : ℕ) (hk : k ≤ m) (h : Peel m k s z) :
    ∃ t, Runs (loopGt 0 22 unpackOne) s t (16*(m-k)+1) ∧ Peel m m t z := by
  rcases hk.eq_or_lt with eq|lt
  · subst k; exact ⟨s,(Runs.stop (by rw [h.size,h.ix])).mono (by omega),h⟩
  · have gt : s 22 < s 0 := by rw [h.ix,h.size]; exact_mod_cast lt
    obtain ⟨u,ru,hu⟩ := peel_run s z k lt h
    obtain ⟨t,rt,ht⟩ := peel_all u z (k+1) lt hu
    exact ⟨t,(Runs.more gt ru rt).mono (by omega),ht⟩
termination_by m-k

private theorem copy_result (s : Mem) (z : ℝ) (h : Peel m m s z) :
    ∃ t, Runs (recenter ;; finishCode) s t (12*m+20) ∧
      (∀ i : Fin m, t (i.val+1) = taskBit (atDigit z i.val)) ∧
      (∀ i : Fin m, t (m+1+i.val) = jobBit (atDigit z i.val)) := by
  have a : ((51+6*m:ℕ):ℝ)-1 = ((outBase (2*m)):ℝ) := by unfold outBase; push_cast; ring
  have b : (m:ℝ) + m = ((2*m:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.sub 4 12 2, .add 0 0 0] rfl s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.task,h.one,h.size,a,b] at run
  let u := put (put s 4 (outBase (2*m))) 0 (2*m:ℕ)
  have eu : u 4 = (outBase (2*m):ℝ) := by unfold u; simp (disch := decide) only [put_eq,put_ne]
  obtain ⟨t,rt,ht⟩ := finish_run u (fun k => u (outBase (2*m)+k)) (put_eq _ _ _) eu (by intros; rfl)
  refine ⟨t,(run.seq rt).mono (by omega),?_,?_⟩
  · intro i
    rw [ht (i.val+1) (by omega) (by omega)]
    change u _ = _
    rw [show outBase (2*m)+(i.val+1) = 51+6*m+i.val by unfold outBase; omega]
    unfold u; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.tasks i.val i.isLt
  · intro i
    rw [ht (m+1+i.val) (by omega) (by omega)]
    change u _ = _
    rw [show outBase (2*m)+(m+1+i.val) = 51+7*m+i.val by unfold outBase; omega]
    unfold u; simp (disch := first | decide | omega) only [put_ne,put_eq]; exact h.jobs i.val i.isLt

private theorem write_out (M : Model m) (s : Mem) (h : Edge M s 0) :
    ∃ t, Runs writeOut s t (28*m+24) ∧
      (∀ i : Fin m, t (i.val+1) = taskBit (atDigit (s (Z m 0)) i.val)) ∧
      (∀ i : Fin m, t (m+1+i.val) = jobBit (atDigit (s (Z m 0)) i.val)) := by
  obtain ⟨u,ru,hu⟩ := open_word M s h
  obtain ⟨v,rv,hv⟩ := peel_all u _ 0 (Nat.zero_le _) hu
  obtain ⟨t,rt,post⟩ := copy_result v _ hv
  exact ⟨t,(ru.seq (rv.seq rt)).mono (by omega),post⟩

private def longProgram := setup ;; dp ;; writeOut

private theorem timing (M : Model m) :
    ((53*m+78 + ((layerTime m*M.N+6)*m+1 + (28*m+24)):ℕ):ℝ) ≤
    1700 * (m:ℝ)^4 * accuracyFactor M.ε ^ 2 * complexityLog M.U ^ 2 := by
  let x : ℝ := m
  let a := accuracyFactor M.ε
  let b := complexityLog M.U
  have x1 : 1 ≤ x := by unfold x; exact_mod_cast M.W.nonempty
  have ax : 1 ≤ a := le_max_left _ _
  have bx : 1 ≤ b := le_max_left _ _
  have ab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ax bx
  have xp : 0 < x := by linarith
  have abp : 0 < a*b := by linarith
  have nc : (M.N:ℝ) ≤ 17 * (a*b) := by rw [← mul_assoc]; exact count_le M.up M.ep
  have l : (layerTime m:ℝ) ≤ 88*x^2 := by
    unfold layerTime; push_cast; unfold x at *; nlinarith
  have u : (layerTime m:ℝ) * M.N * x ≤ 1496*x^3*(a*b) := by
    calc
      _ ≤ (88*x^2)*(17*(a*b))*x := mul_le_mul_of_nonneg_right
        (mul_le_mul l nc (by positivity) (by positivity)) xp.le
      _ = _ := by ring
  have p : x^3*(a*b) ≤ x^4*(a*b)^2 := by
    exact mul_le_mul (pow_le_pow_right₀ x1 (by decide)) (by nlinarith) abp.le (by positivity)
  have q : x ≤ x^4*(a*b)^2 := by
    exact le_trans (le_self_pow₀ x1 (by decide : 4 ≠ 0))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ab))
  push_cast
  change 53*x+78 + (((layerTime m:ℝ)*M.N+6)*x+1 + (28*x+24)) ≤ 1700*x^4*a^2*b^2
  linarith only [x1,u,p,q]

end LRProof

open LRProof

theorem solution :
    ∃ (P : List RAMInstr) (C : ℝ), 0 < C ∧
      ∀ {m : ℕ} (W : Workflow m) (L : LongRunData W) (B ε OPT : ℝ),
        0 < B → 0 < ε → CostsBounded W L B → IsLongRunMinimum W L OPT →
        RAMHaltsWithin P (longRunInput W L B ε)
          (C * (m : ℝ) ^ 4 * accuracyFactor ε ^ 2 * complexityLog ((m : ℝ) * B) ^ 2)
          (fun mem => ∃ tasks jobs, IsStrategy W tasks ∧ IsJobDesign tasks jobs ∧
            EncodesStrategy tasks mem ∧ EncodesJobs jobs mem ∧
            longRunCost W L jobs ≤ (1 + ε) * OPT) := by
  refine ⟨longProgram.emit 0,1700,by norm_num,?_⟩
  intro m W L B ε opt hb he costs ho
  let M : Model m := ⟨W,L,B,ε,hb,he,costs⟩
  obtain ⟨s,rs,hs⟩ := setup_run M
  obtain ⟨v,rv,hv⟩ := dp_run M s m le_rfl hs
  obtain ⟨t,rt,task,job⟩ := write_out M v hv
  exact halt_run (rs.seq (rv.seq rt)) (timing M) (output_correct M v hv ho t task job)

