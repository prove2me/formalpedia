-- Prove2me | solution 1 for AIWorkflow.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:27:36.10235+00:00
-- url     : https://prove2.me/submissions/0f1d582c-6550-4639-8443-bcf633229444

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
  line [.const 1 4096, .div 0 0 1, .const 1 1, .const 2 6, .add 3 0 0, .add 3 3 0, .const 4 21])
private def copyIn := line [.load 6 3, .add 5 3 4, .store 5 6, .sub 3 3 1]
private def restoreCode : Cmd :=
  ((((((line [.const 5 64, .mul 5 5 0] ;;
  line [.load 22 5, .add 5 5 5]) ;;
  line [.load 23 5, .add 5 5 5]) ;;
  line [.load 24 5, .add 5 5 5]) ;;
  line [.load 25 5, .add 5 5 5]) ;;
  line [.load 26 5, .add 5 5 5]) ;;
  line [.load 27 5, .add 5 5 5])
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
  offset : s 4 = 21
  saved : s (64*m) = src 1 ∧ s (128*m) = src 2 ∧ s (256*m) = src 3 ∧ s (512*m) = src 4 ∧ s (1024*m) = src 5 ∧ s (2048*m) = src 6
  low : ∀ i, 6 < i → i ≤ k → s i = src i
  high : ∀ i, k < i → i ≤ 3*m → s (21+i) = src i

private theorem config_run (s : Mem) (m : ℕ) (h0 : s 0 = ((4096*m:ℕ):ℝ)) :
    Runs (line [.const 1 4096, .div 0 0 1, .const 1 1, .const 2 6, .add 3 0 0, .add 3 3 0, .const 4 21]) s
      (put (put (put (put (put (put (put s 1 4096) 0 m) 1 1) 2 6) 3 ((m:ℝ)+m)) 3 ((3*m:ℕ):ℝ)) 4 21) 7 := by
  have run := linear_run [.const 1 4096, .div 0 0 1, .const 1 1, .const 2 6, .add 3 0 0, .add 3 3 0, .const 4 21] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne,h0] at run
  have e : ((4096*m:ℕ):ℝ) / 4096 = (m:ℝ) := by push_cast; ring
  have f : (m:ℝ)+m+m = ((3*m:ℕ):ℝ) := by push_cast; ring
  norm_num only [Rat.cast_ofNat, Rat.cast_one, e, f] at run
  exact run

private theorem init_run (s : Mem) (hm : 0 < m) (hs : s 0 = m) :
    ∃ t, Runs initCode s t 25 ∧ Invariant s t m (3*m) := by
  have run := linear_run [.add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0] (by decide) s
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

private theorem copy_in (src s : Mem) (hm : 0 < m) (k : ℕ) (hk : k ≤ 3*m)
    (h : Invariant src s m k) :
    ∃ t, Runs (loopGt 3 2 copyIn) s t (6*k+1) ∧ t 0 = m ∧
      (t (64*m) = src 1 ∧ t (128*m) = src 2 ∧ t (256*m) = src 3 ∧ t (512*m) = src 4 ∧ t (1024*m) = src 5 ∧ t (2048*m) = src 6) ∧
      ∀ i, 6 < i → i ≤ 3*m → t (21+i) = src i := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases h6 : 6 < k
    · have e : s 2 < s 3 := by rw [h.atK,h.six]; exact_mod_cast h6
      have ea : (k:ℝ) + 21 = ((21+k:ℕ):ℝ) := by push_cast; ring
      have eb : (k:ℝ) - 1 = ((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have run := linear_run [.load 6 3, .add 5 3 4, .store 5 6, .sub 3 3 1] (by decide) s
      simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
      simp (disch := omega) only [put_eq, put_ne, h.atK,h.one,h.offset,ea,eb,addr_nat] at run
      let t := put (put (put (put s 6 (s k)) 5 ((21+k:ℕ):ℝ)) (21+k) (s k)) 3 ((k-1:ℕ):ℝ)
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
    (high : ∀ i, 6 < i → i ≤ 3*m → s (21+i) = src i) :
    ∃ t, Runs restoreCode s t 14 ∧ t 0 = m ∧ ∀ i, 1 ≤ i → i ≤ 3*m → t (21+i) = src i := by
  have run := linear_run [.const 5 64, .mul 5 5 0] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := omega) only [put_eq, put_ne,hs] at run
  norm_num only [Rat.cast_ofNat] at run
  have r0 := run
  have r1 := r0.seq (restore_run _ 22 (64*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r2 := r1.seq (restore_run _ 23 (128*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r3 := r2.seq (restore_run _ 24 (256*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r4 := r3.seq (restore_run _ 25 (512*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r5 := r4.seq (restore_run _ 26 (1024*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  have r6 := r5.seq (restore_run _ 27 (2048*m)
    (by simp only [put_eq]; push_cast; ring) (by omega))
  refine ⟨_, r6, ?_, ?_⟩
  · simp (disch := omega) only [put_eq, put_ne]; exact hs
  · intro i hi hj
    by_cases e : 6 < i
    · simp (disch := omega) only [put_eq, put_ne]; exact high i e hj
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := saved
      interval_cases i <;> simp (disch := omega) only [put_eq,put_ne,s1,s2,s3,s4,s5,s6, Nat.reduceAdd]

private theorem prepare_run (s : Mem) (hm : 0 < m) (hs : s 0 = (m:ℝ)) :
    ∃ t, Runs prepare s t (18*m+40) ∧ t 0 = m ∧ ∀ i, 1 ≤ i → i ≤ 3*m → t (21+i) = s i := by
  obtain ⟨u,h1,h2⟩ := init_run s hm hs
  obtain ⟨v,h3,h4,h5,h6⟩ := copy_in s u hm _ le_rfl h2
  obtain ⟨t,h7,h8⟩ := restore_code s v hm h4 h5 h6
  exact ⟨t, (h1.seq (h3.seq h7)).mono (by omega),h8⟩

private def outBase (m : ℕ) := 21+3*m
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

private inductive Plan (W : Workflow m) : ℕ → ℝ → Prop where
  | done : Plan W m 0
  | cons (t : Task m) {c : ℝ} (p : Plan W (t.finish.val + 1) c) :
      Plan W t.start.val (taskTime W t + c)

private theorem time_nn (W : Workflow m) (t : Task m) : 0 ≤ taskTime W t := by
  unfold taskTime
  split
  · exact div_nonneg (W.verifyTime_pos _).le (prod_nonneg fun i _ => (W.success_pos i).le)
  · exact W.manualTime_nonneg _

private theorem plan_nn {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) : 0 ≤ c := by
  induction p with
  | done => exact le_rfl
  | cons t _ ih => exact add_nonneg (time_nn W t) ih

private theorem plan_ne (W : Workflow m) {k : ℕ} (hk : k ≤ m) : {c | Plan W k c}.Nonempty := by
  rcases hk.eq_or_lt with h|h
  · subst k; exact ⟨0,.done⟩
  let t : Task m := ⟨⟨k,h⟩, W.last, by simp [Workflow.last, Fin.le_def]; omega, true, by simp⟩
  have e : t.finish.val + 1 = m := by simp [t, Workflow.last]; omega
  exact ⟨_, .cons t (c := 0) (by rw [e]; exact .done)⟩

private noncomputable def price (W : Workflow m) (k : ℕ) := sInf {c | Plan W k c}

private theorem price_le {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) : price W k ≤ c :=
  csInf_le ⟨0, fun _ h => plan_nn h⟩ p


private theorem price_end (W : Workflow m) : price W m = 0 := by
  refine le_antisymm (price_le .done) (le_csInf (plan_ne W le_rfl) ?_)
  exact fun _ h => plan_nn h

private theorem optimality (W : Workflow m) {tasks : List (Task m)} (h : IsStrategy W tasks) :
    price W 0 ≤ shortRunCost W tasks := by
  apply price_le
  obtain ⟨hc,ha,hb⟩ := h
  have suff : ∀ (l : List (Task m)), ConsecutiveTasks l →
      ∀ k, l.head?.map (fun t => t.start.val) = some k → l.getLast?.map Task.finish = some W.last →
      Plan W k (shortRunCost W l) := by
    intro l hl
    induction hl with
    | single t =>
      intro k hk he
      simp at hk he
      subst k
      have e : t.finish.val + 1 = m := by rw [he]; simp [Workflow.last]; have := W.nonempty; omega
      have p : Plan W (t.finish.val + 1) 0 := by rw [e]; exact .done
      simpa [shortRunCost] using Plan.cons t p
    | cons t u rest adj _ ih =>
      intro k hk he
      simp at hk
      subst k
      have p := ih u.start.val rfl (by simpa using he)
      rw [← adj] at p
      simpa [shortRunCost] using Plan.cons t p
  refine suff tasks hc 0 ?_ hb
  simpa [Option.map_map, Function.comp_def, Workflow.first] using congrArg (Option.map Fin.val) ha

private def marker (t : Task m) : ℕ := if t.ai then t.finish.val + 1 else 0
private noncomputable def score (W : Workflow m) (t : Task m) :=
  taskTime W t + price W (t.finish.val+1)

private def Pick (W : Workflow m) (i : Fin m) (j : ℕ) (v code : ℝ) : Prop :=
  (∃ t : Task m, t.start = i ∧ score W t = v ∧ (marker t : ℝ) = code) ∧
  ∀ t : Task m, t.start = i → t.ai = false ∨ t.finish.val < j → v ≤ score W t

private theorem pick_start (W : Workflow m) (i : Fin m) :
    Pick W i i.val (W.manualTime i + price W (i.val+1)) 0 := by
  refine ⟨⟨⟨i,i,le_rfl,false,fun _ => rfl⟩,rfl,by simp [score,taskTime],by simp [marker]⟩,?_⟩
  intro t h e
  have a := t.start_le_finish
  have b : t.ai = false := e.resolve_right (by omega)
  simp [score,taskTime,b,← t.manual_singleton b,h]

private noncomputable def crossCost (W : Workflow m) (i j : Fin m) :=
  W.verifyTime j / (∏ k ∈ Icc i j, W.success k) + price W (j.val+1)

private theorem pick_step (W : Workflow m) (i j : Fin m) (hij : i ≤ j)
    {v c : ℝ} (h : Pick W i j.val v c) {w d : ℝ}
    (ch : (v ≤ crossCost W i j ∧ w = v ∧ d = c) ∨
      (crossCost W i j < v ∧ w = crossCost W i j ∧ d = ((j.val+1:ℕ):ℝ))) :
    Pick W i (j.val+1) w d := by
  constructor
  · rcases ch with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact h.1
    · exact ⟨⟨i,j,hij,true,by simp⟩,rfl,by simp [score,taskTime,chainSuccess,crossCost],rfl⟩
  · intro t he ht
    by_cases e : t.ai = false ∨ t.finish.val < j.val
    · have b := h.2 t he e
      rcases ch with ⟨_,rfl,_⟩|⟨a,rfl,_⟩
      · exact b
      · exact a.le.trans b
    have hlt := ht.resolve_left (fun a => e (.inl a))
    have hge := not_lt.mp (show ¬ t.finish.val < j.val from fun a => e (.inr a))
    have hf : t.finish = j := Fin.ext (by omega)
    have ha : t.ai = true := by cases ha : t.ai <;> simp_all
    have b : score W t = crossCost W i j := by simp [score, taskTime,ha,chainSuccess,hf,he,crossCost]
    rw [b]
    rcases ch with ⟨a,rfl,_⟩|⟨_,rfl,_⟩
    · exact a
    · exact le_rfl

private def Selected (W : Workflow m) (i : Fin m) (c : ℝ) : Prop :=
  ∃ t : Task m, t.start = i ∧ score W t = price W i.val ∧ (marker t : ℝ) = c

private theorem pick_done (W : Workflow m) (i : Fin m) {v c : ℝ} (h : Pick W i m v c) :
    v = price W i.val ∧ Selected W i c := by
  suffices e : v = price W i.val by exact ⟨e, by unfold Selected; rw [← e]; exact h.1⟩
  apply le_antisymm
  · apply le_csInf (plan_ne W i.isLt.le)
    intro x hx
    change Plan W i.val x at hx
    generalize eq : i.val = k at hx
    cases hx with
    | done => omega
    | cons t tail =>
      exact (h.2 t (Fin.ext eq.symm) (Or.inr t.finish.isLt)).trans (add_le_add le_rfl (price_le tail))
  · obtain ⟨t,he,ht,_⟩ := h.1
    rw [← ht,← he,score,← sub_le_iff_le_add']
    apply le_csInf (plan_ne W t.finish.isLt)
    intro x hx
    exact sub_le_iff_le_add'.mpr (price_le (Plan.cons t hx))

private def setupDP := line [.const 1 0, .const 2 1, .const 3 2, .const 4 22, .add 5 4 0, .add 6 5 0, .add 7 6 0, .add 8 7 0, .add 8 8 2, .add 9 0 1, .add 16 7 0, .store 16 1]
private def beginRow := line [.add 16 7 9, .load 11 16, .sub 9 9 2, .add 10 9 1, .add 16 4 9, .load 14 16, .add 11 14 11, .const 12 0, .const 13 1]
private def candidate := line [.add 16 6 10, .load 14 16, .mul 13 13 14, .add 16 5 10, .load 14 16, .div 14 14 13, .add 10 10 2, .add 16 7 10, .load 15 16, .add 14 14 15]
private def improve := line [.add 11 14 1, .add 12 10 1]
private def scan := loopGt 0 10 (candidate ;; whenGt 11 14 improve)
private def recordRow := line [.add 16 7 9, .store 16 11, .add 16 8 9, .store 16 12]
private def row := beginRow ;; scan ;; recordRow
private def dp := setupDP ;; loopGt 9 1 row

private def D (m i : ℕ) := 22 + 3*m + i
private def E (m i : ℕ) := 23 + 4*m + i

private structure Ready (W : Workflow m) (s : Mem) (k : ℕ) : Prop where
  m0 : s 0 = m
  zero : s 1 = 0
  one : s 2 = 1
  two : s 3 = 2
  a : s 4 = 22
  b : s 5 = ((22+m:ℕ):ℝ)
  c : s 6 = ((22+2*m:ℕ):ℝ)
  d : s 7 = ((22+3*m:ℕ):ℝ)
  e : s 8 = ((23+4*m:ℕ):ℝ)
  manual : ∀ i : Fin m, s (22+i.val) = W.manualTime i
  verify : ∀ i : Fin m, s (22+m+i.val) = W.verifyTime i
  prob : ∀ i : Fin m, s (22+2*m+i.val) = W.success i
  costs : ∀ i, k ≤ i → i ≤ m → s (D m i) = price W i
  choice : ∀ i : Fin m, k ≤ i.val → Selected W i (s (E m i.val))

private theorem Ready.keep {W : Workflow m} {s t : Mem} {k : ℕ} (h : Ready W s k)
    (eq : ∀ i, i < 9 ∨ 16 < i → t i = s i) : Ready W t k := by
  have e : ∀ j, t (22 + j) = s (22 + j) := fun j => eq _ (by omega)
  constructor
  · rw [eq 0 (by omega)]; exact h.m0
  · rw [eq 1 (by omega)]; exact h.zero
  · rw [eq 2 (by omega)]; exact h.one
  · rw [eq 3 (by omega)]; exact h.two
  · rw [eq 4 (by omega)]; exact h.a
  · rw [eq 5 (by omega)]; exact h.b
  · rw [eq 6 (by omega)]; exact h.c
  · rw [eq 7 (by omega)]; exact h.d
  · rw [eq 8 (by omega)]; exact h.e
  · intro i; rw [e]; exact h.manual i
  · intro i; rw [eq (22+m+i.val) (by omega)]; exact h.verify i
  · intro i; rw [eq (22+2*m+i.val) (by omega)]; exact h.prob i
  · intro i hi hj; rw [eq (D m i) (by unfold D; omega)]; exact h.costs _ hi hj
  · intro i hi; rw [eq (E m i.val) (by unfold E; omega)]; exact h.choice _ hi

private theorem setup_run (W : Workflow m) (s : Mem) (hm : s 0 = m)
    (hi : ∀ i, 1 ≤ i → i ≤ 3*m → s (21+i) = shortRunInput W i) :
    ∃ t, Runs setupDP s t 12 ∧ Ready W t m ∧ t 9 = m := by
  have b : (22:ℝ) + m = ((22+m:ℕ):ℝ) := by push_cast; ring
  have c : ((22+m:ℕ):ℝ) + m = ((22+2*m:ℕ):ℝ) := by push_cast; ring
  have d : ((22+2*m:ℕ):ℝ) + m = ((22+3*m:ℕ):ℝ) := by push_cast; ring
  have e : ((22+3*m:ℕ):ℝ) + m = ((22+4*m:ℕ):ℝ) := by push_cast; ring
  have f : ((22+4*m:ℕ):ℝ) + 1 = ((23+4*m:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.const 1 0, .const 2 1, .const 3 2, .const 4 22, .add 5 4 0, .add 6 5 0, .add 7 6 0, .add 8 7 0, .add 8 8 2, .add 9 0 1, .add 16 7 0, .store 16 1] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne, hm, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, add_zero, b,c,d,e,f,addr_nat] at run
  refine ⟨_,run,?_,by simp (disch := first | decide | omega) only [put_eq, put_ne]⟩
  constructor
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact hm
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 22+i.val = 21+(1+i.val) by omega,hi _ (by omega) (by omega)]
    unfold shortRunInput
    split_ifs <;> first | omega | congr 1; ext; simp
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 22+m+i.val = 21+(1+m+i.val) by omega,hi _ (by omega) (by omega)]
    unfold shortRunInput
    split_ifs <;> first | omega | congr 1; ext; simp; omega
  · intro i
    simp (disch := first | decide | omega) only [put_eq, put_ne]
    rw [show 22+2*m+i.val = 21+(1+2*m+i.val) by omega,hi _ (by omega) (by omega)]
    unfold shortRunInput
    split_ifs <;> first | omega | congr 1; ext; simp; omega
  · intro i hi hj
    have h : i = m := by omega
    subst i
    rw [show D m m = 22+4*m by unfold D; omega, put_eq,price_end]
  · intro i hi; omega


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

private structure RowInv (W : Workflow m) (s : Mem) (i : Fin m) (j : ℕ) : Prop where
  ready : Ready W s (i.val+1)
  ix : s 9 = i.val
  jx : s 10 = j
  prob : s 13 = qprod W i j
  pick : Pick W i j (s 11) (s 12)

private theorem begin_run (W : Workflow m) (s : Mem) (i : Fin m)
    (h : Ready W s (i.val+1)) (e : s 9 = ((i.val+1:ℕ):ℝ)) :
    ∃ t, Runs beginRow s t 9 ∧ RowInv W t i i.val := by
  have ei : ((i.val+1:ℕ):ℝ) - 1 = i.val := by push_cast; ring
  have d : ((22+3*m:ℕ):ℝ) + ((i.val+1:ℕ):ℝ) = ((D m (i.val+1)):ℝ) := by unfold D; push_cast; ring
  have a : (22:ℝ) + i.val = ((22+i.val:ℕ):ℝ) := by push_cast; ring
  have bd : 16 < D m (i.val+1) := by unfold D; omega
  have cv := h.costs (i.val+1) le_rfl i.isLt
  have run := linear_run [.add 16 7 9, .load 11 16, .sub 9 9 2, .add 10 9 1, .add 16 4 9, .load 14 16, .add 11 14 11, .const 12 0, .const 13 1] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.d,h.a,h.zero,h.one,e,ei,d,a,addr_nat,cv,h.manual,add_zero,Rat.cast_zero,Rat.cast_one] at run
  refine ⟨_,run,?_,?_,?_,?_,?_⟩
  · apply h.keep; intro z hz; simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
    have eq : univ.filter (fun k : Fin m => i ≤ k ∧ k.val < i.val) = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr fun _ _ h => not_lt_of_ge h.1 h.2
    rw [qprod,eq,prod_empty]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact pick_start W i

private theorem test_run (W : Workflow m) (s : Mem) (i j : Fin m) (hij : i ≤ j)
    (h : RowInv W s i j.val) :
    ∃ t, Runs (candidate ;; whenGt 11 14 improve) s t 13 ∧ RowInv W t i (j.val+1) := by
  have r := h.ready
  have ej : (j.val:ℝ) + 1 = ((j.val+1:ℕ):ℝ) := by push_cast; ring
  have c : ((22+2*m:ℕ):ℝ) + j.val = ((22+2*m+j.val:ℕ):ℝ) := by push_cast; ring
  have b : ((22+m:ℕ):ℝ) + j.val = ((22+m+j.val:ℕ):ℝ) := by push_cast; ring
  have d : ((22+3*m:ℕ):ℝ) + ((j.val+1:ℕ):ℝ) = ((D m (j.val+1)):ℝ) := by unfold D; push_cast; ring
  have bd : 16 < D m (j.val+1) := by unfold D; omega
  have cv := r.costs (j.val+1) (by omega) j.isLt
  have run := linear_run [.add 16 6 10, .load 14 16, .mul 13 13 14, .add 16 5 10, .load 14 16, .div 14 14 13, .add 10 10 2, .add 16 7 10, .load 15 16, .add 14 14 15] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,r.c,r.b,r.d,r.one,h.jx,h.prob,c,b,d,ej,addr_nat,r.prob,r.verify,cv,qstep W i j hij] at run
  let t := put (put (put (put (put (put (put (put (put (put s 16 ((22+2*m+j.val:ℕ):ℝ))
    14 (W.success j)) 13 (∏ k ∈ Icc i j, W.success k)) 16 ((22+m+j.val:ℕ):ℝ)) 14 (W.verifyTime j))
    14 (W.verifyTime j / ∏ k ∈ Icc i j, W.success k)) 10 ((j.val+1:ℕ):ℝ)) 16 (D m (j.val+1)))
    15 (price W (j.val+1))) 14 (crossCost W i j)
  have rt : Runs candidate s t 10 := run
  have keep : Ready W t (i.val+1) := by apply r.keep; intro z hz; unfold t; simp (disch := first | decide | omega) only [put_eq, put_ne]
  have ix : t 9 = i.val := by unfold t; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.ix
  have jx : t 10 = ((j.val+1:ℕ):ℝ) := by unfold t; simp (disch := first | decide | omega) only [put_eq, put_ne]
  have pr : t 13 = qprod W i (j.val+1) := by unfold t; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact (qsucc W i j).symm
  have vt : t 11 = s 11 := by unfold t; simp (disch := first | decide | omega) only [put_eq, put_ne]
  have ct : t 12 = s 12 := by unfold t; simp (disch := first | decide | omega) only [put_eq, put_ne]
  have tt : t 14 = crossCost W i j := put_eq _ _ _
  rcases le_or_gt (t 11) (t 14) with le|gt
  · refine ⟨t, (rt.seq (Runs.no le)).mono (by omega), keep,ix,jx,pr,?_⟩
    exact pick_step W i j hij h.pick (Or.inl ⟨by rwa [vt,tt] at le,vt,ct⟩)
  · have ups := linear_run [.add 11 14 1, .add 12 10 1] (by decide) t
    simp only [List.foldl_cons,List.foldl_nil,stepMem] at ups
    refine ⟨_, (rt.seq (Runs.yes gt ups)).mono (by decide), ?_,?_,?_,?_,?_⟩
    · apply keep.keep; intro z hz; simp (disch := first | decide | omega) only [put_eq, put_ne]
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact ix
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact jx
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact pr
    · apply pick_step W i j hij h.pick
      right
      rw [vt,tt] at gt
      simp (disch := first | decide | omega) only [put_eq,put_ne,keep.zero,tt,add_zero,jx]
      simp [gt]

private theorem scan_run (W : Workflow m) (s : Mem) (i : Fin m) (j : ℕ)
    (lo : i.val ≤ j) (hi : j ≤ m) (h : RowInv W s i j) :
    ∃ t, Runs scan s t (15*(m-j)+1) ∧ RowInv W t i m := by
  rcases hi.eq_or_lt with e|e
  · subst j
    exact ⟨s,(Runs.stop (by rw [h.ready.m0,h.jx])).mono (by omega),h⟩
  · let k : Fin m := ⟨j,e⟩
    obtain ⟨t,r,ht⟩ := test_run W s i k lo h
    obtain ⟨u,g,hu⟩ := scan_run W t i (j+1) (by omega) e ht
    have lt : s 10 < s 0 := by rw [h.jx,h.ready.m0]; exact_mod_cast e
    exact ⟨u,(Runs.more lt r g).mono (by omega),hu⟩
termination_by m-j

private theorem record_run (W : Workflow m) (s : Mem) (i : Fin m) (h : RowInv W s i m) :
    ∃ t, Runs recordRow s t 4 ∧ Ready W t i.val ∧ t 9 = i.val := by
  have r := h.ready
  obtain ⟨val,sel⟩ := pick_done W i h.pick
  have d : ((22+3*m:ℕ):ℝ) + i.val = ((D m i.val):ℝ) := by unfold D; push_cast; ring
  have e : ((23+4*m:ℕ):ℝ) + i.val = ((E m i.val):ℝ) := by unfold E; push_cast; ring
  have bd : 16 < D m i.val := by unfold D; omega
  have be : 16 < E m i.val := by unfold E; omega
  have run := linear_run [.add 16 7 9, .store 16 11, .add 16 8 9, .store 16 12] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,r.d,r.e,h.ix,d,e,addr_nat] at run
  refine ⟨_,run,?_,?_⟩
  · constructor
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.m0
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.zero
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.one
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.two
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.a
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.b
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.c
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.d
    · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.e
    · intro j; unfold D E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.manual j
    · intro j; unfold D E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.verify j
    · intro j; unfold D E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.prob j
    · intro j hj hk
      by_cases eq : j = i.val
      · subst j; unfold D E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact val
      · unfold D E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.costs j (by omega) hk
    · intro j hj
      by_cases eq : j = i
      · subst j; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact sel
      · unfold D E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact r.choice j (by omega)
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.ix

private theorem rows_run (W : Workflow m) (s : Mem) (k : ℕ) (hk : k ≤ m)
    (h : Ready W s k) (e : s 9 = k) :
    ∃ t, Runs (loopGt 9 1 row) s t ((15*m+16)*k+1) ∧ Ready W t 0 ∧ t 9 = 0 := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.cast_zero] at e
    exact ⟨s,(Runs.stop (by rw [e,h.zero])).mono (by omega),h,e⟩
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    obtain ⟨t,r,ht⟩ := begin_run W s i h e
    obtain ⟨u,g,hu⟩ := scan_run W t i i.val le_rfl i.isLt.le ht
    obtain ⟨v,f,hv,ev⟩ := record_run W u i hu
    obtain ⟨w,a,hw⟩ := ih v (by omega) hv ev
    have lt : s 1 < s 9 := by rw [e,h.zero]; positivity
    refine ⟨w, (Runs.more lt (r.seq (g.seq f)) a).mono ?_, hw⟩
    rw [Nat.mul_succ]
    omega


private def paint := line [.add 16 4 9, .store 16 2, .add 9 9 2]
private def epCode := line [.add 14 3 1] ;; whenGt 2 12 (line [.const 14 0])
private def decodeTask := line [.add 16 8 9, .load 12 16, .add 9 9 2] ;; loopGt 12 9 paint ;; epCode ;; line [.add 16 4 9, .store 16 14]
private def decode := line [.sub 4 7 2] ;; loopGt 0 9 decodeTask

private structure Tape (W : Workflow m) (s : Mem) (k : ℕ) : Prop where
  size : s 0 = m
  z : s 1 = 0
  o : s 2 = 1
  two : s 3 = 2
  off : s 4 = (outBase m:ℝ)
  pol : s 8 = ((23+4*m:ℕ):ℝ)
  ix : s 9 = k
  valid : ∀ i : Fin m, Selected W i (s (E m i.val))

private theorem tape_start (W : Workflow m) (s : Mem) (h : Ready W s 0) (he : s 9 = 0) :
    ∃ t, Runs (line [.sub 4 7 2]) s t 1 ∧ Tape W t 0 := by
  have eq : ((22+3*m:ℕ):ℝ) - 1 = outBase m := by unfold outBase; push_cast; ring
  have run := linear_run [.sub 4 7 2] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.d,h.one,eq] at run
  refine ⟨_,run,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.m0
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.zero
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.one
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.two
  · simp (disch := first | decide | omega) only [put_eq, put_ne]
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.e
  · simp (disch := first | decide | omega) only [put_eq, put_ne]; simpa using he
  · intro i; unfold E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.choice i (by omega)

private theorem paint_run (W : Workflow m) (s : Mem) (k j a : ℕ)
    (hj : j ≤ m) (hk : k ≤ j) (ha : a = j ∨ (a = 0 ∧ k = j))
    (h : Tape W s k) (e : s 12 = (a:ℝ)) :
    ∃ t, Runs (loopGt 12 9 paint) s t (5*(j-k)+1) ∧ Tape W t j ∧ t 12 = (a:ℝ) ∧
      (∀ l, l < k → t (outBase m + l) = s (outBase m + l)) ∧
      ∀ l, k ≤ l → l < j → t (outBase m + l) = 1 := by
  rcases hk.eq_or_lt with eq|lt
  · subst k
    have b : s 12 ≤ s 9 := by rw [e,h.ix]; exact_mod_cast (show a ≤ j by omega)
    exact ⟨s, (Runs.stop b).mono (by omega), h,e,fun _ _ => rfl,fun _ _ _ => by omega⟩
  · have big : 16 < outBase m := by unfold outBase; omega
    have runlt : s 9 < s 12 := by rw [e,h.ix]; exact_mod_cast (show k < a by omega)
    have d : (outBase m:ℝ) + k = ((outBase m+k:ℕ):ℝ) := by push_cast; ring
    have p : (k:ℝ) + 1 = ((k+1:ℕ):ℝ) := by push_cast; ring
    have run := linear_run [.add 16 4 9, .store 16 2, .add 9 9 2] (by decide) s
    simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
    simp (disch := first | decide | omega) only [put_eq, put_ne,h.off,h.ix,h.o,d,p,addr_nat] at run
    let u := put (put (put s 16 (outBase m+k:ℕ)) (outBase m+k) 1) 9 (k+1:ℕ)
    have hu : Tape W u (k+1) := by
      constructor
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.size
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.z
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.o
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.two
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.off
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.pol
      · unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]
      · intro i; unfold u E outBase; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.valid i
    have eu : u 12 = (a:ℝ) := by unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact e
    obtain ⟨t,ht,ht',et,left,right⟩ := paint_run W u (k+1) j a hj lt (.inl (by omega)) hu eu
    refine ⟨t,(Runs.more runlt run ht).mono (by omega),ht',et,?_,?_⟩
    · intro l hl; rw [left l (by omega)]; unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]
    · intro l hl hl'
      rcases hl.eq_or_lt with rfl|lgt
      · rw [left _ (by omega)]; unfold u; simp (disch := first | decide | omega) only [put_eq, put_ne]
      · exact right l lgt hl'
termination_by j-k

private theorem ep_run (W : Workflow m) (s : Mem) (u : Task m) (h : Tape W s (u.finish.val+1))
    (e : s 12 = (marker u:ℝ)) :
    ∃ t, Runs epCode s t 3 ∧ (∀ l, l ≠ 14 → t l = s l) ∧ t 14 = (if u.ai = false then 0 else 2) := by
  have run := linear_run [.add 14 3 1] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.two,h.z,add_zero] at run
  have hb : (put s 14 2) 2 = 1 := by simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.o
  have hm : (put s 14 2) 12 = (marker u:ℝ) := by simp (disch := first | decide | omega) only [put_eq, put_ne]; exact e
  cases ha : u.ai with
  | false =>
    have lt : (put s 14 2) 12 < (put s 14 2) 2 := by rw [hm,hb]; simp [marker,ha]
    have endrun := linear_run [.const 14 0] rfl (put s 14 2)
    refine ⟨_,run.seq (Runs.yes lt endrun),?_,?_⟩
    · intro l hl; simp only [List.foldl_cons,List.foldl_nil,stepMem, put_ne hl]
    · simp [stepMem,put]
  | true =>
    have le : (put s 14 2) 2 ≤ (put s 14 2) 12 := by rw [hm,hb]; simp [marker,ha]
    refine ⟨_,(run.seq (Runs.no le)).mono (by decide),?_,?_⟩
    · exact fun l hl => put_ne hl
    · simp [put]

private theorem end_run (W : Workflow m) (s : Mem) (u : Task m) (h : Tape W s (u.finish.val+1))
    (e : s 12 = (marker u:ℝ)) :
    ∃ t, Runs (epCode ;; line [.add 16 4 9, .store 16 14]) s t 5 ∧ Tape W t (u.finish.val+1) ∧
      (∀ l, l ≤ u.finish.val → t (outBase m+l) = s (outBase m+l)) ∧
      t (outBase m + (u.finish.val+1)) = (if u.ai = false then 0 else 2) := by
  obtain ⟨v,hv,keep,code⟩ := ep_run W s u h e
  have big : 16 < outBase m := by unfold outBase; omega
  have d : (outBase m:ℝ) + ((u.finish.val+1:ℕ):ℝ) = ((outBase m+(u.finish.val+1):ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.add 16 4 9, .store 16 14] rfl v
  simp (disch := first | decide | omega) only [List.foldl_cons,List.foldl_nil,stepMem,
    put_eq,put_ne,keep 4 (by decide),keep 9 (by decide),h.off,h.ix,d,addr_nat,code] at run
  refine ⟨_,hv.seq run,?_,?_,put_eq _ _ _⟩
  · constructor
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.size
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.z
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.o
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.two
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.off
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.pol
    · simp (disch := first | decide | omega) only [put_eq,put_ne,keep]; exact h.ix
    · intro i; unfold E outBase; simp (disch := omega) only [put_ne,keep]; exact h.valid i
  · intro l hl; simp (disch := omega) only [put_ne,keep]

private theorem decode_one (W : Workflow m) (s : Mem) (u : Task m) (h : Tape W s u.start.val)
    (e : (marker u:ℝ) = s (E m u.start.val)) :
    ∃ t, Runs decodeTask s t (5*m+9) ∧ Tape W t (u.finish.val+1) ∧
      (∀ l, l ≤ u.start.val → t (outBase m+l) = s (outBase m+l)) ∧
      ∀ i : Fin m, u.start ≤ i → i ≤ u.finish →
        t (outBase m + (i.val+1)) = (if u.ai = false then 0 else if i = u.finish then 2 else 1) := by
  have big : 16 < outBase m := by unfold outBase; omega
  have bd : 16 < E m u.start.val := by unfold E; omega
  have d : ((23+4*m:ℕ):ℝ) + u.start.val = ((E m u.start.val):ℝ) := by unfold E; push_cast; ring
  have a : (u.start.val:ℝ) + 1 = ((u.start.val+1:ℕ):ℝ) := by push_cast; ring
  have run := linear_run [.add 16 8 9, .load 12 16, .add 9 9 2] (by decide) s
  simp only [List.foldl_cons, List.foldl_nil, stepMem, List.length_cons, List.length_nil] at run
  simp (disch := first | decide | omega) only [put_eq, put_ne,h.pol,h.ix,h.o,d,a,addr_nat,← e] at run
  let r := put (put (put s 16 (E m u.start.val)) 12 (marker u)) 9 (u.start.val+1:ℕ)
  have hr : Tape W r (u.start.val+1) := by
    constructor
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.size
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.z
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.o
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.two
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.off
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.pol
    · unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]
    · intro i; unfold r E; simp (disch := first | decide | omega) only [put_eq, put_ne]; exact h.valid i
  have ha : marker u = u.finish.val+1 ∨ marker u = 0 ∧ u.start.val+1 = u.finish.val+1 := by
    cases ht : u.ai
    · simp [marker,ht,u.manual_singleton ht]
    · simp [marker,ht]
  obtain ⟨v,hv,vh,ev,vl,vr⟩ := paint_run W r (u.start.val+1) (u.finish.val+1) (marker u)
    u.finish.isLt (Nat.succ_le_succ u.start_le_finish) ha (hr) (by unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne])
  obtain ⟨t,ht,th,tl,tr⟩ := end_run W v u vh ev
  have hu := u.start_le_finish
  refine ⟨t,(run.seq (hv.seq ht)).mono (by omega),th,?_,?_⟩
  · intro l hl
    rw [tl l (by omega),vl l (by omega)]
    unfold r; simp (disch := first | decide | omega) only [put_eq, put_ne]
  · intro i hi hj
    rcases hj.eq_or_lt with eq|lt
    · subst i; simpa using tr
    · have hne : u.ai ≠ false := fun he => by have := u.manual_singleton he; omega
      rw [tl _ (by omega),vr _ (by omega) (by omega),if_neg hne,if_neg lt.ne]


private def Segment (W : Workflow m) (k : ℕ) (tasks : List (Task m)) : Prop :=
  (k = m ∧ tasks = []) ∨ ∃ t rest, tasks = t :: rest ∧ t.start.val = k ∧
    ConsecutiveTasks tasks ∧ tasks.getLast?.map Task.finish = some W.last

private theorem segment_cons {W : Workflow m} (u : Task m) {tasks : List (Task m)}
    (h : Segment W (u.finish.val+1) tasks) : Segment W u.start.val (u :: tasks) := by
  right
  rcases h with ⟨e,rfl⟩ | ⟨t,rest,rfl,e,c,l⟩
  · have he : u.finish = W.last := Fin.ext (by simp [Workflow.last]; omega)
    exact ⟨u,[],rfl,rfl,.single u,by simp [he]⟩
  · exact ⟨u,t :: rest,rfl,rfl,.cons u t rest e.symm c, by simpa using l⟩

private theorem decode_run (W : Workflow m) (s : Mem) (k : ℕ) (hk : k ≤ m) (h : Tape W s k) :
    ∃ (t : Mem) (tasks : List (Task m)), Runs (loopGt 0 9 decodeTask) s t ((5*m+11)*(m-k)+1) ∧
      Tape W t m ∧ Segment W k tasks ∧ shortRunCost W tasks = price W k ∧
      (∀ i, i ≤ k → t (outBase m+i) = s (outBase m+i)) ∧
      EncodesStrategy tasks (fun i => t (outBase m+i)) := by
  rcases hk.eq_or_lt with eq|lt
  · subst k
    exact ⟨s,[],(Runs.stop (by rw [h.size,h.ix])).mono (by omega),h,Or.inl ⟨rfl,rfl⟩,
      by simp [shortRunCost,price_end],fun _ _ => rfl,by simp [EncodesStrategy]⟩
  · let i : Fin m := ⟨k,lt⟩
    obtain ⟨u,hu,sc,code⟩ := h.valid i
    have e : u.start.val = k := congrArg Fin.val hu
    have step := u.start_le_finish
    have hlt : s 9 < s 0 := by rw [h.ix,h.size]; exact_mod_cast lt
    obtain ⟨v,hv,vh,vl,vr⟩ := decode_one W s u (by rw [e]; exact h) (by rw [hu]; exact code)
    obtain ⟨t,tasks,g,ht,seg,cost,left,right⟩ := decode_run W v (u.finish.val+1) u.finish.isLt vh
    refine ⟨t,u :: tasks,(Runs.more hlt hv g).mono ?_,ht,by rw [← e]; exact segment_cons u seg,?_,?_,?_⟩
    · have bl : m - (u.finish.val + 1) + 1 ≤ m-k := by omega
      have hmul := Nat.mul_le_mul_left (5*m+11) bl
      rw [Nat.mul_succ] at hmul
      omega
    · change taskTime W u + shortRunCost W tasks = _
      rw [cost]
      exact sc
    · exact fun l hl => (left l (by omega)).trans (vl l (by omega))
    · intro x hx j lo hi
      rcases List.mem_cons.mp hx with rfl|mem
      · exact (left _ (by omega)).trans (vr j lo hi)
      · exact right x mem j lo hi
termination_by m-k

private def program := prepare ;; dp ;; decode ;; finishCode

theorem solution :
    ∃ (P : List RAMInstr) (C : ℝ), 0 < C ∧
      ∀ {m : ℕ} (W : Workflow m),
        RAMHaltsWithin P (shortRunInput W) (C * (m : ℝ) ^ 2) (fun mem =>
          ∃ tasks, IsStrategy W tasks ∧ EncodesStrategy tasks mem ∧
            IsShortRunMinimum W (shortRunCost W tasks)) := by
  refine ⟨program.emit 0, 150, by norm_num, ?_⟩
  intro m W
  have hm := W.nonempty
  obtain ⟨s,hs,sm,si⟩ := prepare_run (shortRunInput W) hm (by simp [shortRunInput])
  obtain ⟨u,hu,uh,ue⟩ := setup_run W s sm si
  obtain ⟨v,hv,vh,ve⟩ := rows_run W u m le_rfl uh ue
  obtain ⟨w,hw,wh⟩ := tape_start W v vh ve
  obtain ⟨z,tasks,hz,zh,seg,cost,_,enc⟩ := decode_run W w 0 hm.le wh
  obtain ⟨t,ht,ht'⟩ := finish_run z (fun i => z (outBase m+i)) zh.size zh.off (by intros; rfl)
  have strategy : IsStrategy W tasks := by
    rcases seg with ⟨e,_⟩|⟨a,rest,rfl,ha,hc,hl⟩
    · omega
    · exact ⟨hc,by simp [show a.start = W.first from Fin.ext ha],hl⟩
  have run : Runs program (shortRunInput W) t _ := hs.seq ((hu.seq hv).seq ((hw.seq hz).seq ht))
  refine halt_run run ?_ ⟨tasks,strategy,?_,⟨⟨tasks,strategy,rfl⟩,?_⟩⟩
  · simp only [Nat.sub_zero]
    push_cast
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ (m:ℝ) by positivity)]
  · intro a ha i lo hi
    exact (ht' _ (by omega) i.isLt).trans (enc a ha i lo hi)
  · intro l hl
    rw [cost]
    exact optimality W hl

