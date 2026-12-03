-- Prove2me | solution 1 for ExactPatternStream.lemma_7_5
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:05:51.70862+00:00
-- url     : https://prove2.me/submissions/ea271529-1a81-4fdb-a3bf-7785b8bf667d

import Mathlib
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters

namespace ExactPatternStream.CounterProof
open ExactPatternStream

/-- One rounding incurs relative error at most a single unit of mantissa precision. -/
theorem round_spec (k x : ℕ) :
    IsCounter k (roundK k x) ∧ val (roundK k x)≤x ∧
      x*2^k ≤ (2^k+1)*val (roundK k x) := by
  by_cases hx : x=0
  · subst x
    simp [roundK,IsCounter,val]
  let u := Nat.log 2 x
  let s := u-k
  let d := 2^s
  have hd : 0<d := by dsimp [d]; positivity
  have hx2 : 2^u ≤ x := Nat.pow_log_le_self 2 hx
  have hx3 : x<2^(u+1) := Nat.lt_pow_succ_log_self (by decide) x
  have hround : roundK k x=(x/d,s) := by simp [roundK,hx,u,s,d]
  rw [hround]
  have hval : val (x/d,s)=x/d*d := rfl
  rw [hval]
  by_cases hs : u≤k
  · have hs0 : s=0 := by dsimp [s]; omega
    have hd1 : d=1 := by simp [d,hs0]
    have hM : x<2^(k+1) := hx3.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hd1,hs0,IsCounter,hM]
    nlinarith
  · have he : k+s=u := by dsimp [s]; omega
    have hfac : 2^k*d=2^u := by rw [← he, pow_add]
    have hfac' : 2^(k+1)*d=2^(u+1) := by rw [pow_succ, pow_succ]; nlinarith [hfac]
    have hlow : 2^k≤x/d := (Nat.le_div_iff_mul_le hd).mpr (hfac.le.trans hx2)
    have hup : x/d<2^(k+1) := (Nat.div_lt_iff_lt_mul hd).mpr (hx3.trans_eq hfac'.symm)
    have hrest : x≤x/d*d+d := by
      have hh := Nat.mod_add_div x d
      have hh' := Nat.mod_lt x hd
      rw [Nat.mul_comm d] at hh
      omega
    refine ⟨⟨hup, fun h => (Nat.not_lt_of_ge hlow h).elim⟩,Nat.div_mul_le_self _ _,?_⟩
    calc
      _ ≤ (x/d*d+d)*2^k := Nat.mul_le_mul_right _ hrest
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right d hlow]

theorem round_upper (k x : ℕ) :
    (x:ℝ) ≤ Real.exp ((2:ℝ)⁻¹^k) * (val (roundK k x):ℝ) := by
  have h := (round_spec k x).2.2
  let v : ℝ := val (roundK k x)
  have hc : (x:ℝ)*(2:ℝ)^k ≤ ((2:ℝ)^k+1)*v := by dsimp [v]; exact_mod_cast h
  have hp : 0<(2:ℝ)^k := by positivity
  have hh : (x:ℝ) ≤ (((2:ℝ)^k+1)*v)/(2:ℝ)^k := (le_div_iff₀ hp).mpr hc
  calc
    _ ≤ (((2:ℝ)^k+1)*v)/(2:ℝ)^k := hh
    _ = ((2:ℝ)⁻¹^k+1)*v := by rw [inv_pow]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by dsimp [v]; positivity)

theorem merge_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    (∀ z∈mergePairs k zs, IsCounter k z) ∧
    ((mergePairs k zs).map val).sum ≤ (zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((2:ℝ)⁻¹^k) * (((mergePairs k zs).map val).sum:ℝ) := by
  induction zs using List.twoStepInduction with
  | nil => simp [mergePairs]
  | singleton x =>
    have he : 1≤Real.exp ((2:ℝ)⁻¹^k) := Real.one_le_exp_iff.mpr (by positivity)
    simpa [mergePairs,hv] using
      (show IsCounter k x ∧ (val x : ℝ)≤Real.exp ((2:ℝ)⁻¹^k)*(val x:ℝ) from
        ⟨hv _ (by simp),le_mul_of_one_le_left (by positivity) he⟩)
  | cons_cons x y xs ih =>
    have hi := ih (fun z hz => hv z (by simp [hz]))
    have h := round_spec k (val x+val y)
    have h' := round_upper k (val x+val y)
    simp only [mergePairs,List.map_cons,List.sum_cons,Nat.cast_add]
    refine ⟨?_,by omega,?_⟩
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e ▸ h.1) (hi.1 z)
    · push_cast at h'
      linarith [hi.2.2, mul_add (Real.exp ((2:ℝ)⁻¹^k))
        (val (roundK k (val x+val y)):ℝ) (((mergePairs k xs).map val).sum:ℝ)]

theorem merge_len (k : ℕ) (zs : List (ℕ×ℕ)) :
    (mergePairs k zs).length = (zs.length+1)/2 := by
  induction zs using List.twoStepInduction with
  | nil => rfl
  | singleton _ => simp [mergePairs]
  | cons_cons _ _ _ ih => simp only [mergePairs,List.length_cons,ih]; omega

private theorem rounds (k t : ℕ) (zs : List (ℕ×ℕ)) (hlen : zs.length=2^t)
    (hv : ∀ z∈zs, IsCounter k z) :
    ∃ z, (mergePairs k)^[t] zs = [z] ∧ IsCounter k z ∧ val z≤(zs.map val).sum ∧
      ((zs.map val).sum:ℝ) ≤ Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ) := by
  induction t generalizing zs with
  | zero =>
    have hh : zs.length=1 := by simpa using hlen
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨z, rfl, hv _ (by simp),by simp,by simp⟩
  | succ t ih =>
    have hs := merge_spec k zs hv
    have hl : (mergePairs k zs).length=2^t := by rw [merge_len,hlen,pow_succ]; omega
    obtain ⟨z,hz,hv',hlo,hup⟩ := ih _ hl hs.1
    refine ⟨z,?_,hv',hlo.trans hs.2.1,?_⟩
    · simpa only [Function.iterate_succ_apply] using hz
    calc
      _ ≤ _ := hs.2.2
      _ ≤ Real.exp ((2:ℝ)⁻¹^k)*(Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) :=
        mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; push_cast; ring_nf

/-- Error, lower bound and normalization for the concrete balanced counter sum at every arity. -/
theorem sum_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    IsCounter k (sumK k zs) ∧ val (sumK k zs)≤(zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k) * (val (sumK k zs):ℝ) := by
  let t := Nat.clog 2 zs.length
  let padded := zs ++ List.replicate (2^t-zs.length) (0,0)
  have hl : padded.length=2^t := by
    have := Nat.le_pow_clog (by decide : 1<2) zs.length
    simp [padded]; dsimp [t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  obtain ⟨z,he,h1,h2,h3⟩ := rounds k t padded hl hv'
  have hout : sumK k zs=z := by unfold sumK; change ((mergePairs k)^[t] padded).headD _ = _; simp [he]
  have hs : (padded.map val).sum=(zs.map val).sum := by simp [padded,val]
  rw [hout]
  exact ⟨h1,hs ▸ h2,hs ▸ h3⟩

theorem sum_propagation (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z)
    (xs : List ℝ) (θ : ℝ)
    (hh : List.Forall₂ (fun z x => (val z:ℝ)≤x ∧ x≤Real.exp θ*(val z:ℝ)) zs xs) :
    (val (sumK k zs):ℝ)≤xs.sum ∧
    xs.sum ≤ Real.exp (θ+(Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k)*(val (sumK k zs):ℝ) := by
  obtain ⟨_,hlo,hup⟩ := sum_spec k zs hv
  have aux {ys : List (ℕ×ℕ)} {ws : List ℝ}
      (h : List.Forall₂ (fun z x => (val z:ℝ)≤x ∧ x≤Real.exp θ*(val z:ℝ)) ys ws) :
      ((ys.map val).sum:ℝ)≤ws.sum ∧ ws.sum≤Real.exp θ*((ys.map val).sum:ℝ) := by
    induction h with
    | nil => simp
    | cons hab _ ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact ⟨add_le_add hab.1 ih.1,add_le_add hab.2 ih.2⟩
  obtain ⟨hl,hh'⟩ := aux hh
  refine ⟨le_trans (by exact_mod_cast hlo) hl,?_⟩
  rw [Real.exp_add, mul_assoc]
  exact hh'.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)

end ExactPatternStream.CounterProof

namespace ExactPatternStream.CounterProof
open ExactPatternStream

/-- At each height there is one open half-pair and a register for the eventual root. -/
def Pipe (C : Type) : ℕ → Type
  | 0 => C
  | t+1 => Option C × Pipe C t

def pipeInit {C : Type} (d : C) : (t : ℕ) → Pipe C t
  | 0 => d
  | t+1 => (none,pipeInit d t)

def pipeOut {C : Type} : (t : ℕ) → Pipe C t → C
  | 0, s => s
  | t+1, s => pipeOut t s.2

def pipeStep {C : Type} (op : C → C → C) : (t : ℕ) → Pipe C t → C → Pipe C t
  | 0, _, x => x
  | t+1, (none,s), x => (some x,s)
  | t+1, (some y,s), x => (none,pipeStep op t s (op y x))

def pairs {C : Type} (op : C → C → C) : List C → List C
  | x::y::xs => op x y :: pairs op xs
  | xs => xs

theorem pipe_even {C : Type} (op : C → C → C) (t : ℕ) (xs : List C)
    (h : xs.length%2=0) (s : Pipe C t) :
    xs.foldl (pipeStep op (t+1)) (none,s) = (none,(pairs op xs).foldl (pipeStep op t) s) := by
  induction xs using List.twoStepInduction generalizing s with
  | nil => rfl
  | singleton _ => simp at h
  | cons_cons x y xs ih =>
    simp only [List.length_cons] at h
    exact ih (by omega) (pipeStep op t s (op x y))

private def pipeFT {C : Type} [Fintype C] : (t : ℕ) → Fintype (Pipe C t)
  | 0 => inferInstanceAs (Fintype C)
  | t+1 => by
    letI := pipeFT (C:=C) t
    exact inferInstanceAs (Fintype (Option C × Pipe C t))

instance {C : Type} [Fintype C] (t : ℕ) : Fintype (Pipe C t) := pipeFT t

theorem pipe_card {C : Type} [Fintype C] (t : ℕ) :
    Fintype.card (Pipe C t)=(Fintype.card C+1)^t * Fintype.card C := by
  induction t with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ t ih =>
    change Fintype.card (Option C × Pipe C t) = _
    rw [Fintype.card_prod,Fintype.card_option,ih,pow_succ]
    ring

/-- Encode the states of a finite transition system into the exact bit-vector state of an Evaluator. -/
theorem evaluator_of_states {Q A B : Type} [Fintype Q] (q : Q) (step : Q → A → Q) (out : Q → B)
    (b : ℕ) (hb : Fintype.card Q ≤ 2^b) :
    ∃ ev : Evaluator Unit A B, ev.bits=b ∧ ∀ xs : List A, ev.run () xs=out (xs.foldl step q) := by
  classical
  letI : Nonempty Q := ⟨q⟩
  obtain ⟨e : Q ↪ (Fin b → Bool)⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Q ≤ Fintype.card (Fin b → Bool) by simpa using hb)
  let dec := Function.invFun e
  have inv (a : Q) : dec (e a) = a := Function.leftInverse_invFun e.injective a
  let ev : Evaluator Unit A B := ⟨b,fun _ => e q,fun s x => e (step (dec s) x),fun s => out (dec s)⟩
  refine ⟨ev,rfl,?_⟩
  have aux (xs : List A) (s : Q) : xs.foldl ev.step (e s) = e (xs.foldl step s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => simpa [ev,List.foldl_cons,inv] using ih (step s x)
  intro xs
  change out (dec (xs.foldl ev.step (e q))) = _
  rw [aux,inv]

end ExactPatternStream.CounterProof

namespace ExactPatternStream.CounterProof
open ExactPatternStream

abbrev Cell (k N : ℕ) := Fin (2^(k+1)) × Fin (Nat.log 2 N+1)

def pack (k N : ℕ) (z : ℕ × ℕ) : Cell k N :=
  (⟨z.1 % 2^(k+1),Nat.mod_lt _ (by positivity)⟩,
   ⟨z.2 % (Nat.log 2 N+1),Nat.mod_lt _ (by omega)⟩)

def unpack {k N : ℕ} (z : Cell k N) : ℕ × ℕ := (z.1.val,z.2.val)

theorem unpack_pack {k N : ℕ} {z : ℕ × ℕ} (h : IsCounter k z) (hN : val z≤N) :
    unpack (pack k N z)=z := by
  have hs : z.2≤Nat.log 2 N := by
    by_cases hm : z.1=0
    · rw [h.2 (by rw [hm]; positivity)]; omega
    · apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)).trans hN
  exact Prod.ext (Nat.mod_eq_of_lt h.1) (Nat.mod_eq_of_lt (by omega))

def cellMerge (k N : ℕ) (x y : Cell k N) : Cell k N :=
  pack k N (roundK k (val (unpack x)+val (unpack y)))

theorem pairs_pack (k N : ℕ) (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, IsCounter k z)
    (hN : (xs.map val).sum≤N) :
    pairs (cellMerge k N) (xs.map (pack k N)) = (mergePairs k xs).map (pack k N) := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp [pairs,mergePairs]
  | cons_cons x y xs ih =>
    have hx : val x≤N := by simp only [List.map_cons,List.sum_cons] at hN; omega
    have hy : val y≤N := by simp only [List.map_cons,List.sum_cons] at hN; omega
    have ht : (xs.map val).sum≤N := by simp only [List.map_cons,List.sum_cons] at hN; omega
    have h := ih (fun z hz => hv z (by simp [hz])) ht
    simp only [List.map_cons,pairs,mergePairs,cellMerge,
      unpack_pack (hv x (by simp)) hx,unpack_pack (hv y (by simp)) hy,h]

theorem pipeline_reads (k N t : ℕ) (xs : List (ℕ×ℕ)) (hl : xs.length=2^t)
    (hv : ∀ z∈xs, IsCounter k z) (hN : (xs.map val).sum≤N) :
    unpack (pipeOut t ((xs.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
      (pipeInit (pack k N (0,0)) t))) = (((mergePairs k)^[t] xs).headD (0,0)) := by
  induction t generalizing xs with
  | zero =>
    have he : xs.length=1 := by simpa using hl
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp he
    change unpack (pack k N z) = z
    exact unpack_pack (hv z (by simp)) (by simpa using hN)
  | succ t ih =>
    let op := cellMerge k N
    let d := pack k N (0,0)
    have hEven : (xs.map (pack k N)).length%2=0 := by simp [hl,pow_succ]
    have hp := pipe_even op t (xs.map (pack k N)) hEven (pipeInit d t)
    have hpp : pairs op (xs.map (pack k N))=(mergePairs k xs).map (pack k N) :=
      pairs_pack k N xs hv hN
    rw [hpp] at hp
    have hs := merge_spec k xs hv
    have hl' : (mergePairs k xs).length=2^t := by rw [merge_len,hl,pow_succ]; omega
    specialize ih (mergePairs k xs) hl' hs.1 (hs.2.1.trans hN)
    change unpack (pipeOut (t+1) ((xs.map (pack k N)).foldl (pipeStep op (t+1))
      (none,pipeInit d t))) = _
    rw [hp]
    exact ih

def slotBits (k N : ℕ) := k+2+Nat.clog 2 (Nat.log 2 N+1)

theorem state_bound (k N t : ℕ) :
    Fintype.card (Pipe (Cell k N) t) ≤ 2^((t+1)*slotBits k N) := by
  let A := 2^(k+1)
  let C := Nat.log 2 N+1
  let a := Nat.clog 2 C
  have hC : C≤2^a := Nat.le_pow_clog (by decide) _
  have hc : Fintype.card (Cell k N)=A*C := by simp [A,C,Cell]
  have hslot : Fintype.card (Cell k N)+1 ≤ 2^slotBits k N := by
    rw [hc]
    have ha : 1≤A*C := by change 0<2^(k+1)*(Nat.log 2 N+1); positivity
    have h := Nat.mul_le_mul_left A hC
    have he : 2^slotBits k N=2*(A*2^a) := by
      change 2^((k+1+1)+a)=_
      rw [pow_add (2:ℕ) (k+1+1) a,pow_succ (a:=(2:ℕ)) (k+1)]
      dsimp [A]; ring
    rw [he]
    omega
  rw [pipe_card]
  calc
    _ ≤ (2^slotBits k N)^t * 2^slotBits k N :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hslot _) (by omega)
    _ = _ := by rw [← pow_succ, ← pow_mul, Nat.mul_comm]

theorem counter_reader (k r N : ℕ) :
    ∃ ev : Evaluator Unit (ℕ×ℕ) (ℕ×ℕ), ev.bits=(Nat.clog 2 r+1)*slotBits k N ∧
      ∀ zs : List (ℕ×ℕ), zs.length=r → (∀ z∈zs, IsCounter k z) →
        (zs.map val).sum≤N → ev.run () zs=sumK k zs := by
  let t := Nat.clog 2 r
  let d := pack k N (0,0)
  let op := cellMerge k N
  let q := pipeInit d t
  let step (st : Pipe (Cell k N) t) (x : ℕ×ℕ) := pipeStep op t st (pack k N x)
  let zeros := List.replicate (2^t-r) ((0,0) : ℕ×ℕ)
  let out (st : Pipe (Cell k N) t) :=
    unpack (pipeOut t ((zeros.map (pack k N)).foldl (pipeStep op t) st))
  obtain ⟨ev,hbits,hrun⟩ := evaluator_of_states q step out _ (state_bound k N t)
  refine ⟨ev,hbits,?_⟩
  intro zs hlen hv hN
  let padded := zs++zeros
  have hp : padded.length=2^t := by
    have h := Nat.le_pow_clog (by decide : 1<2) r
    simp [padded,zeros,hlen,t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  have hN' : (padded.map val).sum≤N := by simpa [padded,zeros,val] using hN
  rw [hrun]
  have h := pipeline_reads k N t padded hp hv' hN'
  change out (zs.foldl step q) = _
  have he : out (zs.foldl step q) =
      unpack (pipeOut t ((padded.map (pack k N)).foldl (pipeStep op t) q)) := by
    simp only [out,padded,List.map_append,List.foldl_append,List.foldl_map,step,Function.comp_def]
  rw [he,h]
  simp [sumK,hlen,t,padded,zeros]

end ExactPatternStream.CounterProof

namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem clog_cost {r : ℕ} (hr : 2≤r) :
    (Nat.clog 2 r+1:ℕ) ≤ 3 * Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h1 : 1≤Real.logb 2 r := by
    simpa [Real.logb_self_eq_one h2] using
      Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤r by exact_mod_cast hr)
  have hn : Nat.clog 2 r≤Nat.log 2 r+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) r).le
  have hc : (Nat.clog 2 r:ℝ)≤(Nat.log 2 r:ℝ)+1 := by exact_mod_cast hn
  have hl : (Nat.log 2 r:ℝ)≤Real.logb 2 r := by simpa using Real.natLog_le_logb r 2
  push_cast
  linarith

theorem bit_bound {k r N : ℕ} (hk : 1≤k) (hr : 2≤r) (hN : 4≤N) :
    (((Nat.clog 2 r+1)*slotBits k N:ℕ):ℝ) ≤
      12*((k:ℝ)+Real.logb 2 (Real.logb 2 N))*Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hlogN : 2≤Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hc : Nat.clog 2 (Nat.log 2 N+1)≤Nat.log 2 (Nat.log 2 N)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 N))
  have hcast : (Nat.clog 2 (Nat.log 2 N+1):ℝ)≤(Nat.log 2 (Nat.log 2 N):ℝ)+1 := by exact_mod_cast hc
  have hinner : (Nat.log 2 N:ℝ)≤Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have houter : (Nat.log 2 (Nat.log 2 N):ℝ)≤Real.logb 2 (Real.logb 2 N) := by
    calc
      _ ≤ Real.logb 2 (Nat.log 2 N:ℝ) := by simpa using Real.natLog_le_logb (Nat.log 2 N) 2
      _ ≤ _ := Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0<Nat.log 2 N by omega)) hinner
  have houter0 : 0≤Real.logb 2 (Real.logb 2 N) :=
    (show 0≤(Nat.log 2 (Nat.log 2 N):ℝ) by positivity).trans houter
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hs : (slotBits k N:ℝ)≤4*((k:ℝ)+Real.logb 2 (Real.logb 2 N)) := by
    unfold slotBits
    push_cast
    linarith
  have ht := clog_cost hr
  rw [Nat.cast_mul]
  calc
    _ ≤ (3*Real.logb 2 r)*(4*((k:ℝ)+Real.logb 2 (Real.logb 2 N))) :=
      mul_le_mul ht hs (by positivity) (by linarith [show (0:ℝ)≤(Nat.clog 2 r+1:ℕ) by positivity])
    _ = _ := by ring

theorem counters : ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    (∀ zs : List (ℕ × ℕ), 2 ≤ zs.length → (∀ z ∈ zs, IsCounter k z) →
      IsCounter k (sumK k zs) ∧
      val (sumK k zs) ≤ (zs.map val).sum ∧
      ((zs.map val).sum : ℝ) ≤
        Real.exp ((Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) * (val (sumK k zs) : ℝ) ∧
      ∀ (xs : List ℝ) (θ : ℝ),
        List.Forall₂ (fun z x => (val z : ℝ) ≤ x ∧ x ≤ Real.exp θ * (val z : ℝ)) zs xs →
        (val (sumK k zs) : ℝ) ≤ xs.sum ∧
          xs.sum ≤ Real.exp (θ + (Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) *
            (val (sumK k zs) : ℝ)) ∧
    ∀ r N : ℕ, 2 ≤ r → 4 ≤ N →
      ∃ ev : Evaluator Unit (ℕ × ℕ) (ℕ × ℕ),
        (ev.bits : ℝ) ≤ K * ((k : ℝ) + Real.logb 2 (Real.logb 2 N)) * Real.logb 2 r ∧
        ∀ zs : List (ℕ × ℕ), zs.length = r → (∀ z ∈ zs, IsCounter k z) →
          (zs.map val).sum ≤ N → ev.run () zs = sumK k zs := by
  refine ⟨12,?_⟩
  intro k hk
  constructor
  · intro zs _ hv
    obtain ⟨h1,h2,h3⟩ := sum_spec k zs hv
    exact ⟨h1,h2,h3,sum_propagation k zs hv⟩
  · intro r N hr hN
    obtain ⟨ev,hbits,hrun⟩ := counter_reader k r N
    exact ⟨ev,hbits ▸ bit_bound hk hr hN,hrun⟩

end ExactPatternStream.CounterProof

open ExactPatternStream

theorem solution : ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    (∀ zs : List (ℕ × ℕ), 2 ≤ zs.length → (∀ z ∈ zs, IsCounter k z) →
      IsCounter k (sumK k zs) ∧
      val (sumK k zs) ≤ (zs.map val).sum ∧
      ((zs.map val).sum : ℝ) ≤
        Real.exp ((Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) * (val (sumK k zs) : ℝ) ∧
      ∀ (xs : List ℝ) (θ : ℝ),
        List.Forall₂ (fun z x => (val z : ℝ) ≤ x ∧ x ≤ Real.exp θ * (val z : ℝ)) zs xs →
        (val (sumK k zs) : ℝ) ≤ xs.sum ∧
          xs.sum ≤ Real.exp (θ + (Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) *
            (val (sumK k zs) : ℝ)) ∧
    ∀ r N : ℕ, 2 ≤ r → 4 ≤ N →
      ∃ ev : Evaluator Unit (ℕ × ℕ) (ℕ × ℕ),
        (ev.bits : ℝ) ≤ K * ((k : ℝ) + Real.logb 2 (Real.logb 2 N)) * Real.logb 2 r ∧
        ∀ zs : List (ℕ × ℕ), zs.length = r → (∀ z ∈ zs, IsCounter k z) →
          (zs.map val).sum ≤ N → ev.run () zs = sumK k zs := by
  exact CounterProof.counters
