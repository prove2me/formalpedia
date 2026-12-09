-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_regular_round_instruction_sum
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:21:12.829154+00:00
-- url     : https://prove2.me/submissions/e8a5e9f3-82da-4c04-ba99-9d0098876246

import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
private theorem logBound (x n : ℕ) (upper:x≤2*n) : Nat.clog 2 x≤Nat.clog 2 n+1:=by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
  rw [pow_succ];have :=Nat.le_pow_clog (by decide : 1<2) n;omega
private theorem sumStages (R cap slice n t f next Δ live credit worker ini serve sweep rotate U V:ℕ)
    (bounds:t≤2*n ∧ f≤2*n ∧ next≤2*n)
    (a:live≤54+(U+1)*(R+25)) (b:credit≤10)
    (c:worker≤300*(131072*(1+Nat.clog 2 t)+2)) (d:ini≤(slice+1)*(R+48))
    (e:serve≤(29+(V+1)*(R+25))*cap+29) (g:sweep≤6*Δ+33)
    (h:rotate≤400+R+5*(Nat.clog 2 f+Nat.clog 2 next)) :
    let B:=1+Nat.clog 2 n+U+V+Δ
    let C:=54+(R+25)+10+300*(2*131072+2)+(slice+1)*(R+48)+(29+(R+25))*cap+29+6+33+400+R+10
    live+credit+worker+ini+serve+sweep+rotate≤C*B :=by
  intro B C
  have Bpos:1≤B:=by dsimp [B];omega
  have fixed (v:ℕ):v≤v*B:=Nat.le_mul_of_pos_right _ Bpos
  have ub:U+1≤B:=by dsimp [B];omega
  have vb:V+1≤B:=by dsimp [B];omega
  have delta:Δ≤B:=by dsimp [B];omega
  have lt':=logBound t n bounds.1;have lf:=logBound f n bounds.2.1;have ln:=logBound next n bounds.2.2
  have tw:1+Nat.clog 2 t≤2*B:=by dsimp [B];omega
  have lv:Nat.clog 2 f+Nat.clog 2 next≤2*B:=by dsimp [B];omega
  have liveC:live≤(54+(R+25))*B:=by
    calc _ ≤ _:=a
         _ ≤ 54*B+B*(R+25):=Nat.add_le_add (fixed _) (Nat.mul_le_mul_right _ ub)
         _ = _ :=by ring
  have workerC:worker≤(300*(2*131072+2))*B:=by
    calc _ ≤ _:=c
         _ ≤ 300*(131072*(2*B)+2*B):=Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ tw) (fixed _))
         _ = _:=by ring
  have serveC:serve≤((29+(R+25))*cap+29)*B:=by
    calc _ ≤ _:=e
         _ ≤ (29*B+B*(R+25))*cap+29*B:=Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add (fixed _) (Nat.mul_le_mul_right _ vb))) (fixed _)
         _ = _ :=by ring
  have sweepC:sweep≤(6+33)*B:=by
    calc _ ≤ _:=g
         _ ≤ 6*B+33*B:=Nat.add_le_add (Nat.mul_le_mul_left _ delta) (fixed _)
         _ = _ :=by ring
  have rotC:rotate≤(400+R+10)*B:=by
    calc _ ≤ _:=h
         _ ≤ (400+R)*B+5*(2*B):=Nat.add_le_add (fixed _) (Nat.mul_le_mul_left _ lv)
         _ = _:=by ring
  have combined:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add liveC (b.trans (fixed 10))) workerC) (d.trans (fixed _))) serveC) sweepC) rotC
  exact combined.trans (by dsimp only [C];ring_nf;exact le_rfl)
private theorem firstRead {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (N:ℕ)
    (last:BankCompleted L (bankRun L ω c N)) :
    ∃r≤N,BankCompleted L (bankRun L ω c r) ∧ ∀j<r,¬BankCompleted L (bankRun L ω c j):=by
  classical
  have h:∃j,BankCompleted L (bankRun L ω c j):=⟨N,last⟩
  exact ⟨_,Nat.find_min' h last,Nat.find_spec h,fun _ hj=>Nat.find_min h hj⟩

theorem solution (R:Program) (cap slice:ℕ) : ∃ C:ℝ,0≤C ∧ ∀ (w:ℕ) (ω:ℕ→BitVec w)
    (st:BankConfig w) (n phaseSize edits newSize reclaimed:ℕ) (U V Q:ℝ),
    0≤U → 0≤V → 0≤Q → phaseSize≤2*n → edits≤2*n → newSize≤2*n →
    ∀ live credit work init background sweep rotate:ℕ,
    live≤54+(⌊U+Q⌋₊+1)*(R.length+25) → credit≤10 →
    work≤300*(131072*(1+Nat.clog 2 phaseSize)+2) → init≤(slice+1)*(R.length+48) →
    background≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29 → sweep≤6*reclaimed+33 →
    rotate≤400+R.length+5*(Nat.clog 2 edits+Nat.clog 2 newSize) →
    let L:=program R cap slice
    BankCompleted L (bankRun L ω st (live+credit+work+init+background+sweep+rotate)) →
    ∃ steps,BankCompleted L (bankRun L ω st steps) ∧ (∀a<steps,¬BankCompleted L (bankRun L ω st a)) ∧
      (steps:ℝ)≤C*(1+(Nat.clog 2 n:ℝ)+(U+V)+Q+reclaimed) := by
  let C:=54+(R.length+25)+10+300*(2*131072+2)+(slice+1)*(R.length+48)+(29+(R.length+25))*cap+29+6+33+400+R.length+10
  refine ⟨(C:ℝ),by positivity,?_⟩
  intro w ω st n t f s δ U V Q hu hv hq ht hf hs live credit work ini bg sweep rotate a b c d e g h L block
  obtain ⟨r,rr,done,early⟩:=firstRead L ω st _ block
  have cost:=sumStages R.length cap slice n t f s δ live credit work ini bg sweep rotate ⌊U+Q⌋₊ ⌊V⌋₊ ⟨ht,hf,hs⟩ a b c d e g h
  change _≤C*(1+Nat.clog 2 n+⌊U+Q⌋₊+⌊V⌋₊+δ) at cost
  have realCost:(r:ℝ)≤C*(1+(Nat.clog 2 n:ℝ)+(⌊U+Q⌋₊:ℕ)+(⌊V⌋₊:ℕ)+δ):=by exact_mod_cast rr.trans cost
  refine ⟨_,done,early,realCost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  linarith only [Nat.floor_le (show 0≤U+Q by linarith),Nat.floor_le hv]
