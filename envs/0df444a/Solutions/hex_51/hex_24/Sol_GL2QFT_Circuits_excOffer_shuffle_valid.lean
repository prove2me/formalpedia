-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_shuffle_valid
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:54:35.118688+00:00
-- url     : https://prove2.me/submissions/b058be26-2d41-4391-a57c-1e7c57729a25

import Definitions.hex_ae.hex_c1.Def_GL2QFT_Circuits_ExceptionalShuffle
import Theorems.hex_af.hex_25.Thm_GL2QFT_Circuits_excOffer_unrank

/-! Correctness of the two-register exceptional shuffle. Label field parsing
and little-endian bit arithmetic reuse the mission's accepted rfixSort_uniform
and excParityPhase_uniform proofs (Apache-2.0). -/
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace ExceptionalParity
lemma root_carry (D : FieldData) (γ α : D.Lab) (h : 2*α=γ) :
    2*α.val = γ.val + (D.q-1)*(slot D α).toNat := by
  let m := D.q-1
  have hm : 0 < m := by dsimp [m]; have := D.one_lt_q; omega
  have hv : (2*α.val)%m = γ.val := by
    have ht : ((2*α.val:ℕ):D.Lab)=γ := by push_cast; simpa using h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val ht
  have hl : α.val < m := ZMod.val_lt _
  change 2*α.val=γ.val+m*(decide (m≤2*α.val)).toNat
  by_cases hc : m≤2*α.val
  · rw [Nat.mod_eq_sub_mod hc,Nat.mod_eq_of_lt (by omega)] at hv
    simp [hc]; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    have hg : γ.val < m := ZMod.val_lt _
    simp [hc,hv,hg]
end ExceptionalParity
namespace OfferTransfer
lemma flag_phys (D : FieldData) (γ : D.Lab) (o : Out D) :
    physical D 0 γ o (rejectionWire D 0)=false := by
  have h : 3*D.labW+1 < suffixWidth D 0 := by
    unfold suffixWidth; simp only [Nat.zero_add]; nlinarith [sq_nonneg (D.labW : ℤ)]
  have hn : ¬ (Fin.natAdd D.labW (rejectionWire D 0)).val < 4*D.labW+1 := by
    change ¬D.labW+(suffixWidth D 0-1)<_; omega
  simp only [physical,padTo,dif_neg hn]

lemma candidate_eq (D : FieldData) (γ α : D.Lab) (b : Bool) (hr : 2*α=γ) (hs : slot D α=b) :
    candidate D γ b = α := by
  have h := ExceptionalParity.root_carry D γ α hr
  rw [hs] at h
  simp [candidate,← h]
end OfferTransfer
namespace OfferBounds
lemma count_bounds (D : FieldData) (hd : 2<D.q) :
    0<rankCount D ∧ rankCount D≤D.q-2 ∧ D.q/2≤rankCount D := by
  have h0 : D.q-2≠0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (D.q-2)
  rw [pow_succ] at h2
  simp only [rankCount,rankBits,Nat.log2_eq_log_two]
  exact ⟨by positivity,h1,by omega⟩
end OfferBounds
namespace OfferInjective
lemma seed_flag (D : FieldData) (j : Channel D) (t : Bool) :
    seed D j t (rejectionWire D 0)=true := by simp [seed]

lemma rank_lt_word (D : FieldData) (hd : 2<D.q) (j : Rank D) : j.val<2^D.labW := by
  have hr := (OfferBounds.count_bounds D hd).2.1
  have hq := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (le_refl D.labW)
  change D.q^2≤2^D.labW at hq
  have hc := j.isLt; have hh : D.q≤D.q^2 := Nat.le_self_pow (by decide) D.q
  omega

lemma tag_lt_word (D : FieldData) (hd : 2<D.q) (j : Channel D) : tag D j<2^D.labW := by
  have hq := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (le_refl D.labW)
  change D.q^2≤2^D.labW at hq
  have h : 4<2^D.labW := by nlinarith
  rcases j with u|b|r|r <;> simp only [tag] <;> (try split) <;> omega

lemma idx_lt_word (D : FieldData) (hd : 2<D.q) (j : Channel D) : idx D j<2^D.labW := by
  rcases j with u|b|r|r <;> simp only [idx] <;> first | positivity | exact rank_lt_word D hd _
end OfferInjective
namespace SortToolbox.Engine
def extendQ {n : ℕ} (q : Qubits n) (a : ℕ) : Bool :=
  if h : a < n then q ⟨a, h⟩ else false

def bitsVal (σ : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if σ w then 1 else 0) + 2 * bitsVal σ ws

lemma bitsVal_cons (σ : ℕ → Bool) (w : ℕ) (ws : List ℕ) :
    bitsVal σ (w :: ws) = (if σ w then 1 else 0) + 2 * bitsVal σ ws := rfl

lemma bitsVal_congr {σ₁ σ₂ : ℕ → Bool} {ws : List ℕ} (h : ∀ w ∈ ws, σ₁ w = σ₂ w) :
    bitsVal σ₁ ws = bitsVal σ₂ ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [bitsVal]
      rw [h w List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem w hx))]

lemma bitsVal_eq_of_testBit (σ : ℕ → Bool) (ws : List ℕ) (v : ℕ) (hv : v < 2 ^ ws.length)
    (h : ∀ k (hk : k < ws.length), σ ws[k] = Nat.testBit v k) :
    bitsVal σ ws = v := by
  induction ws generalizing v with
  | nil => simp at hv; simp [bitsVal, hv]
  | cons w ws ih =>
      rw [bitsVal_cons]
      have hv2 : v / 2 < 2 ^ ws.length := by
        simp only [List.length_cons, pow_succ'] at hv; omega
      have ih' := ih (v / 2) hv2 fun k hk => by
        rw [← Nat.testBit_succ]
        exact h (k + 1) (Nat.succ_lt_succ hk)
      have h0 := h 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero, Nat.testBit_zero] at h0
      rw [ih']
      rcases Nat.mod_two_eq_zero_or_one v with hm | hm
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at h0
        simp [h0]; omega
      · simp only [hm, decide_true, ↓reduceIte] at h0
        simp [h0]; omega
end SortToolbox.Engine
open SortToolbox.Engine
namespace ParityCircuit
def inputWord (l : List Bool) (off : ℕ) : List ℕ := (List.range l.length).map (off+·)
lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hq2_lt : D.q ^ 2 - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have hlab2_lt : ∀ k : D.Lab2, k.val < 2 ^ D.labW := fun k =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt k) hq2_lt) hpow
  have h4 : 4 ≤ D.labW := four_le_labW D hq
  have h3_lt : 3 < 2 ^ D.labW := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab2_lt _

lemma input_fits (D : FieldData) (c : ℕ) : 4*D.labW+1 ≤ D.labW+suffixWidth D c := by
  have h := Nat.pow_le_pow_right (by omega : 0 < D.labW+2) (by omega : 2 ≤ c+2)
  unfold suffixWidth
  nlinarith [sq_nonneg (D.labW : ℤ)]

lemma low_word (D : FieldData) (hq : 2 < D.q) (c : ℕ) (γ : D.Lab) (μ : D.Irr) (j : Fin 3)
    (l : List Bool) (hw : l.length=D.labW) :
    bitsVal (extendQ (physical D c γ (.inl μ))) (inputWord l (j.val*D.labW)) = D.irrFields μ j := by
  have hf := input_fits D c
  have hfit := irrFields_lt D hq μ j
  apply bitsVal_eq_of_testBit
  · simpa [inputWord,hw] using hfit
  · intro k hk
    have hk' : k < D.labW := by simpa [inputWord,hw] using hk
    have hj : j.val<3 := j.isLt
    have hlow : j.val*D.labW+k < 3*D.labW := by
      have h := Nat.mul_le_mul_right D.labW (by omega : j.val+1≤3)
      rw [Nat.add_mul,Nat.one_mul] at h; omega
    have hsub : j.val*D.labW+k < suffixWidth D c := by omega
    have hidx : D.labW+(j.val*D.labW+k) < 4*D.labW := by omega
    have hwk : (inputWord l (j.val*D.labW))[k]=j.val*D.labW+k := by simp [inputWord]
    rw [hwk]
    simp only [extendQ,dif_pos hsub,physical,
      padTo,Fin.val_natAdd,dif_pos (by omega : D.labW+(j.val*D.labW+k) < 4*D.labW+1),gammaExtCode]
    change Fin.append _ _ (Fin.castAdd 1 (⟨_,hidx⟩ : Fin (4*D.labW))) = _
    rw [Fin.append_left]
    have hp : D.labW+(j.val*D.labW+k)=(j.val+1)*D.labW+k := by ring
    have hd : (D.labW+(j.val*D.labW+k))/D.labW=j.val+1 := by
      rw [hp,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hk',zero_add]
    have hm : (D.labW+(j.val*D.labW+k))%D.labW=k := by
      rw [hp,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hk']
    simp only [FieldData.gammaIrrCode,packNat,hd,hm]
    fin_cases j <;> rfl
end ParityCircuit
namespace OfferUnrank
abbrev inverse := GL2QFT.Circuits.excOffer_unrank
end OfferUnrank
open OfferInjective
namespace ShuffleFacts

lemma read_eq (s : ℕ → Bool) (l : List ℕ) : readBits s l=bitsVal s l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : s a <;> simp [readBits,bitsVal,h,ih]

lemma word_value (D : FieldData) (a : Lane D) (k v : ℕ) (hv : v<2^D.labW)
    (hl : (k+1)*D.labW≤laneWidth D)
    (hb : ∀ j (hj : j<D.labW),
      a ⟨k*D.labW+j,by rw [Nat.add_mul,Nat.one_mul] at hl; omega⟩=v.testBit j) : word D a k=v := by
  unfold word; rw [read_eq]
  apply bitsVal_eq_of_testBit
  · simpa using hv
  · intro j hj
    have h : j<D.labW := by simpa using hj
    have he : k*D.labW+j<laneWidth D := by rw [Nat.add_mul,Nat.one_mul] at hl; omega
    simpa [he] using hb j h

lemma seed_data (D : FieldData) (hd : 2<D.q) (j : Channel D) (t : Bool) :
    let a := (splitLanes D (seed D j t)).1
    word D a 0=tag D j ∧ word D a 1=idx D j ∧ a ⟨3*D.labW,by unfold laneWidth;omega⟩=t := by
  have H := lanes_fit D
  have hW : 0<D.labW := by have := ParityCircuit.four_le_labW D hd; omega
  have hfar (i : Fin (suffixWidth D 0)) (hi : i.val<laneWidth D) : i≠rejectionWire D 0 := by
    intro e; have he := congrArg Fin.val e; change i.val=suffixWidth D 0-1 at he; unfold laneWidth at H hi; omega
  dsimp only
  constructor
  · apply word_value _ _ _ _ (tag_lt_word D hd j) (by unfold laneWidth; omega)
    intro x hx; simp only [splitLanes,seed,zero_mul,zero_add]
    rw [if_neg (hfar _ (by change x<3*D.labW+1; omega)),if_neg (by omega : x≠3*D.labW),if_pos hx]
  constructor
  · apply word_value _ _ _ _ (idx_lt_word D hd j) (by unfold laneWidth; omega)
    intro x hx; simp only [splitLanes,seed,one_mul]
    rw [if_neg (hfar _ (by change D.labW+x<3*D.labW+1; omega)),
      if_neg (by omega : D.labW+x≠3*D.labW),if_neg (by omega : ¬D.labW+x<D.labW),
      if_pos (by omega : D.labW+x<2*D.labW),Nat.add_sub_cancel_left]
  · simp only [splitLanes,seed,if_true]
    rw [if_neg (hfar _ (by change 3*D.labW<3*D.labW+1; omega))]

lemma channel_words (D : FieldData) (j : Channel D) : channelOfWords D (tag D j) (idx D j)=j := by
  rcases j with ⟨⟩|b|r|r
  · rfl
  · cases b <;> rfl
  · simp [channelOfWords,tag,idx,Nat.mod_eq_of_lt r.isLt]
  · simp [channelOfWords,tag,idx,Nat.mod_eq_of_lt r.isLt]

lemma physical_word (D : FieldData) (hd : 2<D.q) (γ : D.Lab) (μ : D.Irr) (j : Fin 3) :
    word D (splitLanes D (physical D 0 γ (.inl μ))).1 j.val=D.irrFields μ j := by
  let l := List.replicate D.labW false
  have hw : l.length=D.labW := by simp [l]
  have he := ParityCircuit.low_word D hd 0 γ μ j l hw
  rw [word,read_eq,←he]
  simp only [ParityCircuit.inputWord,hw]
  apply bitsVal_congr
  intro y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
  have hk' : k<D.labW := List.mem_range.mp hk
  have hj := j.isLt
  have H := lanes_fit D
  have hw' := Nat.mul_le_mul_right D.labW (show j.val+1≤3 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hw'
  have hlow : j.val*D.labW+k<laneWidth D := by unfold laneWidth; omega
  have hfull : j.val*D.labW+k<suffixWidth D 0 := by omega
  simp [splitLanes,extendQ,hlow,hfull]

lemma backward_good (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (b : Bool)
    (ha : 2*α=γ) (hs : slot D α=b) (o : Out D) (j : Channel D) (h : sourceFor D γ α o=some j) :
    backward D γ b (splitLanes D (physical D 0 γ o)).1=j := by
  have hc := OfferTransfer.candidate_eq D γ α b ha hs
  rcases o with μ|μ
  · have h0 := physical_word D hd γ μ 0
    have h1 := physical_word D hd γ μ 1
    simp only [Fin.val_zero,Fin.val_one] at h0 h1
    simp only [backward,hc,h0,h1]
    rcases μ with δ|δ|p|k <;> simp only [sourceFor] at h <;> split_ifs at h <;> try contradiction
    all_goals obtain rfl := Option.some.inj h
    all_goals simp [FieldData.irrFields,(ZMod.val_injective (D.q-1)).eq_iff]
  · simp [sourceFor] at h

lemma forward_seed (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (b : Bool)
    (ha : 2*α=γ) (hs : slot D α=b) (j : Channel D) (t : Bool) :
    forward D γ b (splitLanes D (seed D j t)).1 = if t then none else unrank D γ α j := by
  have hc := OfferTransfer.candidate_eq D γ α b ha hs
  obtain ⟨h1,h2,h3⟩ := seed_data D hd j t
  cases t <;> simp [forward,hc,ha,hs,h1,h2,h3,channel_words]

lemma forward_empty (D : FieldData) (γ : D.Lab) (b : Bool) (h : roots D γ b=∅) (a : Lane D) :
    forward D γ b a=none := by
  let α := candidate D γ b
  have he : ¬(2*α=γ ∧ slot D α=b) := by
    intro hh; have hm : α∈roots D γ b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
    simpa [h] using hm
  simp only [forward]; split_ifs with ht
  · exact (he ⟨ht.1,ht.2.1⟩).elim
  · rfl


end ShuffleFacts
open ShuffleFacts
namespace ShuffleRoute

lemma high_seed (D : FieldData) (j : Channel D) (t : Bool) (i : Fin (suffixWidth D 0))
    (hi : laneWidth D ≤ i.val) (hh : i.val<suffixWidth D 0-1) : seed D j t i=false := by
  have hn : i≠rejectionWire D 0 := by
    intro e; have h := congrArg Fin.val e; change i.val=suffixWidth D 0-1 at h; omega
  unfold laneWidth at hi
  simp [seed,hn,show i.val≠3*D.labW by omega,show ¬i.val<D.labW by omega,
    show ¬i.val<2*D.labW by omega]

lemma high_phys (D : FieldData) (γ : D.Lab) (o : Out D) (i : Fin (suffixWidth D 0))
    (hi : laneWidth D ≤ i.val) : physical D 0 γ o i=false := by
  unfold laneWidth at hi
  have h : ¬(Fin.natAdd D.labW i).val<4*D.labW+1 := by rw [Fin.val_natAdd]; omega
  simp only [physical,padTo,dif_neg h]

lemma split_seed (D : FieldData) (j : Channel D) (t : Bool) :
    splitLanes D (seed D j t)=((splitLanes D (seed D j t)).1,fun _ => false,fun _ => false,true) := by
  have H := lanes_fit D
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
  · apply high_seed <;> have := i.isLt <;> simp only [Fin.val_mk] <;> omega
  · have hi := i.isLt; unfold gapWidth at hi
    apply high_seed <;> simp only [Fin.val_mk] <;> omega
  · exact OfferInjective.seed_flag D j t

lemma split_phys (D : FieldData) (γ : D.Lab) (o : Out D) :
    splitLanes D (physical D 0 γ o)=((splitLanes D (physical D 0 γ o)).1,fun _ => false,fun _ => false,false) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
  · apply high_phys; simp [splitLanes]
  · apply high_phys; simp only [Fin.val_mk]; omega
  · exact OfferTransfer.flag_phys D γ o

lemma split_shuffle (D : FieldData) (γ : D.Lab) (b : Bool) (z : Suffix D 0) :
    splitLanes D (shuffle D γ b z)=
      exchange (fun a => (forward D γ b a).elim (fun _ => false) (fun o => (splitLanes D (physical D 0 γ o)).1))
        (fun a => (splitLanes D (seed D (backward D γ b a) false)).1)
        (fun a => (forward D γ b a).isSome) (splitLanes D z) := by
  exact (laneEquiv D).apply_symm_apply _

lemma accepted (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (b : Bool) (ha : 2*α=γ)
    (hs : slot D α=b) (j : Channel D) (o : Out D) (h : sourceFor D γ α o=some j) :
    shuffle D γ b (seed D j false)=physical D 0 γ o := by
  apply (laneEquiv D).injective
  change splitLanes D _=splitLanes D _
  have hf := forward_seed D hd γ α b ha hs j false
  simp only [Bool.false_eq_true,if_false,(OfferUnrank.inverse D hd γ α ha o j).mpr h] at hf
  have hb := backward_good D hd γ α b ha hs o j h
  rw [split_shuffle,split_seed,split_phys]
  simp only [exchange,Equiv.coe_fn_mk,hf,Option.elim_some,Option.isSome_some,Bool.true_xor,true_and]
  have hx (a : Lane D) : laneXor (fun _ => false) a=a := by funext i; simp [laneXor]
  have hxx (a : Lane D) : laneXor a a=(fun _ => false) := by funext i; simp [laneXor]
  simp [hx,hb,hxx]

lemma rejected (D : FieldData) (γ : D.Lab) (b : Bool) (j : Channel D) (t : Bool)
    (hf : forward D γ b (splitLanes D (seed D j t)).1=none) :
    shuffle D γ b (seed D j t) (rejectionWire D 0)=true := by
  change (splitLanes D _).2.2.2=true
  rw [split_shuffle,split_seed]
  simp [exchange,hf]

lemma on_seed (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (b : Bool)
    (ha : 2*α=γ) (hs : slot D α=b) (j : Channel D) (t : Bool) (z : Suffix D 0)
    (hz : z (rejectionWire D 0)=false) :
      (if shuffle D γ b (seed D j t)=z then (1:ℂ) else 0)=
        ∑ o : Out D, if physical D 0 γ o=z ∧ t=false ∧ sourceFor D γ α o=some j then 1 else 0 := by
  have hbad (t : Bool) (hf : forward D γ b (splitLanes D (seed D j t)).1=none) :
      shuffle D γ b (seed D j t)≠z := by
    intro he; have hh := rejected D γ b j t hf; rw [he,hz] at hh; contradiction
  have hf := forward_seed D hd γ α b ha hs j t
  cases t with
  | true => simp_all
  | false =>
    simp only [Bool.false_eq_true,if_false] at hf
    cases hu : unrank D γ α j with
    | none =>
      have hn (o : Out D) : sourceFor D γ α o≠some j := by
        intro h; have he := (OfferUnrank.inverse D hd γ α ha o j).mpr h; rw [hu] at he; contradiction
      simp [hbad false (hf.trans hu),hn]
    | some o =>
      have ho := (OfferUnrank.inverse D hd γ α ha o j).mp hu
      have hn (k : Out D) (hk : k≠o) : sourceFor D γ α k≠some j := by
        intro h; have he := (OfferUnrank.inverse D hd γ α ha k j).mpr h; exact hk (Option.some.inj (he.symm.trans hu))
      rw [accepted D hd γ α b ha hs j o ho,Finset.sum_eq_single o]
      · simp [ho]
      · intro k _ hk; simp [hn k hk]
      · simp

theorem valid (b : Bool) : Routes b (fun D γ => shuffle D γ b) := by
  refine ⟨fun D hd γ α ha hs j t z hz => on_seed D hd γ α b ha hs j t z hz,?_⟩
  intro D hd γ h j t o he
  have hr := rejected D γ b j t (forward_empty D γ b h _)
  rw [he,OfferTransfer.flag_phys D γ o] at hr
  contradiction


end ShuffleRoute
end
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
theorem solution (b : Bool) : Offers.Routes b (fun D γ => Offers.shuffle D γ b) := ShuffleRoute.valid b
