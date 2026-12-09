-- Prove2me | solution 1 for DynBrooks.shared_bank_storage_representation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:04:15.837454+00:00
-- url     : https://prove2.me/submissions/dc98e563-4e77-4bf7-9bf6-2a404be98410

import Definitions.hex_4b.hex_30.Def_DynBrooks_SharedBankStorage

open DynBrooks DynApproxIdx.Main

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem init (R B w : ℕ) (fits : bankFits (sharedBankGuard R B) w 0) :
    sharedBankInvariant R B w 0 (fun _ => 0) := by
  refine ⟨{pages:=[],cache:=fun _ _ => 0,live:=by simp [LiveDirectoryPages],keysFit:=by simp,
           capacity:=by simpa using fits,valid:=?_,bounded:=?_,sizeWord:=by simp,pageWord:=by simp,
           counts:=?_,directory:=?_,arena:=?_}⟩
  · intro _ _ j hj hn; simp at hn; omega
  · intro _ _ j hj hn; simp at hn; omega
  · intro _ _; simp
  · intro _ _; simp [pageNumber]
  · intro row f _
    by_cases h : row=0 <;> simp [sharedLaneWord,h]

private theorem high {R a : ℕ} (h : 32+2*R≤a) : ¬packedWorkingReg R a := by
  rintro (⟨_,small⟩|⟨i,hi,eq⟩)
  · omega
  · unfold packedCoreReg at eq; omega

private theorem middle {R a : ℕ} (lo : 28≤a) (hi : a<32) : ¬packedWorkingReg R a := by
  rintro (⟨_,small⟩|⟨i,_,eq⟩)
  · omega
  · unfold packedCoreReg at eq; omega

private theorem odd_fixed {R a : ℕ} (h : a%2=1) : ¬packedWorkingReg R a := by
  rintro (⟨even,_⟩|⟨i,_,eq⟩)
  · omega
  · unfold packedCoreReg at eq; omega

private theorem preserve (R B w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (m m' : ℕ → BitVec w)
    (inv : sharedBankInvariant R B w cells m) (frame : ∀ a, ¬packedWorkingReg R a → m' a=m a) :
    sharedBankInvariant R B w cells m' := by
  obtain ⟨s⟩ := inv
  refine ⟨{pages:=s.pages,cache:=s.cache,live:=s.live,keysFit:=s.keysFit,capacity:=s.capacity,
           valid:=s.valid,bounded:=s.bounded,sizeWord:=(frame _ (middle (by decide) (by decide))).trans s.sizeWord,
           pageWord:=(frame _ (middle (by decide) (by decide))).trans s.pageWord,counts:=?_,directory:=?_,arena:=?_}⟩
  · intro b hb
    rw [frame _ (high (by unfold packedCountReg packedCoreReg; omega)),s.counts b hb]
  · intro a ha
    rw [frame a (odd_fixed ha),s.directory a ha]
  · intro row f hf
    rw [frame _ (high (by unfold packedPageField sharedBankBase; omega)),s.arena row f hf]

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem pbound (pages : List ℕ) (k : ℕ) : pageNumber pages k ≤ pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega

private theorem memorySpace {R B w} (c : BankConfig w) (d : Config w)
    (s : SharedBankStorage R B w c.cells d.mem) :
    LeReal (usedCells d) (((sharedBankBase R B+sharedBankStride B+1 : ℕ):ℝ)*(1+c.cells.support.card)) := by
  classical
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let z := c.cells.support.card
  let N := base+stride*(z+1)
  let even := (Finset.range N).image (fun i => 2*i)
  let S := even ∪ s.pages.toFinset
  let owned := {a : ℕ | d.mem a≠0}
  have allowed : owned ⊆ (S : Set ℕ) := by
    intro a ha
    apply Finset.mem_union.mpr
    change d.mem a≠0 at ha
    by_cases odd : a%2=1
    · right
      by_contra absent
      have h : a∉s.pages := fun m => absent (List.mem_toFinset.mpr m)
      have val := s.directory a odd
      rw [pageNumber,if_neg h,Nat.mul_zero] at val
      exact ha (BitVec.eq_of_toNat_eq val)
    · left
      have evenA : 2*(a/2)=a := by omega
      apply Finset.mem_image.mpr
      refine ⟨a/2,Finset.mem_range.mpr ?_,evenA⟩
      by_contra lack
      have large : N≤a/2 := by omega
      let i := a/2-base
      let row := i/stride
      let f := i%stride
      have hs : 0<stride := by dsimp [stride,sharedBankStride]; omega
      have fl : f < stride := Nat.mod_lt _ hs
      have lo : stride*(z+1) ≤ i := by dsimp [N] at large; dsimp [i]; omega
      have above : z+1≤row := (Nat.le_div_iff_mul_le hs).2 (by simpa [Nat.mul_comm] using lo)
      have divmod : stride*row+f=i := Nat.div_add_mod _ _
      have addr : packedPageField base stride row f=a := by
        calc
          _ = 2*(base+(stride*row+f)) := by unfold packedPageField; ring
          _ = _ := by rw [divmod]; dsimp [N] at large; dsimp [i]; omega
      have nle : s.pages.length≤z := nbound s.live
      have out : s.pages.length<row := by omega
      have dead := s.arena row f fl
      rw [← addr] at ha
      exact ha (by simpa only [sharedLaneWord,or_true,if_true,out] using dead)
  have finite : owned.Finite := (Finset.finite_toSet S).subset allowed
  have asFinite : finite.toFinset ⊆ S := by simpa using allowed
  have cover : finite.toFinset.card ≤ N+z := by
    refine (Finset.card_le_card asFinite).trans ((Finset.card_union_le _ _).trans ?_)
    exact Nat.add_le_add (by simpa [even] using Finset.card_image_le (s:=Finset.range N) (f:=fun i => 2*i))
      (s.pages.toFinset_card_le.trans (nbound s.live))
  refine ⟨finite.toFinset.card,finite.encard_eq_coe_toFinset_card,?_⟩
  have h : finite.toFinset.card ≤ (base+stride+1)*(1+z) := by
    apply cover.trans
    dsimp [N]
    nlinarith
  exact_mod_cast h

private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private theorem dataView {R B w} (c : BankConfig w) (d : Config w)
    (s : SharedBankStorage R B w c.cells d.mem) : BankPayloadView (sharedBankBase R B) B d c.cells := by
  intro b hb k _
  let f := 4*b+k%2
  let i := pageNumber s.pages (directorySlot k)
  have hp : k%2 < 2 := Nat.mod_lt _ (by decide)
  have lanes : f < 4*B := by dsimp [f]; omega
  have fl : f < sharedBankStride B := by unfold sharedBankStride; omega
  have addr : payloadAddress d.mem (sharedBankBase R B) b k=
      packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
    rw [payloadAddress,s.directory _ (slot_odd k),packedPageField,payloadLane]
    dsimp [i,f]; ring
  have il : i ≤ s.pages.length := pbound _ _
  have bound := nbound s.live
  change payloadAddress d.mem (sharedBankBase R B) b k < 2^w ∧ d.mem (payloadAddress d.mem (sharedBankBase R B) b k)=_
  rw [addr]
  refine ⟨fieldBound s.capacity (by omega) fl,?_⟩
  rw [s.arena i f fl]
  by_cases present : directorySlot k∈s.pages
  · have eq : i=s.pages.idxOf (directorySlot k)+1 := by simp [i,pageNumber,present]
    have nz : i≠0 := by omega
    have rb : f/4=b := by dsimp [f]; omega
    have rp : f%4=k%2 := by dsimp [f]; omega
    rw [sharedLaneWord,if_neg (by omega : ¬(i=0 ∨ s.pages.length < i))]
    simp only [if_pos lanes,
      rb,rp,if_pos hp,eq,Nat.add_one_sub_one,List.getElem?_idxOf present,Option.getD_some,slot_half,Nat.div_add_mod]
  · have cell : c.cells (b,k)=0 := by
      by_contra hv
      apply present
      apply List.mem_toFinset.mp
      rw [s.live.2]
      exact Finset.mem_image.mpr ⟨(b,k),Finsupp.mem_support_iff.mpr hv,rfl⟩
    simp [i,pageNumber,present,sharedLaneWord,cell]

private theorem rawKey {R B w} (c : BankConfig w) (d : Config w) (s : SharedBankStorage R B w c.cells d.mem)
    (b j : ℕ) (hb : b < B) (hj : 0 < j) (hi : j ≤ s.pages.length) :
    d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j (4*b+2)) =
      BitVec.ofNat w (sharedRowKeys c.cells s.pages b j) := by
  have fl : 4*b+2 < sharedBankStride B := by unfold sharedBankStride; omega
  have ih : j-1 < s.pages.length := by omega
  rw [s.arena _ _ fl]
  rw [sharedLaneWord,if_neg (by omega : ¬(j=0 ∨ s.pages.length < j))]
  simp [sharedRowKeys,show 4*b+2 < 4*B by omega,
    show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega,List.getElem?_eq_getElem ih,show j≠0 by omega]

private theorem rawCache {R B w} (c : BankConfig w) (d : Config w) (s : SharedBankStorage R B w c.cells d.mem)
    (b j : ℕ) (hb : b < B) (hj : 0 < j) :
    d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j (sharedCacheField B b)) =
      tournamentCacheWord w s.pages.length (s.cache b) j := by
  let f := sharedCacheField B b
  have fhi : f < 5*B+1 := by dsimp [f,sharedCacheField]; omega
  have fl : f < sharedBankStride B := fhi
  have lane : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  have flo : 4*B < f := by dsimp [f,sharedCacheField]; omega
  change d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j f)=_
  rw [s.arena _ _ fl]
  by_cases t : j ≤ s.pages.length
  · simp [sharedLaneWord,tournamentCacheWord,t,show ¬(j=0 ∨ s.pages.length < j) by omega,
      show ¬f < 4*B by omega,show f≠4*B by omega,fhi,lane]
  · simp [sharedLaneWord,tournamentCacheWord,t,show s.pages.length < j by omega]

theorem solution (hrows : SharedPageTournamentSpec) : SharedBankStorageSpec := by
  refine ⟨init,preserve,?_⟩
  intro R B w c d s
  refine ⟨dataView c d s,memorySpace c d s,fun b hb => s.counts b hb,?_⟩
  intro b hb
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let n := s.pages.length
  let z := c.cells.support.card
  let ka := 4*b+2
  let ca := sharedCacheField B b
  have klt : ka < stride := by dsimp [ka,stride,sharedBankStride]; omega
  have clt : ca < stride := by dsimp [ca,stride,sharedBankStride,sharedCacheField]; omega
  have inequality : ka≠ca := by dsimp [ka,ca,sharedCacheField]; omega
  have pos : 0 < stride := by dsimp [stride,sharedBankStride]; omega
  have nl : n ≤ z := nbound s.live
  have signed : n < 2^(w-1) := by
    have r := room s.capacity
    change 2*(base+stride*(2*z+2))<_ at r
    have mn := Nat.mul_le_mul_left (2*z+2) (show 1 ≤ stride from pos)
    nlinarith only [r,mn,nl]
  have minAddr (f : ℕ) : 28 ≤ packedPageField base stride 0 f := by dsimp [base,sharedBankBase,packedPageField]; omega
  dsimp only
  refine ⟨signed,by omega,minAddr _,minAddr _,?_,?_,?_,?_,?_,?_⟩
  · rw [coordinate]
    exact fieldBound s.capacity (by omega) klt
  · rw [coordinate]
    exact fieldBound s.capacity (by omega) clt
  · intro x y
    rw [coordinate,coordinate]
    exact disjointFields klt clt inequality
  · intro j hj hi
    rw [coordinate]
    exact ⟨(s.bounded _ hb _ hj hi).1,(s.bounded _ hb _ hj hi).2,rawKey c d s b j hb hj hi⟩
  · intro j hj
    rw [coordinate]
    exact rawCache c d s b j hb hj
  · intro non
    have hit := hrows.1 w c s.pages s.live (fun a ha => (s.keysFit a ha).2) b (s.cache b) (s.valid _ hb) non
    have nn : 0 < s.pages.length := by
      obtain ⟨k,hk⟩ := non
      obtain ⟨a,ha,_⟩ := Finset.mem_image.mp hk
      have ap : a∈c.cells.support := (Finset.mem_filter.mp ha).1
      have m : directorySlot a.2 ∈ s.pages := by
        apply List.mem_toFinset.mp
        rw [s.live.2]
        exact Finset.mem_image.mpr ⟨a,ap,rfl⟩
      exact List.length_pos_of_mem m
    have reg := rawCache c d s b 1 hb (by decide)
    change d.mem (packedPageField base stride 0 ca+2*stride)=_
    have eq : packedPageField base stride 0 ca+2*stride=packedPageField base stride 1 ca := by
      unfold packedPageField; ring
    rw [eq]
    simpa only [tournamentCacheWord,if_pos (show 1 ≤ s.pages.length by omega),hit] using reg
