-- Prove2me | solution 1 for DynBrooks.verify_existing_bank_insert_arm
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:36:18.724711+00:00
-- url     : https://prove2.me/submissions/dfe69b36-4c5c-4b51-beb2-f587619b04b2

import Definitions.hex_7c.hex_fe.Def_DynBrooks_StableBankArm

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem keyWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) (le : j ≤ pages.length) :
    sharedLaneWord B pages cells cache j (4*b+2)=BitVec.ofNat w (sharedRowKeys cells pages b j) := by
  have look : j-1<pages.length := by omega
  rw [sharedLaneWord,if_neg (by omega : ¬(j=0 ∨ pages.length<j))]
  simp [sharedRowKeys,show 4*b+2<4*B by omega,show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega,
    List.getElem?_eq_getElem look,show j≠0 by omega]
private theorem cacheWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) :
    sharedLaneWord B pages cells cache j (sharedCacheField B b)=tournamentCacheWord w pages.length (cache b) j := by
  let f := sharedCacheField B b
  have fl : 4*B < f := by dsimp [f,sharedCacheField]; omega
  have hi : f<5*B+1 := by dsimp [f,sharedCacheField]; omega
  have bank : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  change sharedLaneWord B pages cells cache j f=_
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,le,show ¬(j=0 ∨ pages.length<j) by omega,
      show ¬f<4*B by omega,show f≠4*B by omega,hi,bank]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]

theorem solution (hput : InstalledBankPayloadSpec) (hrepair : InstalledBankRepairSpec)
    (himage : StableBankImageSpec) (hplan : SharedBankWritePlanSpec) : StableBankArmSpec := by
  intro R B b e w P ω s cells initial st
  dsimp only; intro hw hb pc code found occupied rowArg payload dir arena
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let x := payloadUpdate R B b
  let src := row R B
  let y := repair R B b src
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let n := st.pages.length
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let after := cells.update (b,k) v
  let keys := sharedRowKeys after st.pages b
  let C := refreshTournament n keys (st.cache b) i
  have has : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := code
  have yh : PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by simpa only [x.length] using rightCode has
  have rowIndex : pageNumber st.pages q=i := by simp [pageNumber,found,i,q,k]
  have ile : i ≤ n := by change st.pages.idxOf q+1 ≤ st.pages.length; exact List.idxOf_lt_length_of_mem (show q∈st.pages from found)
  have ip : 0 < i := by dsimp [i]; omega
  have ncard : n ≤ cells.support.card := nbound st.live
  have fits : bankFits (sharedBankGuard R B) w n := by
    unfold bankFits
    have le := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show n+1 ≤ cells.support.card+1 by omega)
    have orig := st.capacity; unfold bankFits at orig; omega
  have pp : p<stride := by dsimp [p,stride,sharedBankStride]; omega
  have mp : m<stride := by dsimp [m,stride,sharedBankStride]; omega
  have cp : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have pm : p≠m := by dsimp [p,m]; omega
  have pc' : p≠c := by dsimp [p,c,sharedCacheField]; omega
  have mc : m≠c := by dsimp [m,c,sharedCacheField]; omega
  have eqF (j j' g g' : ℕ) (hg : g<stride) (hg' : g'<stride) :
      F j g=F j' g' ↔ j=j' ∧ g=g' := sameField hg hg'
  have high (j g : ℕ) : 32 ≤ F j g := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  let d := run P ω s x.size
  have h := hput R B b hb P e w ω s cells st.pages (by omega) pc (leftCode has) payload
    (fun key => by rw [dir _ (slot_odd _)]; exact st.directory _ (slot_odd key)) found fits
  dsimp only at h
  change BankPayloadView base B d after ∧ d.mem (F (pageNumber st.pages q) p)=v ∧
    d.mem (F (pageNumber st.pages q) m)=BitVec.ofNat w (bankPageMinimum after b q) ∧
    (∀ a, a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → a≠14 → a≠F (pageNumber st.pages q) p → a≠F (pageNumber st.pages q) m → d.mem a=s.mem a) ∧
    (∀ u ≤ x.size,(run P ω s u).pc=e+u) at h
  rw [rowIndex] at h
  obtain ⟨_,put,min,frame,labels⟩ := h
  have before (j : ℕ) (hj : 0<j) (g : ℕ) (hg : g<stride) : d.mem (F j g)=
      if j=i ∧ g=p then v else if j=i ∧ g=m then BitVec.ofNat w (bankPageMinimum after b q) else initial (F j g) := by
    by_cases hit : j=i ∧ g=p
    · rw [if_pos hit,hit.1,hit.2]; exact put
    · rw [if_neg hit]; by_cases lo : j=i ∧ g=m
      · rw [if_pos lo,lo.1,lo.2]; exact min
      · rw [if_neg lo]
        have big := high j g
        exact (frame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun h => hit ((eqF _ _ _ _ hg pp).mp h)) (fun h => lo ((eqF _ _ _ _ hg mp).mp h))).trans (arena j hj g hg)
  have oldCache (j : ℕ) (hj : 0<j) : d.mem (F j c)=tournamentCacheWord w n (st.cache b) j := by
    rw [before j hj c cp,if_neg (by omega),if_neg (by omega),st.arena j c cp]; exact cacheWord cells st.pages st.cache hb hj
  have srcForm : src=F 0 2 := rfl
  have f2 : 2<stride := by dsimp [stride,sharedBankStride]; omega
  have arg : d.mem src=BitVec.ofNat w i := by
    have big : 32 ≤ src := srcForm ▸ high 0 2
    have diff (g : ℕ) (hg : g<stride) : src≠F i g := by rw [srcForm]; intro h; exact (by omega : ¬(0=i ∧ 2=g)) ((eqF _ _ _ _ f2 hg).mp h)
    exact (frame src (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (diff _ pp) (diff _ mp)).trans rowArg
  have bound : ∀j,0<j → j ≤ n → keys j<2^w := by
    have plan := hplan R B w cells initial st b k v hb (s.mem 6).isLt (by omega)
    obtain ⟨_,_,_,_,_,limit,_⟩ := plan
    have hit : directorySlot k∈st.pages := found
    have occ : bankPageOccupied B (cells.update (b,k) v) (directorySlot k)=true := occupied
    have pageEq : afterBankPages B cells st.pages b k v=st.pages := by simp [afterBankPages,hit,occ]
    rw [pageEq] at limit; exact fun j p l => (limit b hb j p l).1
  have newKey (j : ℕ) (hj : 0<j) (le : j ≤ n) : d.mem (F j m)=BitVec.ofNat w (keys j) := by
    have changeWord := himage.1 w B b k cells st.pages st.cache v (st.cache b) hb st.live found j m mp
    have word := keyWord after st.pages (Function.update st.cache b (st.cache b)) hb hj le
    change sharedLaneWord B st.pages after (Function.update st.cache b (st.cache b)) j m=BitVec.ofNat w (keys j) at word
    rw [←word,changeWord,before j hj m mp,st.arena j m mp]
    change _ = if j=i ∧ m=p then _ else if j=i ∧ m=m then _ else if 0<j ∧ m=c then _ else _
    rw [if_neg (by omega : ¬(0<j ∧ m=c))]
  have r := hrepair R B b src hb P (e+x.size) w ω d n i keys (st.cache b) hw ile fits (labels _ le_rfl) arg yh
    (fun j hj le => ⟨bound j hj le,(st.bounded b hb j hj le).2,newKey j hj le⟩) oldCache
  let z := y.size-29+29*(tournamentPath i).length+2
  let d' := run P ω d z
  change d'.pc=e+x.size+y.size ∧
    (∀ j, 0<j → d'.mem (F j c)=tournamentCacheWord w n C j) ∧
    (∀ a, a∉installedRepairTemps → (∀ j∈tournamentPath i,a≠F j c) → d'.mem a=d.mem a) ∧
    (∀ u<z,e+x.size ≤ (run P ω d u).pc ∧ (run P ω d u).pc<e+x.size+y.size) at r
  obtain ⟨exitPC,cacheOut,repairFrame,safe⟩ := r
  have totals : (x.seq y).size=x.size+y.size := rfl
  refine ⟨x.size+z,?_,?_,?_,?_,?_⟩
  · change x.size+z ≤ (x.seq y).size+29*(tournamentPath i).length+2; rw [totals]; dsimp [z]; omega
  · rw [forward]; change d'.pc=e+(x.seq y).size; rw [totals,←Nat.add_assoc]; exact exitPC
  · intro j hj g hg; rw [forward]; change d'.mem (F j g)=stableBankField B b k st.pages after v C j g (initial (F j g))
    by_cases gC : g=c
    · subst g
      have nP : ¬(j=i ∧ c=p) := by omega
      have nM : ¬(j=i ∧ c=m) := by omega
      change d'.mem (F j c)=if j=i ∧ c=p then _ else if j=i ∧ c=m then _ else if 0<j ∧ c=c then _ else _
      rw [if_neg nP,if_neg nM,if_pos ⟨hj,rfl⟩]; exact cacheOut j hj
    · have off (l : ℕ) (_ : l∈tournamentPath i) : F j g≠F l c := fun eq => gC ((eqF _ _ _ _ hg cp).mp eq).2
      have noReg : F j g∉installedRepairTemps := by
        have big := high j g; simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
      rw [repairFrame _ noReg off,before j hj g hg]
      change _=if j=i ∧ g=p then _ else if j=i ∧ g=m then _ else if 0<j ∧ g=c then _ else _
      rw [if_neg (by omega : ¬(0<j ∧ g=c))]
  · intro a ha np nm off; rw [forward]
    have regs : a≠0 ∧ a≠2 ∧ a≠4 ∧ a≠8 ∧ a≠12 ∧ a≠14 := by
      simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton] at ha; omega
    exact (repairFrame a ha off).trans (frame a regs.1 regs.2.1 regs.2.2.1 regs.2.2.2.1 regs.2.2.2.2.1 regs.2.2.2.2.2 np nm)
  · intro u hu
    by_cases h : u<x.size
    · rw [labels u (by omega)]; change _ ∧ _<e+(x.seq y).size; rw [totals]; omega
    · let j := u-x.size
      have uj : u=x.size+j := by dsimp [j]; omega
      have lim : j<z := by omega
      have info := safe j lim; rw [uj,forward]
      change e ≤ (run P ω d j).pc ∧ (run P ω d j).pc<e+(x.seq y).size
      rw [totals,←Nat.add_assoc]; exact ⟨(Nat.le_add_right e x.size).trans info.1,info.2⟩
