-- Prove2me | solution 1 for DynBrooks.verify_fresh_page_bank_insert
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:27:30.140455+00:00
-- url     : https://prove2.me/submissions/c737b2ab-7c8a-4794-b93b-454b511290a6

import Theorems.hex_89.hex_49.Thm_DynBrooks_native_bank_word_actions
import Theorems.hex_11.hex_c3.Thm_DynBrooks_installed_fresh_bank_page
import Theorems.hex_c1.hex_b1.Thm_DynBrooks_fresh_bank_layout
import Theorems.hex_0e.hex_6e.Thm_DynBrooks_installed_bank_page_image
import Theorems.hex_71.hex_17.Thm_DynBrooks_verify_fresh_bank_insert_arm
import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation
import Definitions.hex_b7.hex_94.Def_DynBrooks_SuccessfulInsertCase
import Definitions.hex_a1.hex_23.Def_DynBrooks_FreshBankArm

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

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem chunkSize (R B : ℕ) (g : Bool) (b done : ℕ) :
    (chunk R B g b done).size=(chunk R B g b 0).size := rfl

private theorem codeBound (R B : ℕ) (g : Bool) (b e done : ℕ) (hb : b<B) :
    (code R B g b e done).length ≤ span R B := by
  have upper : max (chunk R B true b 0).size (chunk R B false b 0).size ≤ span R B :=
    Finset.le_sup (f:=fun a => max (chunk R B true a 0).size (chunk R B false a 0).size) (Finset.mem_range.mpr hb)
  rw [code,(chunk R B g b done).length,chunkSize]
  cases g
  · exact (le_max_right _ _).trans upper
  · exact (le_max_left _ _).trans upper

private theorem path_bound (h i : ℕ) (hi : i < 2^h) : (tournamentPath i).length ≤ h := by
  induction h generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [tournamentPath]
  | succ h ih =>
    by_cases hz : i = 0
    · simp [hz,tournamentPath]
    · have hq : i/2 < 2^h := by rw [pow_succ] at hi; omega
      rw [tournamentPath, dif_neg hz,List.length_cons]
      exact Nat.succ_le_succ (ih _ hq)

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem codeLength (R B b e done : ℕ) :
    (code R B true b e done).length=(PhysicalBankChanges.guard R B).size+(identify R B).size+
      (counterUpdate R b true).size+4+(existingArm R B b).size+1+(newArm R B b).size+5 := by
  rw [code,(chunk R B true b done).length]
  change ((PhysicalBankChanges.guard R B).size+((identify R B).size+((counterUpdate R b true).size+
    ((3+(2+(existingArm R B b).size+(newArm R B b).size))+0))))+5=_
  omega

private theorem finishImage {R B b w} (hw : 0<w) (hb : b<B) (hplan : SharedBankWritePlanSpec)
    (s pre : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (prepared : InsertPrepared R B b s pre cells st) (mid final : ℕ → BitVec w) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let n := st.pages.length+1
    let L := st.pages++[q]
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let after := cells.update (b,k) (s.mem 10)
    let cache := afterBankCache B cells st.pages st.cache b k (s.mem 10)
    q∉st.pages → bankPageOccupied B after q=true → bankFits (sharedBankGuard R B) w after.support.card →
    mid 30=BitVec.ofNat w n →
    (∀ a, a%2=1 → (mid a).toNat=2*sharedBankStride B*pageNumber L a) →
    (∀ j, 0<j → ∀ f, f<sharedBankStride B → mid (F j f)=sharedLaneWord B L after cache j f) →
    (∀ a, 28≤a → a%2=0 → a≠30 → a≠row R B → (∀j,0<j → ∀f,f<sharedBankStride B → a≠F j f) → mid a=pre.mem a) →
    final (row R B)=0 → final (bucket R B)=0 → final (last R B)=0 → final (parent R B)=0 →
    (∀a,a≠row R B → a≠bucket R B → a≠last R B → a≠parent R B → final a=mid a) →
    Nonempty (SharedBankStorage R B w after final) ∧ ∀a<R,final (packedCoreReg a)=s.mem (packedCoreReg a) := by
  dsimp only; intro fresh occupied cap pageWord dir rows fr zR zQ zL zP fin
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let n := st.pages.length+1
  let L := st.pages++[q]
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let after := cells.update (b,k) (s.mem 10)
  let cache := afterBankCache B cells st.pages st.cache b k (s.mem 10)
  let r := row R B
  let t := bucket R B
  let l := last R B
  let u := parent R B
  obtain ⟨_,_,_,_,total,_,counts,_,_,_,prepFrame⟩ := prepared
  have H (j f : ℕ) : 2*base≤F j f := by dsimp [F,packedPageField]; omega
  have G : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have rl : 2*base ≤ r := H 0 2
  have tl : 2*base ≤ t := H 0 3
  have ll : 2*base ≤ l := H 0 (4*B)
  have ul : 2*base ≤ u := H 0 (4*B+1)
  have regular (a : ℕ) (hi : a<2*base) : final a=mid a :=
    fin a (by change a≠r; omega) (by change a≠t; omega) (by change a≠l; omega) (by change a≠u; omega)
  have kept (a : ℕ) (low : 28≤a) (ev : a%2=0) (nt : a≠30) (up : a<2*base) : final a=pre.mem a :=
    (regular a up).trans (fr a low ev nt (by change a≠r; omega) (fun j _ f _ => by change a≠F j f; have := H j f; omega))
  have even (j f : ℕ) : F j f%2=0 := by simp [F,packedPageField]
  have directory (a : ℕ) (h : a%2=1) : (final a).toNat=2*stride*pageNumber L a := by
    have nd (g : ℕ) : a≠F 0 g := by have := even 0 g; omega
    rw [fin a (nd 2) (nd 3) (nd (4*B)) (nd (4*B+1))]; exact dir a h
  have sfields : 2<stride ∧ 3<stride ∧ 4*B<stride ∧ 4*B+1<stride := by dsimp [stride,sharedBankStride]; omega
  have cBounds (a : ℕ) (h : a<B) : 32 ≤ packedCountReg R a ∧ packedCountReg R a<2*base := by
    dsimp [packedCountReg,packedCoreReg,base,sharedBankBase]; omega
  have words (j f : ℕ) (hf : f<stride) : final (F j f)=sharedLaneWord B L after cache j f := by
    by_cases zero : j=0
    · subst j
      have empty : sharedLaneWord B L after cache 0 f=0 := by simp [sharedLaneWord]
      rw [empty]
      by_cases fr' : f=2
      · subst f; exact zR
      by_cases ft : f=3
      · subst f; exact zQ
      by_cases fl : f=4*B
      · subst f; exact zL
      by_cases fp : f=4*B+1
      · subst f; exact zP
      have off (g : ℕ) (hg : g<stride) (h : f≠g) : F 0 f≠F 0 g := fun eq => h ((sameField hf hg).mp eq).2
      have later (a : ℕ) (pos : 0<a) (g : ℕ) (hg : g<stride) : F 0 f≠F a g :=
        fun eq => by have := ((sameField hf hg).mp eq).1; omega
      have ge := H 0 f
      have midOld := fr (F 0 f) (by omega) (even 0 f) (by omega) (off 2 sfields.1 fr') later
      have orig : pre.mem (F 0 f)=s.mem (F 0 f) := by
        apply prepFrame; change F 0 f∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
        have ar : F 0 f≠r := off _ sfields.1 fr'
        have at' : F 0 f≠t := off _ sfields.2.1 ft
        have cb := cBounds b hb
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      rw [fin _ (off _ sfields.1 fr') (off _ sfields.2.1 ft) (off _ sfields.2.2.1 fl) (off _ sfields.2.2.2 fp),
        midOld,orig,st.arena 0 f hf]; simp [sharedLaneWord]
    · have off (g : ℕ) (hg : g<stride) : F j f≠F 0 g := fun eq => zero ((sameField hf hg).mp eq).1
      rw [fin _ (off _ sfields.1) (off _ sfields.2.1) (off _ sfields.2.2.1) (off _ sfields.2.2.2)]
      exact rows j (by omega) f hf
  have plan := (hplan R B w cells s.mem st b k (s.mem 10) hb (s.mem 6).isLt hw).2.2.2.2.2.2
  have eq : afterBankPages B cells st.pages b k (s.mem 10)=L := by
    change (if q∈st.pages then _ else if bankPageOccupied B after q then _ else _)=L
    rw [if_neg fresh,if_pos occupied]
  rw [eq] at plan
  have len : L.length=n := by simp [L,n]
  obtain ⟨st',_,_⟩ := plan final cap ((kept 28 (by decide) (by decide) (by decide) (by omega)).trans total)
    (by rw [regular 30 (by omega),len]; exact pageWord)
    (fun a ha => (kept _ (by have := (cBounds a ha).1; omega) (by simp [packedCountReg,packedCoreReg])
      (by have := (cBounds a ha).1; omega) (cBounds a ha).2).trans (counts a ha)) directory words
  refine ⟨⟨st'⟩,?_⟩
  intro a ha
  have cb := cBounds b hb
  have h : 32 ≤ packedCoreReg a ∧ packedCoreReg a<packedCountReg R b := by dsimp [packedCoreReg,packedCountReg]; omega
  apply (kept _ (by omega) (by simp [packedCoreReg]) (by omega) (by omega)).trans
  apply prepFrame
  change packedCoreReg a∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
  simp only [Finset.mem_insert,Finset.mem_singleton]; omega
private theorem ticks {R B b e done : ℕ} (hb : b<B) (t0 t1 i M : ℕ) (hi : i ≤ M)
    (time0 : t0 ≤ (PhysicalBankChanges.guard R B).size+(identify R B).size+(counterUpdate R b true).size+4)
    (time1 : t1 ≤ (newArm R B b).size+B*(29*(tournamentPath i).length+2)) :
    ((t0+t1+5:ℕ):ℝ) ≤ timeFactor R B*((Nat.clog 2 (M+2):ℝ)+1) := by
  let L := Nat.clog 2 (M+2)
  have room := Nat.le_pow_clog (b:=2) (by decide) (M+2)
  have path : (tournamentPath i).length ≤ L := path_bound L i (by dsimp [L]; omega)
  have prog := codeBound R B true b e done hb
  rw [codeLength] at prog
  let H := 10*(B+1)*(span R B+1)
  have hspan : 9 ≤ span R B := by omega
  have hc : 10*(span R B+1)+2*B ≤ H := by dsimp [H]; nlinarith only [hspan]
  have hl : 29*B ≤ H := by dsimp [H]; nlinarith only [Nat.mul_le_mul_left B hspan]
  have extra := Nat.mul_le_mul_left B (Nat.mul_le_mul_left 29 path)
  have bump := Nat.mul_le_mul_right L hl
  have p : B*(29*(tournamentPath i).length+2)=B*(29*(tournamentPath i).length)+2*B := by ring
  have p' : B*(29*L)=(29*B)*L := by ring
  rw [p] at time1
  rw [p'] at extra
  have cost : t0+t1+5 ≤ H*(L+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  change ((t0+t1+5:ℕ):ℝ) ≤ (H:ℝ)*((L:ℝ)+1)
  exact_mod_cast cost

private theorem closeFresh (hentry : InstalledInsertEntrySpec) (harm : FreshBankArmSpec)
    (hmeta : InstalledBankMetadataSpec) (hplan : SharedBankWritePlanSpec) (R B : ℕ) : SuccessfulInsertCase R B false := by
  intro b hb P e done w ω s cells st
  dsimp only; intro hw pc codeAt old value cap chosen
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let n := st.pages.length+1
  let after := cells.update (b,k) v
  let E := newEntry R B b e
  let J := insertJoin R B b e
  let X := newArm R B b
  let S := (code R B true b e done).length
  have missing : q∉st.pages := of_decide_eq_false chosen
  have plan := hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)
  have occupied : bankPageOccupied B after q=true := by
    apply plan.2.2.1.mpr
    have nz : (cells.update (b,k) v) (b,k)≠0 := by simpa only [Finsupp.update_apply,if_pos rfl,if_true] using value
    exact Finset.mem_image.mpr ⟨(b,k),Finsupp.mem_support_iff.mpr nz,rfl⟩
  have size : after.support.card=cells.support.card+1 := by
    have h := plan.1
    change after.support.card=(if cells (b,k)=0 then if v=0 then _ else _ else _) at h
    rwa [if_pos old,if_neg value] at h
  have pageLe : n ≤ after.support.card := by have := nbound st.live; dsimp [n]; omega
  have small : bankFits (sharedBankGuard R B) w n := by
    have m := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show n+1≤after.support.card+1 by omega)
    change bankFits (sharedBankGuard R B) w after.support.card at cap
    dsimp [bankFits] at cap ⊢; omega
  have first := hentry R B b e done w P ω s cells st hw hb pc codeAt old value cap
  obtain ⟨_,_,armAt,finishAt,t0,time0,zeroPC,prepared,early⟩ := first
  let pre := run P ω s t0
  have beginPC : pre.pc=E := by
    change pre.pc=(if q∈st.pages then existingEntry R B b e else E) at zeroPC
    rwa [if_neg missing] at zeroPC
  obtain ⟨t1,time1,armPC,count,dir,fields,frame,during⟩ := harm R B b E w P ω s pre cells st
    hw hb missing occupied small prepared beginPC armAt
  let post := run P ω pre t1
  have postPC : post.pc=J := armPC
  obtain ⟨donePC,rowZero,bucketZero,lastZero,parentZero,clearFrame,late⟩ := hmeta.2.2 R B J done w P ω post postPC finishAt
  let final := run P ω post 5
  have finalRun : run P ω s (t0+t1+5)=final := by rw [forward,forward]
  have image := finishImage (by omega) hb hplan s pre cells st prepared post.mem final.mem missing occupied cap
    count dir fields frame rowZero bucketZero lastZero parentZero clearFrame
  have digits : e+S=J+5 := by dsimp [S,J]; rw [codeLength]; unfold insertJoin newEntry existingEntry; omega
  have Eold : existingEntry R B b e ≤ E := by dsimp [E,newEntry]; omega
  have e0 : e ≤ E := by dsimp [E,newEntry,existingEntry]; omega
  have ex : E+X.size = J := rfl
  refine ⟨t0+t1+5,by omega,?_,?_,?_,?_,?_⟩
  · rw [finalRun]; exact donePC
  · rw [finalRun]; exact image.1
  · rw [finalRun]; exact image.2
  · intro j hj
    change e ≤ (run P ω s j).pc ∧ (run P ω s j).pc<e+S
    by_cases h0 : j<t0
    · obtain ⟨lo,up⟩ := early j h0; exact ⟨lo,by omega⟩
    · let j1 := j-t0
      have eq1 : j=t0+j1 := by dsimp [j1]; omega
      rw [eq1,forward]; change e ≤ (run P ω pre j1).pc ∧ (run P ω pre j1).pc<e+S
      by_cases h1 : j1<t1
      · obtain ⟨lo,up⟩ := during j1 h1
        change (run P ω pre j1).pc<E+X.size at up; exact ⟨e0.trans lo,by omega⟩
      · let j2 := j1-t1
        have eq2 : j1=t1+j2 := by dsimp [j2]; omega
        have lastTicks : j2<5 := by omega
        rw [eq2,forward]; change e ≤ (run P ω post j2).pc ∧ (run P ω post j2).pc<e+S
        rw [late j2 lastTicks]; omega
  · exact ticks (e:=e) (done:=done) hb t0 t1 n _ (pageLe.trans (le_max_right _ _)) time0 time1

theorem solution (hentry : InstalledInsertEntrySpec) (hpayload : InstalledBankPayloadSpec)
    (hrepair : InstalledBankRepairAllSpec) (hmeta : InstalledBankMetadataSpec)
    (hplan : SharedBankWritePlanSpec) (_hopen : PackedPageAllocationSpec) (R B : ℕ) :
    SuccessfulInsertCase R B false := by
  have layout := fresh_bank_layout
  have opening := installed_fresh_bank_page native_bank_word_actions
  have image := installed_bank_page_image opening layout
  have arm := verify_fresh_bank_insert_arm image hpayload hrepair layout hplan
  exact closeFresh hentry arm hmeta hplan R B
