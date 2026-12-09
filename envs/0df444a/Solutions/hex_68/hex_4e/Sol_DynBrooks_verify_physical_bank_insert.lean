-- Prove2me | solution 1 for DynBrooks.verify_physical_bank_insert
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:12:48.879028+00:00
-- url     : https://prove2.me/submissions/638b2494-1d5a-4c3a-a277-c85d99abf54b

import Definitions.hex_7d.hex_f7.Def_DynBrooks_InstalledBankBranches
import Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard
import Definitions.hex_d6.hex_53.Def_DynBrooks_InstalledBankMetadata
import Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload
import Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair
import Definitions.hex_de.hex_3d.Def_DynBrooks_InstalledBankRepairAll
import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation
import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges
import Definitions.hex_a2.hex_ea.Def_DynBrooks_PhysicalBankSuccess
import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan
import Definitions.hex_7c.hex_fe.Def_DynBrooks_StableBankArm
import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage

namespace DynBrooks.PhysicalBankChanges

/-- The two concrete arms and their entry labels in the original emitted insert. -/
def existingArm (R B b : ℕ) := (payloadUpdate R B b).seq (repair R B b (row R B))
def newArm (R B b : ℕ) := RelocatableBankBlock.chain [allocate R B,payloadUpdate R B b,repairAll R B (row R B)]
def existingEntry (R B b e : ℕ) := e+(guard R B).size+(identify R B).size+(counterUpdate R b true).size+4
def newEntry (R B b e : ℕ) := existingEntry R B b e+(existingArm R B b).size+1
def insertJoin (R B b e : ℕ) := newEntry R B b e+(newArm R B b).size

/-- All state at either real insertion arm, including the updated global and
per-bank counts. The source bank state at entry is only disturbed in the
explicit working cells, two counts, and two transient sentinel fields. -/
def InsertPrepared {w} (R B b : ℕ) (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w)
    (st : SharedBankStorage R B w cells s.mem) : Prop :=
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let after := cells.update (b,k) (s.mem 10)
  let A := packedPageField (sharedBankBase R B) (sharedBankStride B)
  d.mem 6=s.mem 6 ∧ d.mem 10=s.mem 10 ∧
  d.mem (row R B)=BitVec.ofNat w (pageNumber st.pages q) ∧ (d.mem (bucket R B)).toNat=q ∧
  d.mem 28=BitVec.ofNat w after.support.card ∧ d.mem 30=s.mem 30 ∧
  (∀ a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation after a)) ∧
  BankPayloadView (sharedBankBase R B) B d cells ∧
  (∀ a,a%2=1 → d.mem a=s.mem a) ∧ (∀ j,0<j → ∀ g,g<sharedBankStride B → d.mem (A j g)=s.mem (A j g)) ∧
  ∀ a,a∉({0,2,4,8,12,14,18,28,packedCountReg R b,row R B,bucket R B}:Finset ℕ) → d.mem a=s.mem a

/-- Physical insertion success entry and machine-checked placements for
both alternatives, the skip jump and the final sentinel cleanup. -/
def InstalledInsertEntrySpec : Prop :=
  ∀ (R B b e done w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let v := s.mem 10
    2 ≤ w → b<B → s.pc=e → PackedCodeAt P e (code R B true b e done) → cells (b,k)=0 → v≠0 →
    bankFits (sharedBankGuard R B) w (cells.update (b,k) v).support.card →
    PackedCodeAt P (existingEntry R B b e) ((existingArm R B b).emit (existingEntry R B b e)) ∧
    P[existingEntry R B b e+(existingArm R B b).size]?=some (.jmp (insertJoin R B b e)) ∧
    PackedCodeAt P (newEntry R B b e) ((newArm R B b).emit (newEntry R B b e)) ∧
    PackedCodeAt P (insertJoin R B b e) ((finish R B done).emit (insertJoin R B b e)) ∧
    ∃ t : ℕ, t ≤ (guard R B).size+(identify R B).size+(counterUpdate R b true).size+4 ∧
      let d := run P ω s t
      d.pc=(if q∈st.pages then existingEntry R B b e else newEntry R B b e) ∧
      InsertPrepared R B b s d cells st ∧
      ∀ u<t,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<existingEntry R B b e

end DynBrooks.PhysicalBankChanges

namespace DynBrooks.PhysicalBankChanges

/-- The complete success theorem for the actual insertion program restricted
only by whether the current directory already has its target bucket. -/
def SuccessfulInsertCase (R B : ℕ) (present : Bool) : Prop :=
  ∀ b<B, ∀ (P : Program) (e done w : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let v := s.mem 10
    let after := cells.update (b,k) v
    let m := max cells.support.card after.support.card
    1<w → s.pc=e → PackedCodeAt P e (code R B true b e done) → cells (b,k)=0 → v≠0 →
    bankFits (sharedBankGuard R B) w after.support.card → decide (directorySlot k∈st.pages)=present →
    ∃ t : ℕ, 0<t ∧ (run P ω s t).pc=done ∧ Nonempty (SharedBankStorage R B w after (run P ω s t).mem) ∧
      (∀ a<R,(run P ω s t).mem (packedCoreReg a)=s.mem (packedCoreReg a)) ∧
      (∀ u<t,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(code R B true b e done).length) ∧
      (t : ℝ) ≤ timeFactor R B*((Nat.clog 2 (m+2) : ℝ)+1)

end DynBrooks.PhysicalBankChanges

namespace DynBrooks

/-- Literal loads and straight-line native memory actions shared by allocation,
last-cache cleanup and swap-delete. A literal names a nonzero register because
the native binary-literal routine also reserves register zero. -/
inductive BankWordAction where
  | literal (dst val : ℕ)
  | one (dst : ℕ)
  | copy (dst src : ℕ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | mul (dst left right : ℕ)
  | load (dst ptr : ℕ)
  | store (ptr src : ℕ)
  deriving DecidableEq

namespace BankWordAction

def valid : BankWordAction → Prop
  | .literal d _ => d≠0
  | _ => True

def emit : BankWordAction → Program
  | .literal d n => packedLiteral d n
  | .one d => [.one d]
  | .copy d r => [PhysicalBankChanges.wordCopy d r]
  | .add d x y => [.add d x y]
  | .sub d x y => [.sub d x y]
  | .mul d x y => [.mul d x y]
  | .load d p => [.load d p]
  | .store p s => [.store p s]

def applyMem {w} (op : BankWordAction) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match op with
  | .literal d n => Function.update (Function.update m 0 1) d (BitVec.ofNat w n)
  | .one d => Function.update m d 1
  | .copy d r => Function.update m d (m r)
  | .add d x y => Function.update m d (m x+m y)
  | .sub d x y => Function.update m d (m x-m y)
  | .mul d x y => Function.update m d (m x*m y)
  | .load d p => Function.update m d (m (m p).toNat)
  | .store p s => Function.update m (m p).toNat (m s)

def code (ops : List BankWordAction) : Program := ops.flatMap emit

def execute {w} (ops : List BankWordAction) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  ops.foldl (fun m op => op.applyMem m) m

end BankWordAction

/-- An entire action list is its concrete word-memory function at the last
tick, including dynamic indirect stores and every literal's scratch word.
The PC advances exactly once per real instruction in every initial segment. -/
def NativeWordActionsSpec : Prop :=
  ∀ (ops : List BankWordAction), (∀op∈ops, op.valid) → ∀ (P : Program) (e w : ℕ)
    (ω : ℕ → BitVec w) (s : Config w), s.pc=e → PackedCodeAt P e (BankWordAction.code ops) →
    (run P ω s (BankWordAction.code ops).length).mem=BankWordAction.execute ops s.mem ∧
    ∀u ≤ (BankWordAction.code ops).length,(run P ω s u).pc=e+u

end DynBrooks

namespace DynBrooks

/-- On a prepared fresh bucket the emitted allocation writes the page count,
its one odd directory entry, the new physical header, the recorded row, and
the largest unsigned local minimum in each bank. Every other data word is
preserved, so payloads and physical caches in the new row keep their zero
initialization. -/
def InstalledNewPageSpec : Prop :=
  ∀ (R B e w n : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let r := PhysicalBankChanges.row R B
    let bucket := PhysicalBankChanges.bucket R B
    let q := (s.mem bucket).toNat
    let x := PhysicalBankChanges.allocate R B
    0<B → s.pc=e → PackedCodeAt P e (x.emit e) → s.mem 30=BitVec.ofNat w n →
    q%2=1 → bankFits (sharedBankGuard R B) w (n+1) →
    let d := run P ω s x.size
    d.mem 30=BitVec.ofNat w (n+1) ∧ d.mem r=BitVec.ofNat w (n+1) ∧
    (d.mem q).toNat=2*sharedBankStride B*(n+1) ∧ d.mem (F (n+1) (4*B))=s.mem bucket ∧
    (∀b<B, d.mem (F (n+1) (4*b+2))= ~~~(0 : BitVec w)) ∧
    (∀a, a∉({0,2,4,12,14,18,30,r,q,F (n+1) (4*B)} : Finset ℕ) →
      (∀b<B,a≠F (n+1) (4*b+2)) → d.mem a=s.mem a) ∧
    ∀u ≤ x.size,(run P ω s u).pc=e+u

end DynBrooks

namespace DynBrooks

/-- An empty subtree in the newly active leaf has a physically zero cache
word. Normalize its logical cache to the largest key until its first repair. -/
def freshLeafCache (w n : ℕ) (cache : ℕ → ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  Function.update (cache b) (n+1) (2^w-1)

def allocatedBankField {w} (B q n j f : ℕ) (initial : BitVec w) : BitVec w :=
  if j=n+1 ∧ f=4*B then BitVec.ofNat w q else
  if j=n+1 ∧ f<4*B ∧ f%4=2 then ~~~(0 : BitVec w) else initial

/-- The three physical stages of fresh insertion have the right common-row
image. Allocation creates an empty extra row with normalized zero caches.
The update writes two raw fields of the extra row. Repairing the new leaf and
its ancestors in every bank is exactly the planned append-cache update. -/
def FreshBankLayoutSpec : Prop :=
  (∀ (w B b k : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w), b<B → LiveDirectoryPages cells pages → directorySlot k∉pages →
    let q := directorySlot k
    let n := pages.length
    let L := pages++[q]
    let old := freshLeafCache w n cache
    let after := cells.update (b,k) v
    (∀j f, f<sharedBankStride B → sharedLaneWord B L cells old j f=
      allocatedBankField B q n j f (sharedLaneWord B pages cells cache j f)) ∧
    (∀j f, f<sharedBankStride B → sharedLaneWord B L after old j f=
      if j=n+1 ∧ f=4*b+k%2 then v else if j=n+1 ∧ f=4*b+2 then BitVec.ofNat w (bankPageMinimum after b q)
      else sharedLaneWord B L cells old j f) ∧
    (bankPageOccupied B after q=true → ∀a,
      refreshTournament (n+1) (sharedRowKeys after L a) (old a) (n+1)=afterBankCache B cells pages cache b k v a)) ∧
  ∀ (w B : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (old newCache : ℕ → ℕ → ℕ)
    (j f : ℕ), f<sharedBankStride B →
    sharedLaneWord B L cells newCache j f=
      if 0<j ∧ 4*B<f then tournamentCacheWord w L.length (newCache (f-(4*B+1))) j
      else sharedLaneWord B L cells old j f

end DynBrooks

namespace DynBrooks.PhysicalBankChanges

/-- State at the end of real fresh-row allocation. All odd directory entries
and all real rows have their complete exact updated interpretation, including
the empty payloads of the newly assigned bucket. Only finite working cells,
the new page count, row number, odd pointer, header, and local minima changed. -/
def InstalledBankPageImageSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s pre : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let n := st.pages.length
    let L := st.pages++[q]
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let x := allocate R B
    b<B → q∉st.pages → bankFits (sharedBankGuard R B) w (n+1) →
    InsertPrepared R B b s pre cells st → pre.pc=e → PackedCodeAt P e (x.emit e) →
    let d := run P ω pre x.size
    d.mem 6=s.mem 6 ∧ d.mem 10=s.mem 10 ∧ d.mem (row R B)=BitVec.ofNat w (n+1) ∧
    d.mem 30=BitVec.ofNat w (n+1) ∧
    (∀ a, a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a) ∧
    (∀ j, 0<j → ∀ f, f<sharedBankStride B → d.mem (F j f)=sharedLaneWord B L cells (freshLeafCache w n st.cache) j f) ∧
    BankPayloadView (sharedBankBase R B) B d cells ∧
    (∀a,a∉({0,2,4,12,14,18,30,row R B,q,F (n+1) (4*B)}:Finset ℕ) →
      (∀t<B,a≠F (n+1) (4*t+2)) → d.mem a=pre.mem a) ∧
    ∀u≤x.size,(run P ω pre u).pc=e+u

end DynBrooks.PhysicalBankChanges

namespace DynBrooks.PhysicalBankChanges

/-- The complete installed new-bucket arm, from allocation through the final
cache repair, establishes every non-sentinel row, odd directory word and
page count of the planned updated representation. Its frame covers protected
registers and untouched sentinel lanes. -/
def FreshBankArmSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s pre : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let n := st.pages.length+1
    let L := st.pages++[q]
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let newCells := cells.update (b,k) (s.mem 10)
    let newCache := afterBankCache B cells st.pages st.cache b k (s.mem 10)
    let x := newArm R B b
    2≤w → b<B → q∉st.pages → bankPageOccupied B newCells q=true → bankFits (sharedBankGuard R B) w n →
    InsertPrepared R B b s pre cells st → pre.pc=e → PackedCodeAt P e (x.emit e) →
    ∃ t : ℕ, t≤x.size+B*(29*(tournamentPath n).length+2) ∧
      let d := run P ω pre t
      d.pc=e+x.size ∧ d.mem 30=BitVec.ofNat w n ∧
      (∀ a, a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a) ∧
      (∀ j, 0<j → ∀ f, f<sharedBankStride B → d.mem (F j f)=sharedLaneWord B L newCells newCache j f) ∧
      (∀ a, 28≤a → a%2=0 → a≠30 → a≠row R B → (∀j,0<j → ∀f,f<sharedBankStride B → a≠F j f) →
        d.mem a=pre.mem a) ∧
      ∀u<t,e≤(run P ω pre u).pc ∧ (run P ω pre u).pc<e+x.size

end DynBrooks.PhysicalBankChanges

namespace BankInsertProof.Accounting

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def silent : Instr → Bool
  | .read .. | .write .. | .coin .. => false
  | _ => true

private def Quiet (x : RelocatableBankBlock) : Prop := ∀ e, (x.emit e).all silent=true

private theorem quietSimple (X : Program) (h : X.all silent=true) : Quiet (RelocatableBankBlock.simple X) := fun _ => h

private theorem quietSequence {x y : RelocatableBankBlock} (a : Quiet x) (b : Quiet y) : Quiet (x.seq y) := by
  intro e; simp only [RelocatableBankBlock.seq,List.all_append,a e,b (e+x.size),Bool.and_self]

private theorem quietChain (xs : List RelocatableBankBlock) (h : ∀ x∈xs, Quiet x) : Quiet (RelocatableBankBlock.chain xs) := by
  induction xs with
  | nil => exact quietSimple [] rfl
  | cons x xs ih => exact quietSequence (h _ (by simp)) (ih (by intro a ha; exact h _ (by simp [ha])))

private theorem quietNegative (r : ℕ) {yes no : RelocatableBankBlock} (a : Quiet yes) (b : Quiet no) : Quiet (RelocatableBankBlock.neg r yes no) := by
  intro e; simp [RelocatableBankBlock.neg,silent,a _,b _]

private theorem quietZero (r : ℕ) {yes no : RelocatableBankBlock} (a : Quiet yes) (b : Quiet no) : Quiet (RelocatableBankBlock.zero r yes no) :=
  quietSequence (quietSimple _ rfl) (quietNegative _ a b)

private theorem quietAll (B : ℕ) (f : ℕ → RelocatableBankBlock) (h : ∀ b, Quiet (f b)) : Quiet (RelocatableBankBlock.allBanks B f) := by
  apply quietChain; intro x hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; exact h b

private theorem digitsSilent (r n : ℕ) : (packedLiteralDigits r n).all silent=true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]; split
    · rfl
    · rw [List.all_append,ih (n/2) (by omega)]
      split <;> rfl

private theorem quietLiteral (r n : ℕ) : Quiet (RelocatableBankBlock.literal r n) := by
  apply quietSimple
  simp [packedLiteral,silent,digitsSilent]

private theorem quietRepairLoop : Quiet RelocatableBankBlock.repairLoop := fun _ => rfl
private theorem scanSilent (B : ℕ) : (bankPageScanBlock B).all silent=true := by
  have loop (n : ℕ) : (bankPageScanRows n).all silent=true := by
    induction n with | zero => rfl | succ n ih => simp only [bankPageScanRows,List.all_append,ih]; rfl
  simp only [bankPageScanBlock,List.all_append,loop]; rfl
private theorem moveSilent (m : ℕ) : (relocatePageBlock m).all silent=true := by
  induction m with | zero => rfl | succ n ih => simp only [relocatePageBlock,List.all_append,ih]; rfl

private theorem guardQuiet (R B : ℕ) : Quiet (PhysicalBankChanges.guard R B) := by
  unfold PhysicalBankChanges.guard; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietNegative 4 (quietSimple _ rfl) (quietSimple _ rfl), by simp⟩

private theorem idQuiet (R B : ℕ) : Quiet (identify R B) := by
  unfold identify; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, by simp⟩

private theorem counterQuiet (R b : ℕ) (d : Bool) : Quiet (counterUpdate R b d) := by cases d <;> exact quietSimple _ rfl

private theorem payloadQuiet (R B b : ℕ) : Quiet (payloadUpdate R B b) := by
  unfold payloadUpdate; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietSimple _ rfl, by simp⟩

private theorem repairQuiet (R B b row : ℕ) : Quiet (repair R B b row) := by
  unfold repair; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietLiteral _ _, quietLiteral _ _, quietLiteral _ _, quietSimple _ rfl, quietRepairLoop, by simp⟩

private theorem allRepairQuiet (R B row : ℕ) : Quiet (repairAll R B row) := quietAll _ _ (fun b => repairQuiet R B b row)

private theorem allocQuiet (R B : ℕ) : Quiet (allocate R B) := by
  unfold allocate; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietAll _ _ (fun _ => quietSimple _ rfl), by simp⟩

private theorem clearQuiet (R B : ℕ) : Quiet (clearLastCaches R B) := by
  unfold clearLastCaches; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietAll _ _ (fun _ => quietSimple _ rfl), by simp⟩

private theorem compactQuiet (R B : ℕ) : Quiet (compact R B) := by
  unfold compact; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietSimple _ (moveSilent _), by simp⟩

private theorem retireQuiet (R B b : ℕ) : Quiet (retire R B b) := by
  have c := clearQuiet R B; have p := repairQuiet R B b (row R B); have compact := compactQuiet R B
  have pa := allRepairQuiet R B (parent R B); have ro := allRepairQuiet R B (row R B)
  unfold retire; apply quietChain
  simp only [List.forall_mem_cons]
  exact ⟨p,quietSimple _ rfl,quietLiteral _ _,quietSimple _ rfl,c,pa,compact,quietSimple _ rfl,
    quietNegative _ (quietSimple _ rfl) ro,by simp⟩

private theorem insertQuiet (R B b : ℕ) : Quiet (PhysicalBankChanges.insert R B b) := by
  have g := guardQuiet R B; have i := idQuiet R B; have c := counterQuiet R b true; have a := allocQuiet R B
  have p := payloadQuiet R B b; have all := allRepairQuiet R B (row R B); have r := repairQuiet R B b (row R B)
  unfold PhysicalBankChanges.insert; apply quietChain
  simp only [List.forall_mem_cons]
  refine ⟨g,i,c,quietZero _ ?_ (quietSequence p r),by simp⟩
  apply quietChain; simp only [List.forall_mem_cons]; exact ⟨a,p,all,by simp⟩

private theorem eraseQuiet (R B b : ℕ) : Quiet (PhysicalBankChanges.erase R B b) := by
  have i := idQuiet R B; have c := counterQuiet R b false; have p := payloadQuiet R B b
  have a := retireQuiet R B b; have r := repairQuiet R B b (row R B)
  unfold PhysicalBankChanges.erase; apply quietChain
  simp only [List.forall_mem_cons]
  exact ⟨i,c,p,quietLiteral _ _,quietSimple _ (scanSilent B),quietZero _ a r,by simp⟩

private theorem codeSilent (R B : ℕ) (d : Bool) (b e done : ℕ) : (code R B d b e done).all silent=true := by
  have last : Quiet (finish R B done) := quietSimple _ rfl
  cases d
  · exact quietSequence (eraseQuiet R B b) last e
  · exact quietSequence (insertQuiet R B b) last e

private theorem used_assign {w} (s : Config w) (i : ℕ) (v : BitVec w) : usedCells (s.assign i v) ≤ usedCells s+1 := by
  let S := {j : ℕ | s.mem j ≠ 0}
  have sub : {j : ℕ | (s.assign i v).mem j ≠ 0} ⊆ insert i S := by
    intro j hj; by_cases h : j=i
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hj)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private theorem clockStep {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (op : Instr)
    (ip : P[s.pc]?=some op) (h : silent op=true) :
    let d := step P ω s
    d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧ usedCells d≤usedCells s+1 := by
  cases op <;> simp only [silent] at h <;> try contradiction
  all_goals simp only [step,ip]
  all_goals first
    | exact ⟨rfl,rfl,rfl,used_assign _ _ _⟩
    | exact ⟨True.intro,True.intro,True.intro,by change usedCells s≤usedCells s+1; simp⟩
    | split <;> exact ⟨rfl,rfl,rfl,by change usedCells s≤usedCells s+1; simp⟩

private theorem trace {w} (P L : Program) (e t : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (code : PackedCodeAt P e L) (free : L.all silent=true)
    (range : ∀u<t,e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+L.length) :
    (∀u<t,¬IsCompleted P (run P ω s u)) ∧ ∀ u≤t, let d := run P ω s u
      d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧ usedCells d≤usedCells s+(u:ℕ∞) := by
  have atOp (u : ℕ) (hu : u<t) : ∃ op, P[(run P ω s u).pc]?=some op ∧ silent op=true := by
    obtain ⟨lo,hi⟩ := range u hu
    let i := (run P ω s u).pc-e
    have bound : i<L.length := by dsimp [i]; omega
    have jump : (run P ω s u).pc=e+i := by dsimp [i]; omega
    refine ⟨L[i],?_,List.all_eq_true.mp free _ (List.getElem_mem bound)⟩
    rw [jump,code i bound,List.getElem?_eq_getElem bound]
  constructor
  · intro u hu; obtain ⟨op,ip,ok⟩ := atOp u hu
    rintro ⟨⟨a,lookup⟩,_⟩; rw [ip] at lookup
    obtain rfl := Option.some.inj lookup
    cases ok
  · intro u
    induction u with
    | zero => intro _; exact ⟨rfl,rfl,rfl,by simp [run]⟩
    | succ u ih =>
      intro limit
      obtain ⟨ip,op,co,sp⟩ := ih (by omega)
      obtain ⟨ins,l,q⟩ := atOp u (by omega)
      obtain ⟨jump,out,coins,delta⟩ := clockStep P ω (run P ω s u) ins l q
      rw [show run P ω s (u+1)=step P ω (run P ω s u) from Function.iterate_succ_apply' _ _ _]
      refine ⟨jump.trans ip,out.trans op,coins.trans co,?_⟩
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using delta.trans (add_le_add sp (le_refl (1:ℕ∞)))

private theorem spaceLift {x y : ℕ∞} {a : ℝ} (t : ℕ) (h : LeReal x a) (le : y≤x+t) : LeReal y (a+t) := by
  obtain ⟨n,hn,na⟩ := h
  have yn : y≤((n+t:ℕ):ℕ∞) := by simpa only [hn,Nat.cast_add] using le
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) yn
  have cmp : y≤n+t := by exact_mod_cast yn
  have real : (y:ℝ)≤(n:ℝ)+t := by exact_mod_cast cmp
  exact ⟨y,rfl,by linarith⟩

private theorem leReal_mono {x : ℕ∞} {a b : ℝ} (h : LeReal x a) (le : a≤b) : LeReal x b := by
  obtain ⟨n,eq,lt⟩ := h; exact ⟨n,eq,lt.trans le⟩

private def arena (R B : ℕ) : ℝ := ((sharedBankBase R B+sharedBankStride B+1 : ℕ):ℝ)
private theorem constantBounds (R B : ℕ) : arena R B+2*timeFactor R B≤factor R B := by
  let x := span R B+sharedBankBase R B+sharedBankStride B+10
  have term : (B+1)*(span R B+1)≤(B+1)*x := Nat.mul_le_mul_left _ (by dsimp [x]; omega)
  have area : sharedBankBase R B+sharedBankStride B+1≤(B+1)*x := by
    have lt : sharedBankBase R B+sharedBankStride B+1≤x := by dsimp [x]; omega
    exact lt.trans (Nat.le_mul_of_pos_left x (by omega))
  unfold arena timeFactor factor
  push_cast
  have nm : sharedBankBase R B+sharedBankStride B+1 + 2*(10*(B+1)*(span R B+1))≤100*(B+1)*x := by
    rw [Nat.mul_assoc 10, Nat.mul_assoc 100]; omega
  exact_mod_cast nm

private theorem release {R B w} (storage : SharedBankStorageSpec) (dir : Bool) (b e done : ℕ) (P : Program) (ω : ℕ → BitVec w)
    (s : Config w) (cells after : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (codeAt : PackedCodeAt P e (code R B dir b e done)) (t : ℕ) (ht : 0<t) (pc : (run P ω s t).pc=done)
    (finish : Nonempty (SharedBankStorage R B w after (run P ω s t).mem))
    (reg : ∀i<R,(run P ω s t).mem (packedCoreReg i)=s.mem (packedCoreReg i))
    (ranges : ∀u<t,e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+(code R B dir b e done).length)
    (cost : (t:ℝ)≤timeFactor R B*((Nat.clog 2 (max cells.support.card after.support.card+2):ℝ)+1)) :
    bankWriteResult R B (factor R B) P ω s done cells after := by
  let m := max cells.support.card after.support.card
  let log := Nat.clog 2 (m+2)
  let A := arena R B; let H := timeFactor R B; let F := factor R B
  have hA : 0≤A := by dsimp [A,arena]; positivity
  have hH : 0≤H := by dsimp [H,timeFactor]; positivity
  have bound : A+2*H≤F := constantBounds _ _
  have stateBound : LeReal (usedCells s) (A*(1+cells.support.card)) := (storage.2.2 R B w ⟨s,cells⟩ s st).2.1
  have linLog : log ≤ m+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m+1))
  have logReal : (log:ℝ)+1≤2*(1+(m:ℝ)) := by
    have h : (log:ℝ)≤(m:ℝ)+1 := by exact_mod_cast linLog
    have := Nat.cast_nonneg (α:=ℝ) m; linarith
  have cost' : (t:ℝ) ≤ H*((log:ℝ)+1) := cost
  obtain ⟨safe,all⟩ := trace P _ e t ω s codeAt (codeSilent _ _ _ _ _ _) ranges
  obtain ⟨input,out,coins,_⟩ := all t le_rfl
  refine Or.inr ⟨t,ht,pc,finish,reg,input,out,coins,safe,?_⟩
  intro _
  constructor
  · change (t:ℝ)≤F*((log:ℝ)+1)^2
    have lp := Nat.cast_nonneg (α:=ℝ) log
    have lc : (log:ℝ)+1≤((log:ℝ)+1)^2 := by nlinarith [sq_nonneg (log:ℝ)]
    exact cost'.trans (mul_le_mul (by linarith) lc (by positivity) (by linarith))
  · intro u hu
    obtain ⟨_,_,_,sup⟩ := all u hu
    apply leReal_mono (spaceLift u stateBound sup)
    have us : (u:ℝ)≤t := by exact_mod_cast hu
    have zc : (cells.support.card:ℝ) ≤ m := by exact_mod_cast le_max_left cells.support.card after.support.card
    change A*(1+cells.support.card)+u≤F*(1+(m:ℝ))
    calc
      _ ≤ A*(1+(m:ℝ)) + H*(2*(1+(m:ℝ))) := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA)
        (us.trans (cost'.trans (mul_le_mul_of_nonneg_left logReal hH)))
      _ = (A+2*H)*(1+(m:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)

theorem result (hguard : InstalledBankGuardSpec) (hstorage : SharedBankStorageSpec)
    (R B : ℕ) (grow : Bool) (cert : Successful R B grow) : Executes R B grow := by
  intro b hb P e done w ω s cells hw pc st link lane
  dsimp only; intro val mode
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let newCells := cells.update (b,k) v
  by_cases cap : bankFits (sharedBankGuard R B) w newCells.support.card
  · obtain ⟨t,pos,endPC,final,regs,safe,cost⟩ := cert b hb P e done w ω s cells hw pc st link lane val mode cap
    exact release hstorage grow b e done P ω s cells _ st link t pos endPC final regs safe cost
  · cases grow
    · have value : v=0 := mode.2
      have card : newCells.support.card≤cells.support.card := by
        change (cells.update (b,k) v).support.card≤cells.support.card
        rw [value,Finsupp.support_update_zero]; exact Finset.card_le_card (Finset.erase_subset _ _)
      have was := st.capacity
      unfold bankFits at was cap
      have le := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show newCells.support.card+1≤cells.support.card+1 by omega)
      omega
    · exact (hguard.2 R B b e done w P ω s cells st hw pc link mode.1 mode.2 cap).2

end BankInsertProof.Accounting

namespace BankInsertProof.Guard

open DynBrooks DynApproxIdx.Main

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha

private theorem simpleReadNever {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X)
    (t : ℕ) (ht : t<X.length) : ¬ IsCompleted P (run P ω c t) := by
  rintro ⟨⟨a,hr⟩,_⟩
  rw [(straight ω c link hpc h _ (by omega)).1,link _ ht,List.getElem?_eq_getElem ht] at hr
  have hh : X[t] = .read a := Option.some.inj hr
  obtain ⟨d,_,he⟩ := h X[t] (List.getElem_mem ht)
  rw [hh] at he
  cases he

private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
open Classical in
private theorem fits_msb {w E z : ℕ} (hw : 0<w) (h : bankFits E w z) :
    (BitVec.ofNat w (E+(E+1)*(z+2))).msb = decide (¬bankFits E w (z+1)) := by
  have two : 2^w=2^(w-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
  have eq : E+(E+1)*(z+2) = (E+(E+1)*(z+1))+(E+1) := by ring
  have extra : E+1≤E+(E+1)*(z+1) := by nlinarith
  unfold bankFits at h ⊢
  have fit : E+(E+1)*(z+2)<2^w := by omega
  simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  congr 1
  simp [Nat.add_assoc]

private def testSize : Program := [.one 0,.add 2 28 0,.add 4 2 0,.add 8 12 0,.mul 4 4 8,.add 4 4 12]
private def branchSize (atPC : ℕ) : Program := [.bltz 4 (atPC+2),.jmp (atPC+3),.halt]

private theorem guardShape (R B e : ℕ) :
    let X := packedLiteral 12 (sharedBankGuard R B)
    (PhysicalBankChanges.guard R B).emit e = X++(testSize++branchSize (e+X.length+6)) := by rfl

private theorem sizeFormula (R B : ℕ) : (PhysicalBankChanges.guard R B).size=(packedLiteral 12 (sharedBankGuard R B)).length+9 := rfl

private def work : Finset ℕ := {0,2,4,8,12}
private theorem testWrites : Writes work testSize := by repeat first | exact writesZero | apply writesCons rfl (by simp [work])

private structure Quiet {w} (s d : Config w) : Prop where
  frame : ∀ a∉work,d.mem a=s.mem a
  input : d.input=s.input
  output : d.output=s.output
  coins : d.coinPos=s.coinPos

private theorem Quiet.jump {w} {s d : Config w} (q : Quiet s d) (pc : ℕ) : Quiet s {d with pc:=pc} :=
  ⟨q.frame,q.input,q.output,q.coins⟩

private theorem Quiet.raw {w} {s d : Config w} (q : Quiet s d) :
    d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧
    (∀ a, a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → d.mem a=s.mem a) ∧ usedCells d≤usedCells s+5 := by
  refine ⟨q.input,q.output,q.coins,fun a h0 h2 h4 h8 h12 => q.frame a (by simp [work,h0,h2,h4,h8,h12]),?_⟩
  let A := {i : ℕ | s.mem i≠0}
  have sub : {i : ℕ | d.mem i≠0} ⊆ A ∪ (work : Set ℕ) := by
    intro i hi; by_cases h : i∈work
    · exact Or.inr h
    · exact Or.inl (by simpa only [A,Set.mem_ofPred_eq,q.frame _ h] using hi)
  have card : work.card=5 := by decide
  simpa only [usedCells,A,Set.encard_coe_eq_coe_finsetCard,card,Nat.cast_ofNat] using (Set.encard_mono sub).trans (Set.encard_union_le A work)

private theorem compute {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (e E z : ℕ)
    (link : PackedCodeAt P e testSize) (pc : s.pc=e) (he : s.mem 12=BitVec.ofNat w E) (hz : s.mem 28=BitVec.ofNat w z) :
    (run P ω s 6).mem 4=BitVec.ofNat w (E+(E+1)*(z+2)) := by
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 (BitVec.ofNat w (z+1))
  let s3 := s2.assign 4 (BitVec.ofNat w (z+2))
  let s4 := s3.assign 8 (BitVec.ofNat w (E+1))
  let s5 := s4.assign 4 (BitVec.ofNat w ((z+2)*(E+1)))
  let s6 := s5.assign 4 (BitVec.ofNat w ((z+2)*(E+1)+E))
  have i0 : P[e]?=some (.one 0) := by simpa [testSize] using link 0 (by decide)
  have i1 : P[e+1]?=some (.add 2 28 0) := by simpa [testSize] using link 1 (by decide)
  have i2 : P[e+2]?=some (.add 4 2 0) := by simpa [testSize] using link 2 (by decide)
  have i3 : P[e+3]?=some (.add 8 12 0) := by simpa [testSize] using link 3 (by decide)
  have i4 : P[e+4]?=some (.mul 4 4 8) := by simpa [testSize] using link 4 (by decide)
  have i5 : P[e+5]?=some (.add 4 4 12) := by simpa [testSize] using link 5 (by decide)
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,i0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have hpc : s1.pc=e+1 := r1 ▸ (straight ω s link pc testWrites 1 (by decide)).1
    simp only [step,hpc,i1]
    simp [s2,s1,Config.assign,hz,BitVec.ofNat_add_ofNat]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]
    have hpc : s2.pc=e+2 := r2 ▸ (straight ω s link pc testWrites 2 (by decide)).1
    simp only [step,hpc,i2]
    simp [s3,s2,s1,Config.assign,BitVec.ofNat_add_ofNat]
  have r4 : run P ω s 4=s4 := by
    rw [next s 3,r3]
    have hpc : s3.pc=e+3 := r3 ▸ (straight ω s link pc testWrites 3 (by decide)).1
    simp only [step,hpc,i3]
    simp [s4,s3,s2,s1,Config.assign,he,BitVec.ofNat_add_ofNat]
  have r5 : run P ω s 5=s5 := by
    rw [next s 4,r4]
    have hpc : s4.pc=e+4 := r4 ▸ (straight ω s link pc testWrites 4 (by decide)).1
    simp only [step,hpc,i4]
    simp [s5,s4,s3,s2,s1,Config.assign,BitVec.ofNat_mul_ofNat]
  have r6 : run P ω s 6=s6 := by
    rw [next s 5,r5]
    have hpc : s5.pc=e+5 := r5 ▸ (straight ω s link pc testWrites 5 (by decide)).1
    simp only [step,hpc,i5]
    simp [s6,s5,s4,s3,s2,s1,Config.assign,he,BitVec.ofNat_add_ofNat]
  rw [r6]; simp only [s6,Config.assign,Function.update_self]; congr 1; ring

open Classical in
private theorem guardOK (P : Program) (e R B : ℕ) (link : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e))
    (w z : ℕ) (ω : ℕ → BitVec w) (s : Config w) (hw : 0<w) (pc : s.pc=e) (hz : s.mem 28=BitVec.ofNat w z)
    (old : bankFits (sharedBankGuard R B) w z) :
    let good := bankFits (sharedBankGuard R B) w (z+1)
    let l := (packedLiteral 12 (sharedBankGuard R B)).length
    let t := l+(if good then 8 else 7)
    (∀ i<t, ¬IsCompleted P (run P ω s i)) ∧ (∀ i≤t,Quiet s (run P ω s i)) ∧
    (if good then (run P ω s t).pc=e+(PhysicalBankChanges.guard R B).size
     else P[(run P ω s t).pc]?=some .halt ∧ (∀ j, run P ω s (t+j)=run P ω s t) ∧
       ∀ j, ¬IsCompleted P (run P ω s j)) := by
  classical
  let E := sharedBankGuard R B
  let X := packedLiteral 12 E
  let l := X.length
  let n := l+6
  let atPC := e+n
  let middle := run P ω s l
  let d := run P ω s n
  have split : PackedCodeAt P e (X++(testSize++branchSize atPC)) := by
    rw [guardShape] at link
    simpa only [X,E,l,n,atPC,Nat.add_assoc] using link
  have both : PackedCodeAt P e ((X++testSize)++branchSize atPC) := by simpa only [List.append_assoc] using split
  have lin := leftCode both
  have length : (X++testSize).length=n := by simp [testSize,n,l]
  have wX : Writes work X := writesLarger (literalWrites 12 E) (by intro a ha; simp only [work,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto)
  have wf := writesAdd wX testWrites
  have stay (i : ℕ) (hi : i≤n) : Quiet s (run P ω s i) := by
    obtain ⟨_,h,a,b,c⟩ := straight ω s lin pc wf i (by rwa [length])
    exact ⟨h,a,b,c⟩
  have safe (i : ℕ) (hi : i<n) : ¬IsCompleted P (run P ω s i) := simpleReadNever ω s lin pc wf i (by rwa [length])
  have mid := straight ω s (leftCode split) pc wX l le_rfl
  have vE : middle.mem 12=BitVec.ofNat w E := literalWord P ω 12 E (by decide) s (leftCode split) pc
  have vz : middle.mem 28=BitVec.ofNat w z := (mid.2.1 28 (by simp [work])).trans hz
  have v4 := compute P ω middle (e+l) E z (leftCode (rightCode split)) mid.1 vE vz
  have expand : d=run P ω middle 6 := forward s l 6
  have sign : (d.mem 4).msb=decide (¬bankFits E w (z+1)) := by rw [expand,v4]; exact fits_msb hw old
  have atD : d.pc=atPC := (straight ω s lin pc wf n (by rw [length])).1
  have tail : PackedCodeAt P atPC (branchSize atPC) := by simpa only [length,atPC] using rightCode both
  have b0 : P[atPC]?=some (.bltz 4 (atPC+2)) := by simpa [branchSize] using tail 0 (by change 0<3; decide)
  have b1 : P[atPC+1]?=some (.jmp (atPC+3)) := by simpa [branchSize] using tail 1 (by change 1<3; decide)
  have b2 : P[atPC+2]?=some .halt := by simpa [branchSize] using tail 2 (by change 2<3; decide)
  have notD : ¬IsCompleted P d := by rintro ⟨⟨a,lookup⟩,_⟩; rw [atD,b0] at lookup; cases lookup
  have qD : Quiet s d := stay n le_rfl
  by_cases good : bankFits E w (z+1)
  · change (∀ i<l+if bankFits E w (z+1) then 8 else 7, _) ∧ _
    have g : bankFits (sharedBankGuard R B) w (z+1) := good
    simp only [if_pos g,if_pos good]
    have sg : (d.mem 4).msb=false := by rw [sign,decide_eq_false_iff_not]; exact not_not_intro good
    let d1 := {d with pc:=atPC+1}
    let d2 := {d1 with pc:=atPC+3}
    have r1 : run P ω s (n+1)=d1 := by rw [next]; change step P ω d=_; simp only [step,atD,b0,sg,Bool.false_eq_true,if_false,d1]
    have r2 : run P ω s (n+2)=d2 := by rw [next s (n+1),r1]; simp only [step,show d1.pc=atPC+1 from rfl,b1,d2]
    have endAt : l+8=n+2 := rfl
    refine ⟨?_,?_,?_⟩
    · intro i hi; by_cases earlier : i<n
      · exact safe _ earlier
      · rcases (by omega : i=n ∨ i=n+1) with rfl|rfl
        · exact notD
        · rw [r1]; rintro ⟨⟨a,lookup⟩,_⟩; change P[atPC+1]?=_ at lookup; rw [b1] at lookup; cases lookup
    · intro i hi; change i≤l+8 at hi; by_cases earlier : i≤n
      · exact stay _ earlier
      · rcases (by omega : i=n+1 ∨ i=n+2) with rfl|rfl
        · rw [r1]; exact qD.jump _
        · rw [r2]; exact (qD.jump _).jump _
    · change (run P ω s (l+8)).pc=_
      rw [endAt,r2,sizeFormula]; change atPC+3=e+(l+9); dsimp [atPC,n]; omega
  · change (∀ i<l+if bankFits E w (z+1) then 8 else 7, _) ∧ _
    have g : ¬bankFits (sharedBankGuard R B) w (z+1) := good
    simp only [if_neg g,if_neg good]
    have sg : (d.mem 4).msb=true := by rw [sign,decide_eq_true_eq]; exact good
    let y := {d with pc:=atPC+2}
    have r1 : run P ω s (n+1)=y := by rw [next]; change step P ω d=_; simp only [step,atD,b0,sg,if_true,y]
    have endAt : l+7=n+1 := rfl
    have stopped : P[y.pc]?=some .halt := b2
    have stableStep : step P ω y=y := by simp [step,stopped]
    have stable (j : ℕ) : run P ω y j=y := by induction j with | zero => rfl | succ j ih => rw [next,ih,stableStep]
    have clear : ¬IsCompleted P y := by rintro ⟨⟨a,lookup⟩,_⟩; rw [stopped] at lookup; cases lookup
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi; by_cases earlier : i<n
      · exact safe _ earlier
      · have : i=n := by omega
        subst i; exact notD
    · intro i hi; change i≤l+7 at hi; by_cases earlier : i≤n
      · exact stay _ earlier
      · have : i=n+1 := by omega
        subst i; rw [r1]; exact qD.jump _
    · change P[(run P ω s (l+7)).pc]?=_; rw [endAt,r1]; exact stopped
    · intro j; change run P ω s (l+7+j)=run P ω s (l+7)
      rw [endAt,forward s (n+1) j,r1,stable]
    · intro i; by_cases earlier : i<n
      · exact safe _ earlier
      · by_cases eq : i=n
        · subst i; exact notD
        · have eqn : i=(n+1)+(i-(n+1)) := by omega
          rw [eqn,forward s (n+1),r1,stable]; exact clear

theorem result : InstalledBankGuardSpec := by
  classical
  refine ⟨?_,?_⟩
  · intro P e R B code w z ω s hw pc hz old
    obtain ⟨safe,frame,finish⟩ := guardOK P e R B code w z ω s hw pc hz old
    exact ⟨safe,fun i hi => (frame i hi).raw,finish⟩
  · intro R B b e done w P ω s cells st hw pc link
    dsimp only; intro empty nz exhausted
    let k := (s.mem 6).toNat
    let u := s.mem 10
    have orig : (b,k)∉cells.support := fun h => (Finsupp.mem_support_iff.mp h) empty
    have plus : (cells.update (b,k) u).support.card=cells.support.card+1 := by rw [Finsupp.support_update_ne_zero cells (b,k) nz,Finset.card_insert_of_notMem orig]
    have guard : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e) := by
      let rest := (RelocatableBankBlock.chain [PhysicalBankChanges.identify R B,PhysicalBankChanges.counterUpdate R b true,
        RelocatableBankBlock.zero (PhysicalBankChanges.row R B) (RelocatableBankBlock.chain [PhysicalBankChanges.allocate R B,
          PhysicalBankChanges.payloadUpdate R B b,PhysicalBankChanges.repairAll R B (PhysicalBankChanges.row R B)])
          (RelocatableBankBlock.seq (PhysicalBankChanges.payloadUpdate R B b) (PhysicalBankChanges.repair R B b (PhysicalBankChanges.row R B)))])
      have all : PackedCodeAt P e ((PhysicalBankChanges.insert R B b).emit e ++ (PhysicalBankChanges.finish R B done).emit (e+(PhysicalBankChanges.insert R B b).size)) := link
      have first : PackedCodeAt P e (((PhysicalBankChanges.guard R B).emit e) ++ rest.emit (e+(PhysicalBankChanges.guard R B).size)) := leftCode all
      exact leftCode first
    have bad : ¬bankFits (sharedBankGuard R B) w (cells.support.card+1) := plus ▸ exhausted
    have h := (guardOK P e R B guard w cells.support.card ω s (by omega) pc st.sizeWord st.capacity).2.2
    simp only [if_neg bad] at h
    refine ⟨h.2.2,Or.inl ⟨h.2.2,?_⟩⟩
    rintro ⟨_,cap⟩; exact exhausted cap

end BankInsertProof.Guard

namespace BankInsertProof.Metadata

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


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

private def selectA (R B : ℕ) : Program := [.one 0,.bor (bucket R B) 6 0,.load 18 (bucket R B)]
private def selectB (R B : ℕ) : Program := [.udiv (row R B) 18 14]
private theorem idShape (R B e : ℕ) : (identify R B).emit e=selectA R B++(packedLiteral 14 (2*sharedBankStride B)++selectB R B) := by
  simp [identify,selectA,selectB,RelocatableBankBlock.chain,RelocatableBankBlock.seq,RelocatableBankBlock.literal,RelocatableBankBlock.simple]
private theorem idSize (R B : ℕ) : (identify R B).size=3+(packedLiteral 14 (2*sharedBankStride B)).length+1 := by
  simpa only [idShape,List.length_append,show (selectA R B).length=3 from rfl,show (selectB R B).length=1 from rfl,Nat.add_assoc] using ((identify R B).length 0).symm

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem idExec {w} (R B e : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pages : List ℕ)
    (hw : 0<w) (pc : s.pc=e) (link : PackedCodeAt P e ((identify R B).emit e))
    (fit : bankFits (sharedBankGuard R B) w pages.length) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    (s.mem q).toNat=2*sharedBankStride B*pageNumber pages q →
    let d := run P ω s (identify R B).size
    (d.mem (bucket R B)).toNat=q ∧ (d.mem (row R B)).toNat=pageNumber pages q ∧
    (∀ a, a≠0 → a≠14 → a≠18 → a≠row R B → a≠bucket R B → d.mem a=s.mem a) ∧
    ∀ u ≤ (identify R B).size, (run P ω s u).pc=e+u := by
  dsimp only; intro dir
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let Q := s.mem 6 ||| (1 : BitVec w)
  let a := bucket R B
  let r := row R B
  let h := 2*sharedBankStride B
  let L := packedLiteral 14 h
  have ab : 32 ≤ a := by dsimp [a,bucket,packedPageField,sharedBankBase]; omega
  have rb : 32 ≤ r := by dsimp [r,row,packedPageField,sharedBankBase]; omega
  have dist : a≠r := by dsimp [a,r,row,bucket,packedPageField]; omega
  have ae : a%2=0 := by simp [a,bucket,packedPageField]
  have qo : q%2=1 := slot_odd k
  have qword : Q.toNat=q := by simp [Q,q,k,directorySlot,BitVec.toNat_one hw]
  have bodies : PackedCodeAt P e (selectA R B++(L++selectB R B)) := idShape R B e ▸ link
  have p := leftCode bodies
  have rest : PackedCodeAt P (e+3) (L++selectB R B) := rightCode bodies
  have p0 : P[e]?=some (.one 0) := by simpa [selectA] using p 0 (by simp [selectA])
  have p1 : P[e+1]?=some (.bor a 6 0) := by simpa [selectA,a] using p 1 (by simp [selectA])
  have p2 : P[e+2]?=some (.load 18 a) := by simpa [selectA,a] using p 2 (by simp [selectA])
  let s1 := s.assign 0 1
  let s2 := s1.assign a Q
  let s3 := s2.assign 18 (s.mem q)
  have run1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,p0,s1]
  have one : s1.mem 0=1 := by simp [s1,Config.assign]
  have key : s1.mem 6=s.mem 6 := by simp [s1,Config.assign]
  have pc1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have pc2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have run2 : run P ω s 2=s2 := by rw [next s 1,run1]; simp only [step,pc1,p1,one,key]; rfl
  have slot : s2.mem a=Q := by simp [s2,Config.assign]
  have old : s2.mem q=s.mem q := by
    simp [s2,s1,Config.assign,Function.update_of_ne (by omega : q≠a),Function.update_of_ne (by omega : q≠0)]
  have run3 : run P ω s 3=s3 := by rw [next s 2,run2]; simp only [step,pc2,p2,slot,qword,old]; rfl
  have pc3 : s3.pc=e+3 := by change s2.pc+1=_; omega
  have ptr : s3.mem 18=s.mem q := by simp [s3,Config.assign]
  have bucket3 : s3.mem a=Q := by simpa [s3,Config.assign,Function.update_of_ne (by omega : a≠18)] using slot
  let d := run P ω s3 L.length
  have t := straight ω s3 (leftCode rest) pc3 (literalWrites 14 h) L.length le_rfl
  have info : d.mem 14=BitVec.ofNat w h := literalWord P ω 14 h (by decide) s3 (leftCode rest) pc3
  have wa : d.mem a=Q := (t.2.1 a (by simp [show a≠0 by omega,show a≠14 by omega])).trans bucket3
  have wp : d.mem 18=s.mem q := (t.2.1 18 (by decide)).trans ptr
  have stepPC : d.pc=e+3+L.length := t.1
  have op : P[d.pc]?=some (.udiv r 18 14) := by rw [stepPC]; simpa [selectB,r] using rightCode rest 0 (by simp [selectB])
  have positive : 0<h := by dsimp [h,sharedBankStride]; omega
  have room' := room fit
  have pow : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hFit : h<2^w := by dsimp [h]; nlinarith only [room',pow]
  have divWord : ((s.mem q)/(BitVec.ofNat w h)).toNat=pageNumber pages q := by
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hFit,dir]
    exact Nat.mul_div_cancel_left _ positive
  let endS := d.assign r ((s.mem q)/(BitVec.ofNat w h))
  have final : run P ω s (identify R B).size=endS := by
    rw [idSize,forward,forward,run3]; change step P ω d=_
    simp only [step,op,wp,info,endS,BitVec.udiv_eq]
  rw [final]
  let S : Finset ℕ := {0,14,18,r,a}
  have writes : Writes S (selectA R B++(L++selectB R B)) := by
    apply writesAdd
    · repeat first | exact writesZero | apply writesCons rfl (by simp [S,a])
    · apply writesAdd (writesLarger (literalWrites 14 h) ?_)
      · repeat first | exact writesZero | apply writesCons rfl (by simp [S,r])
      · intro j hj; simpa [S] using (show j=0 ∨ j=14 from by simpa using hj).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
  have len : (selectA R B++(L++selectB R B)).length=(identify R B).size := by
    rw [← idShape R B 0]; exact (identify R B).length 0
  refine ⟨?_,?_,?_,?_⟩
  · have x : endS.mem a=d.mem a := by simp [endS,Config.assign,dist]
    rw [x,wa,qword]
  · change (endS.mem r).toNat=pageNumber pages q
    simpa only [endS,Config.assign,Function.update_self] using divWord
  · intro j j0 j14 j18 jr ja
    change j≠r at jr; change j≠a at ja
    have f := (straight ω s bodies pc writes (identify R B).size (le_of_eq len.symm)).2.1 j
      (by simp [S,j0,j14,j18,jr,ja])
    exact final ▸ f
  · intro u hu; exact (straight ω s bodies pc writes u (hu.trans (le_of_eq len.symm))).1

private def countInstr (grow : Bool) (a : ℕ) : Instr := if grow then .add a a 0 else .sub a a 0
private def countWord {w : ℕ} (grow : Bool) (v : BitVec w) : BitVec w := if grow then v+1 else v-1

private theorem nextCount {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a : ℕ) (g : Bool)
    (ip : P[s.pc]?=some (countInstr g a)) (one : s.mem 0=1) :
    step P ω s=s.assign a (countWord g (s.mem a)) := by
  cases g <;> simp only [step,ip,countInstr,countWord,Bool.false_eq_true,if_false,if_true,one]

private theorem countsExec {w} (R b e : ℕ) (g : Bool) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (pc : s.pc=e) (link : PackedCodeAt P e ((counterUpdate R b g).emit e)) :
    let a := packedCountReg R b
    let x := counterUpdate R b g
    let d := run P ω s x.size
    d.mem 28=countWord g (s.mem 28) ∧ d.mem a=countWord g (s.mem a) ∧
    (∀ j, j≠0 → j≠28 → j≠a → d.mem j=s.mem j) ∧ ∀ u ≤ x.size, (run P ω s u).pc=e+u := by
  let a := packedCountReg R b
  let X : Program := [.one 0,countInstr g 28,countInstr g a]
  have high : 32 ≤ a := by dsimp [a,packedCountReg,packedCoreReg]; omega
  have shape : (counterUpdate R b g).emit e=X := by cases g <;> rfl
  have len : (counterUpdate R b g).size=3 := by cases g <;> rfl
  have has := shape ▸ link
  have op0 : P[e]?=some (.one 0) := by simpa [X] using has 0 (by simp [X])
  have op1 : P[e+1]?=some (countInstr g 28) := by simpa [X] using has 1 (by simp [X])
  have op2 : P[e+2]?=some (countInstr g a) := by simpa [X] using has 2 (by simp [X])
  let s1 := s.assign 0 1
  let s2 := s1.assign 28 (countWord g (s.mem 28))
  let s3 := s2.assign a (countWord g (s.mem a))
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1,nextCount (g:=g) s1 28 (by rwa [p1]) (by simp [s1,Config.assign])]
    have same : s1.mem 28=s.mem 28 := by simp [s1,Config.assign]
    rw [same]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2,nextCount (g:=g) s2 a (by rwa [p2]) (by simp [s2,s1,Config.assign])]
    have same : s2.mem a=s.mem a := by simp [s2,s1,Config.assign,show a≠28 by omega,show a≠0 by omega]
    rw [same]
  dsimp only; rw [len,r3]
  refine ⟨?_,?_,?_,?_⟩
  · simp [s3,s2,Config.assign,show 28≠a by omega]
  · change s3.mem a=countWord g (s.mem a); simp [s3,Config.assign]
  · intro j h0 h28 ha; change j≠a at ha; simp [s3,s2,s1,Config.assign,h0,h28,ha]
  · intro u hu
    have writes : Writes ({0,28,a} : Finset ℕ) X := by
      cases g <;> repeat first | exact writesZero | apply writesCons rfl (by simp)
    exact (straight ω s has pc writes u hu).1

private def zeroRun (xs : List ℕ) : Program := xs.map fun i => .sub i i i

private theorem zeroEffect {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (xs : List ℕ) :
    ∀ (e : ℕ) (s : Config w), PackedCodeAt P e (zeroRun xs) → s.pc=e →
    ∀ a, (run P ω s xs.length).mem a=if a∈xs then 0 else s.mem a := by
  induction xs with
  | nil => intro e s _ _ a; rfl
  | cons x xs ih =>
    intro e s link pc a
    have has : PackedCodeAt P e ([.sub x x x]++zeroRun xs) := link
    have first : P[s.pc]?=some (.sub x x x) := by rw [pc]; simpa using leftCode has 0 (by simp)
    let d := s.assign x 0
    have head : run P ω s 1=d := by change step P ω s=_; simp [step,first,d]
    have dpc : d.pc=e+1 := by simp [d,Config.assign,pc]
    have tail := ih (e+1) d (rightCode has) dpc a
    rw [List.length_cons,Nat.add_comm,forward,head,tail]
    by_cases h : a∈xs <;> by_cases q : a=x <;> simp [h,q,d,Config.assign]

private theorem finishExec {w} (R B e done : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (pc : s.pc=e) (link : PackedCodeAt P e ((finish R B done).emit e)) :
    let r := row R B
    let q := bucket R B
    let l := last R B
    let p := parent R B
    let d := run P ω s 5
    d.pc=done ∧ d.mem r=0 ∧ d.mem q=0 ∧ d.mem l=0 ∧ d.mem p=0 ∧
    (∀ a, a≠r → a≠q → a≠l → a≠p → d.mem a=s.mem a) ∧
    (∀ u<5, (run P ω s u).pc=e+u) := by
  let xs := [row R B,bucket R B,last R B,parent R B]
  let d := run P ω s 4
  have has : PackedCodeAt P e (zeroRun xs++[.jmp done]) := link
  have eff : ∀ a,d.mem a=if a∈xs then 0 else s.mem a := zeroEffect P ω xs e s (leftCode has) pc
  let work : Finset ℕ := xs.toFinset
  have writes : Writes work (zeroRun xs) := by
    intro op hop
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hop
    exact ⟨j,List.mem_toFinset.mpr hj,rfl⟩
  have tickPC (u : ℕ) (hu : u ≤ 4) : (run P ω s u).pc=e+u := (straight ω s (leftCode has) pc writes u hu).1
  have op : P[d.pc]?=some (.jmp done) := by rw [show d.pc=e+4 from tickPC 4 le_rfl]; simpa only [show (zeroRun xs).length=4 from rfl,Nat.add_zero,List.getElem?_cons_zero] using rightCode has 0 (by simp)
  have last : run P ω s 5={d with pc:=done} := by rw [next s 4]; change step P ω d=_; simp only [step,op]
  dsimp only; rw [last]
  refine ⟨rfl,?_,?_,?_,?_,?_,fun u hu => tickPC u (by omega)⟩
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · intro a ar aq al ap; rw [eff,if_neg (by simp [xs,ar,aq,al,ap])]

theorem result : InstalledBankMetadataSpec :=
  ⟨fun R B e _ P ω s pages => idExec R B e P ω s pages,
   fun R b e _ g P ω s => countsExec R b e g P ω s,
   fun R B e done _ P ω s => finishExec R B e done P ω s⟩

end BankInsertProof.Metadata

namespace BankInsertProof.Branches

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem splitSign {w} (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock)
    (ω : ℕ → BitVec w) (s : Config w) (pc : s.pc=e)
    (link : PackedCodeAt P e ((RelocatableBankBlock.neg r yes no).emit e)) :
    BankBranchLabels P e yes no ∧
    run P ω s 1={s with pc:=if (s.mem r).msb then e+1+no.size+1 else e+1} := by
  let n := e+1
  let jump := n+no.size
  let y := jump+1
  let z := y+yes.size
  have shape : (RelocatableBankBlock.neg r yes no).emit e=[.bltz r y]++(no.emit n++([.jmp z]++yes.emit y)) := by
    simp [RelocatableBankBlock.neg,n,jump,y,z,List.append_assoc]
  have has := shape ▸ link
  have op : P[e]?=some (.bltz r y) := by simpa using leftCode has 0 (by simp)
  have tail : PackedCodeAt P n (no.emit n++([.jmp z]++yes.emit y)) := rightCode has
  have edge : PackedCodeAt P jump ([.jmp z]++yes.emit y) := by simpa only [no.length] using rightCode tail
  have jmp : P[jump]?=some (.jmp z) := by simpa using leftCode edge 0 (by simp)
  have arms : BankBranchLabels P e yes no := ⟨leftCode tail,jmp,rightCode edge⟩
  refine ⟨arms,?_⟩
  change step P ω s=_
  cases test : (s.mem r).msb <;> simp only [step,pc,op,test,Bool.false_eq_true,if_false,if_true]; rfl

private def testCode (r : ℕ) : Program := [.one 0,.udiv 2 r r,.sub 2 2 0]

private theorem splitZero {w} (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock)
    (ω : ℕ → BitVec w) (s : Config w) (hw : 0<w) (r0 : r≠0) (pc : s.pc=e)
    (link : PackedCodeAt P e ((RelocatableBankBlock.zero r yes no).emit e)) :
    BankBranchLabels P (e+3) yes no ∧
    let d := run P ω s 4
    d.pc=(if s.mem r=0 then (e+3)+1+no.size+1 else (e+3)+1) ∧
    (∀ a, a≠0 → a≠2 → d.mem a=s.mem a) ∧ ∀ u<4, (run P ω s u).pc=e+u := by
  have has : PackedCodeAt P e (testCode r++(RelocatableBankBlock.neg 2 yes no).emit (e+3)) := link
  have pre := leftCode has
  have op0 : P[e]?=some (.one 0) := by simpa [testCode] using pre 0 (by simp [testCode])
  have op1 : P[e+1]?=some (.udiv 2 r r) := by simpa [testCode] using pre 1 (by simp [testCode])
  have op2 : P[e+2]?=some (.sub 2 2 0) := by simpa [testCode] using pre 2 (by simp [testCode])
  let v := s.mem r
  let flag := v/v
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 flag
  let s3 := s2.assign 2 (flag-1)
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have p3 : s3.pc=e+3 := by change s2.pc+1=_; omega
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]; simp only [step,p1,op1]
    have w : s1.mem r=v := by simp [s1,Config.assign,r0,v]
    rw [w,BitVec.udiv_eq]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]; simp only [step,p2,op2]
    have f : s2.mem 2=flag := by simp [s2,Config.assign]
    have o : s2.mem 0=1 := by simp [s2,s1,Config.assign]
    rw [f,o]
  have split := splitSign P (e+3) 2 yes no ω s3 p3 (rightCode has)
  have toBranch : run P ω s 4=run P ω s3 1 := by rw [show 4=3+1 from rfl,forward,r3]
  have bit : (s3.mem 2).msb=decide (v=0) := by
    have mask : s3.mem 2=flag-1 := by simp [s3,Config.assign]
    rw [mask]; by_cases zero : v=0
    · have f : flag=0 := by simp [flag,zero]
      have h : (0 : BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
      rw [f,h,BitVec.msb_allOnes hw,decide_eq_true zero]
    · have f : flag=1 := by
        dsimp only [flag]; rw [BitVec.udiv_self]
        have ne : (v == 0#w)=false := beq_eq_false_iff_ne.mpr zero
        rw [ne]; rfl
      rw [decide_eq_false zero,f,show (1 : BitVec w)-1=0 by simp]; simp
  refine ⟨split.1,?_,?_,?_⟩
  · rw [toBranch,split.2]; change (if (s3.mem 2).msb then _ else _)=_
    rw [bit]; change (if decide (v=0) then _ else _)=(if v=0 then _ else _); simp
  · intro j h0 h2; rw [toBranch,split.2]; change s3.mem j=s.mem j; simp [s3,s2,s1,Config.assign,h0,h2]
  · intro u hu
    have writes : Writes ({0,2} : Finset ℕ) (testCode r) := by repeat first | exact writesZero | apply writesCons rfl (by decide)
    exact (straight ω s pre pc writes u (by change u ≤ 3; omega)).1

theorem result : InstalledBankBranchesSpec :=
  ⟨fun P e r yes no _ ω s => splitSign P e r yes no ω s,fun P e r yes no _ ω s => splitZero P e r yes no ω s⟩

end BankInsertProof.Branches

namespace BankInsertProof.Payload

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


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

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem pbound (pages : List ℕ) (k : ℕ) : pageNumber pages k ≤ pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private theorem rawDisjoint {R B b b' : ℕ} (hb : b<B) (hb' : b'<B) (j r k : ℕ) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) j (4*b'+k%2)≠
    packedPageField (sharedBankBase R B) (sharedBankStride B) r (4*b+2) := by
  have sm := Nat.mod_lt k (by decide : 0<2)
  apply disjointFields
  · unfold sharedBankStride; omega
  · unfold sharedBankStride; omega
  · omega

private theorem shape (R B b e : ℕ) :
    (payloadUpdate R B b).emit e=packedLiteral 8 (payloadLane (sharedBankBase R B) b)++
      (bankPayloadPutBlock++bankPageMinimumBlock) := by
  simp only [payloadUpdate,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq,
    RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil]

private theorem size (R B b : ℕ) :
    (payloadUpdate R B b).size=(packedLiteral 8 (payloadLane (sharedBankBase R B) b)).length+8+17 := by
  simpa only [shape,List.length_append,show bankPayloadPutBlock.length=8 from rfl,show bankPageMinimumBlock.length=17 from rfl,Nat.add_assoc]
    using ((payloadUpdate R B b).length 0).symm

theorem result (hput : PackedPutSpec) (hmin : RawBankPageMinimumSpec) : InstalledBankPayloadSpec := by
  intro R B b hb P e w ω s cells pages
  dsimp only; intro hw pc link view dir present fit
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let lane := payloadLane base b
  let L := packedLiteral 8 lane
  let d1 := run P ω s L.length
  let d2 := run P ω d1 8
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let r := pageNumber pages q
  let a := packedPageField base stride r (4*b+k%2)
  let m := packedPageField base stride r (4*b+2)
  let after := cells.update (b,k) (s.mem 10)
  have link' : PackedCodeAt P e (L++(bankPayloadPutBlock++bankPageMinimumBlock)) := shape R B b e ▸ link
  have pre := leftCode link'
  have rest := rightCode link'
  have s1 := straight ω s pre pc (literalWrites 8 lane) L.length le_rfl
  have fr1 (j : ℕ) (h0 : j≠0) (h8 : j≠8) : d1.mem j=s.mem j := s1.2.1 j (by simp [h0,h8])
  have d1six : d1.mem 6=s.mem 6 := fr1 6 (by decide) (by decide)
  have d1ten : d1.mem 10=s.mem 10 := fr1 10 (by decide) (by decide)
  have height : 16 ≤ base := by dsimp [base,sharedBankBase]; omega
  have stepSize : 4*B ≤ stride := by dsimp [stride,sharedBankStride]; omega
  have rowBound := pbound pages q
  have hf : 4*b+2<stride := by dsimp [stride,sharedBankStride]; omega
  have mFits : m<2^w := fieldBound fit (by dsimp [r]; omega) hf
  have laneSmall : lane ≤ m := by dsimp [lane,m,packedPageField,payloadLane]; omega
  have laneFits : lane<2^w := lt_of_le_of_lt laneSmall mFits
  have w8 : (d1.mem 8).toNat=lane := by
    change ((run P ω s L.length).mem 8).toNat=lane
    rw [literalWord P ω 8 lane (by decide) s pre pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt laneFits]
  have od1 (j : ℕ) : d1.mem (directorySlot j)=s.mem (directorySlot j) := by
    have := slot_odd j; exact fr1 _ (by omega) (by omega)
  have dir1 (j : ℕ) : (d1.mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j) := by
    rw [od1]; exact dir j
  have view1 : BankPayloadView base B d1 cells := by
    intro b' hb' k' hk
    have h := view b' hb' k' hk
    have n := payloadField (base:=base) s.mem pages dir b' k'
    have g : 32 ≤ payloadAddress s.mem base b' k' := n ▸ highField
    have same : payloadAddress d1.mem base b' k'=payloadAddress s.mem base b' k' := by simp only [payloadAddress,od1]
    dsimp only; rw [same,fr1 _ (by omega) (by omega)]; exact h
  have addr : payloadAddress d1.mem base b (d1.mem 6).toNat=a := by rw [d1six]; exact payloadField _ _ dir1 _ _
  have s2 := hput P (e+L.length) base B stride b pages (leftCode rest)
    (by omega) hb stepSize w ω d1 cells hw s1.1 w8 view1 dir1 (by rwa [d1six])
  dsimp only at s2
  rw [addr,d1six,d1ten] at s2
  obtain ⟨_,value,view2,_,s2tick⟩ := s2
  have f2 := (s2tick 8 le_rfl).2.1
  have pc2 := (s2tick 8 le_rfl).1
  have abig : 32 ≤ a := highField
  have mbig : 32 ≤ m := highField
  have evenA : a%2=0 := evenField _ _ _ _
  have evenM : m%2=0 := evenField _ _ _ _
  have six : d2.mem 6=s.mem 6 := (f2 6 (by decide) (by decide) (by decide) (by omega)).trans d1six
  have od2 (j : ℕ) : d2.mem (directorySlot j)=d1.mem (directorySlot j) := by
    have := slot_odd j; exact f2 _ (by omega) (by omega) (by omega) (by omega)
  have dir2 (j : ℕ) : (d2.mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j) := by rw [od2]; exact dir1 j
  have w82 : (d2.mem 8).toNat=lane := (congrArg BitVec.toNat (f2 8 (by decide) (by decide) (by decide) (by omega))).trans w8
  have rawAddr : (d2.mem (directorySlot (d2.mem 6).toNat)).toNat+payloadLane base b+4=m := by
    rw [six,dir2]; dsimp [m,r,q,k,lane,packedPageField,payloadLane]; ring
  have raw := hmin P (e+L.length+8) (rightCode rest) w base B b ω d2 after hw height hb pc2 w82 view2
  dsimp only at raw
  have bound : (d2.mem (directorySlot (d2.mem 6).toNat)).toNat+payloadLane base b+4<2^w := rawAddr ▸ mFits
  specialize raw bound
  rw [rawAddr,six] at raw
  obtain ⟨minimum,_,_,f3,_,t3⟩ := raw
  let d3 := run P ω d2 17
  have od3 (j : ℕ) : d3.mem (directorySlot j)=d2.mem (directorySlot j) := by
    have := slot_odd j; exact f3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have view3 : BankPayloadView base B d3 after := by
    intro b' hb' k' hk
    have old := view2 b' hb' k' hk
    have formula := payloadField (base:=base) d2.mem pages dir2 b' k'
    have high : 32 ≤ payloadAddress d2.mem base b' k' := formula ▸ highField
    have other : payloadAddress d2.mem base b' k'≠m := by rw [formula]; exact rawDisjoint hb hb' _ _ _
    have same : payloadAddress d3.mem base b' k'=payloadAddress d2.mem base b' k' := by simp only [payloadAddress,od3]
    dsimp only; rw [same,f3 _ (by omega) (by omega) (by omega) (by omega) (by omega) other]; exact old
  have total : run P ω s (payloadUpdate R B b).size=d3 := by rw [size,forward,forward]
  rw [total]
  refine ⟨view3,?_,minimum,?_,?_⟩
  · have ne : a≠m := rawDisjoint hb hb _ _ _
    exact (f3 a (by omega) (by omega) (by omega) (by omega) (by omega) ne).trans value
  · intro j h0 h2 h4 h8 h12 h14 nA nM
    exact (f3 j h0 h2 h4 h12 h14 nM).trans ((f2 j h0 h2 h4 nA).trans (fr1 j h0 h8))
  · intro u hu
    have ticks : (payloadUpdate R B b).size=L.length+8+17 := size _ _ _
    by_cases h : u ≤ L.length
    · exact (straight ω s pre pc (literalWrites 8 lane) u h).1
    · by_cases mid : u ≤ L.length+8
      · let j := u-L.length
        have uj : u=L.length+j := by dsimp [j]; omega
        have j8 : j ≤ 8 := by omega
        rw [uj,forward]
        simpa only [Nat.add_assoc] using (s2tick j j8).1
      · let j := u-(L.length+8)
        have uj : u=L.length+8+j := by dsimp [j]; omega
        have j17 : j ≤ 17 := by omega
        rw [uj,forward,forward]
        simpa only [Nat.add_assoc] using (t3 j j17).1

end BankInsertProof.Payload

namespace BankInsertProof.Repair

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2

private def loadWords (ps : List (ℕ×ℕ)) : Program := ps.flatMap fun p => packedLiteral p.1 p.2
private def loaded {w : ℕ} (a : ℕ) (ps : List (ℕ×ℕ)) (v : BitVec w) : BitVec w :=
  ps.foldl (fun z p => if a=p.1 then BitVec.ofNat w p.2 else z) v

private theorem loadEffect {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (ps : List (ℕ×ℕ))
    (ok : ∀ q∈ps, q.1≠0) : ∀ (e : ℕ) (s : Config w), PackedCodeAt P e (loadWords ps) → s.pc=e →
      ∀ a≠0, (run P ω s (loadWords ps).length).mem a=loaded a ps (s.mem a) := by
  induction ps with
  | nil => intro e s _ _ a _; rfl
  | cons p ps ih =>
    intro e s link pc a ha
    let x := packedLiteral p.1 p.2
    have split : loadWords (p::ps)=x++loadWords ps := rfl
    rw [split] at link ⊢
    let d := run P ω s x.length
    have head := leftCode link
    have mid := straight ω s head pc (literalWrites p.1 p.2) x.length le_rfl
    have word : d.mem a = if a=p.1 then BitVec.ofNat w p.2 else s.mem a := by
      by_cases h : a=p.1
      · subst a; rw [if_pos rfl]; exact literalWord P ω _ _ (ok p (by simp)) s head pc
      · simpa only [if_neg h] using mid.2.1 a (by simp [ha,h])
    rw [List.length_append,forward]
    have tail := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (e+x.length) d (rightCode link) mid.1 a ha
    exact tail.trans (congrArg (loaded a ps) word)

private theorem loadWrites (S : Finset ℕ) (ps : List (ℕ×ℕ)) (z : 0∈S) (ok : ∀ q∈ps,q.1∈S) :
    Writes S (loadWords ps) := by
  induction ps with
  | nil => exact writesZero
  | cons p ps ih =>
    apply writesAdd (writesLarger (literalWrites p.1 p.2) ?_) (ih (fun q h => ok q (List.mem_cons_of_mem p h)))
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · simpa only [h] using z
    · simpa only [Finset.mem_singleton.mp h] using ok p (by simp)

private def repairLiterals (R B b : ℕ) : List (ℕ×ℕ) :=
  [(8,2*sharedBankStride B),(12,packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+2)),
   (16,packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B b)),(24,2)]

private def endSetup : Program := [.one 4,.sub 26 4 4,.sub 14 26 4]
private def setupCode (R B b src : ℕ) : Program :=
  [wordCopy 2 src]++(loadWords (repairLiterals R B b)++endSetup)

private theorem preludeWrites (R B b src : ℕ) : Writes installedRepairTemps (setupCode R B b src) := by
  apply writesAdd (writesCons rfl (by decide) writesZero)
  apply writesAdd (loadWrites _ _ (by decide) ?_)
  · repeat first | exact writesZero | apply writesCons rfl (by decide)
  · intro p hp
    simp only [repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> dsimp only <;> decide

private theorem preludeShape (R B b src e : ℕ) :
    (repair R B b src).emit e=setupCode R B b src++tournamentRepairBlock (e+(setupCode R B b src).length) := by
  simp only [repair,setupCode,repairLiterals,loadWords,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,
    RelocatableBankBlock.seq,RelocatableBankBlock.simple,RelocatableBankBlock.literal,RelocatableBankBlock.repairLoop,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,zero_add,endSetup]
  simp only [Nat.add_assoc]

private theorem preludeSize (R B b src : ℕ) : (repair R B b src).size=(setupCode R B b src).length+29 := by
  simpa only [preludeShape,List.length_append,show (tournamentRepairBlock (0+(setupCode R B b src).length)).length=29 from rfl]
    using ((repair R B b src).length 0).symm

private theorem endRun {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (link : PackedCodeAt P e endSetup) (pc : s.pc=e) :
    let d := run P ω s 3
    d.mem 4=1 ∧ d.mem 26=0 ∧ d.mem 14= ~~~(0 : BitVec w) ∧
    ∀ a, a≠4 → a≠26 → a≠14 → d.mem a=s.mem a := by
  have i0 : P[e]?=some (.one 4) := by simpa [endSetup] using link 0 (by decide)
  have i1 : P[e+1]?=some (.sub 26 4 4) := by simpa [endSetup] using link 1 (by decide)
  have i2 : P[e+2]?=some (.sub 14 26 4) := by simpa [endSetup] using link 2 (by decide)
  let d1 := s.assign 4 1
  let d2 := d1.assign 26 0
  let d3 := d2.assign 14 (~~~(0 : BitVec w))
  have s1 : run P ω s 1=d1 := by change step P ω s=_; simp only [step,pc,i0,d1]
  have s2 : run P ω s 2=d2 := by
    rw [next s 1,s1]; have pc1 : d1.pc=e+1 := by simp [d1,Config.assign,pc]
    simp [step,pc1,i1,d2]
  have s3 : run P ω s 3=d3 := by
    rw [next s 2,s2]; have pc2 : d2.pc=e+2 := by simp [d2,d1,Config.assign,pc,Nat.add_assoc]
    have minus : (0 : BitVec w)-1= ~~~(0: BitVec w) := by simp [BitVec.neg_one_eq_allOnes]
    simp only [step,pc2,i2]; change d2.assign 14 (d2.mem 26-d2.mem 4)=_
    have z : d2.mem 26=0 := by simp [d2,Config.assign]
    have one : d2.mem 4=1 := by simp [d2,d1,Config.assign]
    rw [z,one,minus]
  dsimp only; rw [s3]
  refine ⟨by simp [d3,d2,d1,Config.assign],by simp [d3,d2,Config.assign],by simp [d3,Config.assign],?_⟩
  intro a h4 h26 h14; simp [d3,d2,d1,Config.assign,h4,h26,h14]

private theorem setupRegs {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (R B b src i : ℕ) (pc : s.pc=e) (initial : s.mem src=BitVec.ofNat w i)
    (link : PackedCodeAt P e (setupCode R B b src)) :
    let d := run P ω s (setupCode R B b src).length
    d.mem 2=BitVec.ofNat w i ∧ d.mem 4=1 ∧ d.mem 8=BitVec.ofNat w (2*sharedBankStride B) ∧
    d.mem 12=BitVec.ofNat w (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+2)) ∧
    d.mem 14= ~~~(0 : BitVec w) ∧ d.mem 16=BitVec.ofNat w (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B b)) ∧
    d.mem 24=BitVec.ofNat w 2 ∧ d.mem 26=0 := by
  let ps := repairLiterals R B b
  let L := loadWords ps
  let s1 := run P ω s 1
  let s2 := run P ω s1 L.length
  have shape : setupCode R B b src=[wordCopy 2 src]++(L++endSetup) := rfl
  rw [shape] at link
  have rest : PackedCodeAt P (e+1) (L++endSetup) := rightCode link
  have first : P[s.pc]?=some (wordCopy 2 src) := by rw [pc]; simpa using leftCode link 0 (by simp)
  have c1 : s1=s.assign 2 (s.mem src) := by change step P ω s=_; simp [step,first,wordCopy]
  have pc1 : s1.pc=e+1 := by rw [c1]; simp [Config.assign,pc]
  have copy : s1.mem 2=BitVec.ofNat w i := by rw [c1]; simpa [Config.assign] using initial
  have ok : ∀ q∈ps, q.1≠0 := by
    intro q h; simp only [ps,repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have writes : Writes installedRepairTemps L := by
    apply loadWrites _ _ (by decide)
    intro q h; simp only [ps,repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have pc2 : s2.pc=e+1+L.length := (straight ω s1 (leftCode rest) pc1 writes L.length le_rfl).1
  have vals : ∀a≠0,s2.mem a=loaded a ps (s1.mem a) := loadEffect P ω ps ok (e+1) s1 (leftCode rest) pc1
  have last := endRun P ω s2 (rightCode rest) pc2
  have total : run P ω s (setupCode R B b src).length=run P ω s2 3 := by
    rw [shape,List.length_append,List.length_append,forward,forward]; rfl
  dsimp only; rw [total]
  obtain ⟨one,zero,neg,frame⟩ := last
  refine ⟨?_,one,?_,?_,neg,?_,?_,zero⟩
  all_goals rw [frame _ (by decide) (by decide) (by decide),vals _ (by decide)]
  all_goals simp [loaded,ps,repairLiterals,copy]

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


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

private theorem high {a : ℕ} (h : 28≤a) : a∉installedRepairTemps := by
  simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem result (hrepair : TournamentRepairRAMSpec) : InstalledBankRepairSpec := by
  intro R B b src hb P e w ω s n i keys cache
  dsimp only; intro hw hi fit pc index embedded kview cview
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let k := 4*b+2
  let c := sharedCacheField B b
  let K := packedPageField base stride 0 k
  let C := packedPageField base stride 0 c
  let X := setupCode R B b src
  let d := run P ω s X.length
  have shape := preludeShape R B b src e
  have size := preludeSize R B b src
  have installed : PackedCodeAt P e (X++tournamentRepairBlock (e+X.length)) := shape ▸ embedded
  have pre := leftCode installed
  have body : ∀j<29, P[e+X.length+j]?=(tournamentRepairBlock (e+X.length))[j]? := rightCode installed
  have setup := straight ω s pre pc (preludeWrites R B b src) X.length le_rfl
  have args := setupRegs P ω s R B b src i pc index pre
  obtain ⟨index',one,stepReg,kreg,ones,creg,two,zero⟩ := args
  have kk : k<stride := by dsimp [k,stride,sharedBankStride]; omega
  have cc : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have diff : k≠c := by dsimp [k,c,sharedCacheField]; omega
  have width : n<2^(w-1) := by
    apply lt_of_le_of_lt _ fit
    have := Nat.le_mul_of_pos_left (n+1) (show 0<sharedBankGuard R B+1 by omega)
    omega
  have kbig : 28≤K := by dsimp [K,base,sharedBankBase,packedPageField]; omega
  have cbig : 28≤C := by dsimp [C,base,sharedBankBase,packedPageField]; omega
  have kw : K+2*stride*n<2^w := by rw [coordinate]; exact fieldBound fit (by omega) kk
  have cw : C+2*stride*(2*n+1)<2^w := by rw [coordinate]; exact fieldBound fit le_rfl cc
  have separate (x y : ℕ) : K+2*stride*x≠C+2*stride*y := by
    rw [coordinate,coordinate]; exact disjointFields kk cc diff
  have keyIn (j : ℕ) (hj : 0<j) (hn : j≤n) :
      keys j<2^w ∧ cache j<2^w ∧ d.mem (K+2*stride*j)=BitVec.ofNat w (keys j) := by
    obtain ⟨a,bnd,v⟩ := kview j hj hn
    refine ⟨a,bnd,(setup.2.1 _ (high (by omega))).trans ?_⟩
    rw [coordinate]; exact v
  have cacheIn (j : ℕ) (hj : 0<j) : d.mem (C+2*stride*j)=tournamentCacheWord w n cache j := by
    rw [show d.mem (C+2*stride*j)=s.mem (C+2*stride*j) from setup.2.1 _ (high (by omega)),coordinate]
    exact cview j hj
  have result := hrepair P (e+X.length) body w ω d n i K C (2*stride) keys cache hw hi width
    (by dsimp [stride,sharedBankStride]; omega) kbig cbig kw cw separate setup.1 index' one stepReg kreg ones creg two zero
    keyIn cacheIn
  obtain ⟨exitPC,_,fields,frame,inside,_⟩ := result
  let L := 29*(tournamentPath i).length+2
  have lengthEq : (repair R B b src).size-29+29*(tournamentPath i).length+2=X.length+L := by
    dsimp [X,L]; omega
  rw [lengthEq]
  rw [forward]
  refine ⟨?_,?_,?_,?_⟩
  · have eq : e+X.length+29=e+(repair R B b src).size := by dsimp [X]; omega
    exact exitPC.trans eq
  · intro j hj
    simpa only [C,c,base,stride,coordinate] using fields j hj
  · intro a ha off
    have sub : repairTemps ⊆ installedRepairTemps := by decide
    have short : a∉repairTemps := fun h => ha (sub h)
    exact (frame a short (fun j hj => by simpa only [C,c,base,stride,coordinate] using off j hj)).trans
      (setup.2.1 a ha)
  · intro u hu
    by_cases h : u<X.length
    · have hpc := (straight ω s pre pc (preludeWrites R B b src) u (by omega)).1
      rw [hpc]; dsimp [X] at h; omega
    · let j := u-X.length
      have split : u=X.length+j := by dsimp [j]; omega
      have lim : j<L := by omega
      rw [split,forward]
      obtain ⟨lo,up⟩ := inside j lim
      change e≤(run P ω d j).pc ∧ (run P ω d j).pc<e+(repair R B b src).size
      refine ⟨(Nat.le_add_right e X.length).trans lo,?_⟩
      have eq : e+X.length+29=e+(repair R B b src).size := by dsimp [X]; omega
      simpa only [←eq] using up

end BankInsertProof.Repair

namespace BankInsertProof.AllRepair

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

private def array (R B j f : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) j f
private def keyCell (R B b j : ℕ) := array R B j (4*b+2)
private def cacheCell (R B b j : ℕ) := array R B j (sharedCacheField B b)
private def linked (R B src : ℕ) (bs : List ℕ) : RelocatableBankBlock :=
  RelocatableBankBlock.chain (bs.map (fun b => repair R B b src))

private theorem awayTemps (R B j f : ℕ) : array R B j f∉installedRepairTemps := by
  have large : 28 ≤ array R B j f := by unfold array packedPageField sharedBankBase; omega
  simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega

private theorem fieldsSeparate {R B i j f g : ℕ} (hf : f<sharedBankStride B) (hg : g<sharedBankStride B) (ne : f≠g) :
    array R B i f≠array R B j g := by
  intro eq
  have z : sharedBankStride B*i+f=sharedBankStride B*j+g := by unfold array packedPageField at eq; omega
  exact ne (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using congrArg (·%sharedBankStride B) z)

private theorem kc {R B a b : ℕ} (ha : a<B) (hb : b<B) (i j : ℕ) : keyCell R B a i≠cacheCell R B b j := by
  apply fieldsSeparate
  · unfold sharedBankStride; omega
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField; omega

private theorem cc {R B a b : ℕ} (ha : a<B) (hb : b<B) (ne : a≠b) (i j : ℕ) :
    cacheCell R B a i≠cacheCell R B b j := by
  apply fieldsSeparate
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField; omega

private theorem byList (hr : InstalledBankRepairSpec) {R B src w n i : ℕ} (P : Program) (ω : ℕ → BitVec w)
    (keys cache : ℕ → ℕ → ℕ) (hw : 2 ≤ w) (hi : i ≤ n) (fit : bankFits (sharedBankGuard R B) w n)
    (stmp : src∉installedRepairTemps) (sdata : ∀ b<B, ∀ j∈tournamentPath i,src≠cacheCell R B b j)
    (bs : List ℕ) (uniq : bs.Nodup) (valid : ∀ b∈bs,b<B) :
    ∀ (e : ℕ) (s : Config w), s.pc=e → s.mem src=BitVec.ofNat w i → PackedCodeAt P e ((linked R B src bs).emit e) →
    (∀ b∈bs, ∀ j, 0<j → j ≤ n → keys b j<2^w ∧ cache b j<2^w ∧ s.mem (keyCell R B b j)=BitVec.ofNat w (keys b j)) →
    (∀ b∈bs, ∀ j, 0<j → s.mem (cacheCell R B b j)=tournamentCacheWord w n (cache b) j) →
    ∃ t : ℕ, t ≤ (linked R B src bs).size+bs.length*(29*(tournamentPath i).length+2) ∧
      let d := run P ω s t
      d.pc=e+(linked R B src bs).size ∧
      (∀ b∈bs, ∀ j, 0<j → d.mem (cacheCell R B b j)=
        tournamentCacheWord w n (refreshTournament n (keys b) (cache b) i) j) ∧
      (∀ a, a∉installedRepairTemps → (∀ b∈bs, ∀ j∈tournamentPath i,a≠cacheCell R B b j) → d.mem a=s.mem a) ∧
      (∀ u<t, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(linked R B src bs).size) := by
  induction bs with
  | nil =>
    intro e s pc _ _ _ _
    have size : (linked R B src []).size=0 := rfl
    refine ⟨0,Nat.zero_le _,?_,?_,fun _ _ _ => rfl,fun _ hu => (Nat.not_lt_zero _ hu).elim⟩
    · change s.pc=e+(linked R B src []).size; rw [size,Nat.add_zero]; exact pc
    · intro b h; simp at h
  | cons b bs ih =>
    intro e s pc slot link keyIn cacheIn
    let x := repair R B b src
    let y := linked R B src bs
    let walk := 29*(tournamentPath i).length+2
    let t0 := x.size-29+29*(tournamentPath i).length+2
    let d := run P ω s t0
    have split : linked R B src (b::bs)=x.seq y := rfl
    have has : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := link
    have embedded : PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by simpa only [x.length] using rightCode has
    have bh : b<B := valid b (by simp)
    have tail (a : ℕ) (h : a∈bs) := valid a (List.mem_cons_of_mem b h)
    have hwit := hr R B b src bh P e w ω s n i (keys b) (cache b) hw hi fit pc slot (leftCode has)
      (keyIn b (by simp)) (cacheIn b (by simp))
    obtain ⟨endHead,outHead,headFrame,insideHead⟩ := hwit
    have keyTail (a : ℕ) (ha : a∈bs) (j : ℕ) (hj : 0<j) (hn : j ≤ n) :
        keys a j<2^w ∧ cache a j<2^w ∧ d.mem (keyCell R B a j)=BitVec.ofNat w (keys a j) := by
      obtain ⟨u,v,val⟩ := keyIn a (List.mem_cons_of_mem _ ha) j hj hn
      refine ⟨u,v,(headFrame _ (awayTemps _ _ _ _) (fun q _ => kc (tail a ha) bh j q)).trans val⟩
    have cacheTail (a : ℕ) (ha : a∈bs) (j : ℕ) (hj : 0<j) :
        d.mem (cacheCell R B a j)=tournamentCacheWord w n (cache a) j := by
      have ne : a≠b := by rintro rfl; exact uniq.notMem ha
      exact (headFrame _ (awayTemps _ _ _ _) (fun q _ => cc (tail a ha) bh ne j q)).trans
        (cacheIn a (List.mem_cons_of_mem _ ha) j hj)
    have keepSrc : d.mem src=BitVec.ofNat w i := (headFrame _ stmp (sdata b bh)).trans slot
    have later := ih uniq.tail tail (e+x.size) d endHead keepSrc embedded keyTail cacheTail
    obtain ⟨t1,time1,endPC,out,frame,labels⟩ := later
    have lengths : (linked R B src (b::bs)).size=x.size+y.size := rfl
    have endEq : e+x.size+y.size=e+(linked R B src (b::bs)).size := by rw [lengths,Nat.add_assoc]
    have time0 : t0 ≤ x.size+walk := by dsimp [t0,walk]; omega
    refine ⟨t0+t1,?_,?_,?_,?_,?_⟩
    · change t0+t1 ≤ (linked R B src (b::bs)).size+(b::bs).length*walk
      rw [lengths,List.length_cons,Nat.succ_mul]
      change t1 ≤ y.size+bs.length*walk at time1
      omega
    · rw [forward]; exact endPC.trans endEq
    · intro a ha j hj
      rw [forward]; change (run P ω d t1).mem (cacheCell R B a j)=_
      rcases List.mem_cons.mp ha with h|h
      · subst a
        have rest : (run P ω d t1).mem (cacheCell R B b j)=d.mem (cacheCell R B b j) :=
          frame _ (awayTemps _ _ _ _) fun a ha q _ => cc bh (tail a ha) (by rintro rfl; exact uniq.notMem ha) j q
        exact rest.trans (outHead j hj)
      · exact out a h j hj
    · intro a ha off; rw [forward]
      exact (frame a ha (fun b' h => off b' (List.mem_cons_of_mem _ h))).trans
        (headFrame a ha (off b (by simp)))
    · intro u hu
      by_cases h : u<t0
      · obtain ⟨lo,up⟩ := insideHead u h
        have bound : e+x.size ≤ e+(linked R B src (b::bs)).size := by rw [lengths]; omega
        exact ⟨lo,up.trans_le bound⟩
      · let j := u-t0
        have ueq : u=t0+j := by dsimp [j]; omega
        have jlt : j<t1 := by omega
        obtain ⟨lo,up⟩ := labels j jlt
        rw [ueq,forward]
        exact ⟨(Nat.le_add_right e x.size).trans lo,endEq ▸ up⟩

theorem result (hrepair : InstalledBankRepairSpec) : InstalledBankRepairAllSpec := by
  intro R B src e w P ω s n i keys cache
  dsimp only; intro hw hi fit pc row stmp sdata link keyIn cacheIn
  have witness := byList hrepair P ω keys cache hw hi fit stmp sdata (List.range B) List.nodup_range
    (fun _ h => List.mem_range.mp h) e s pc row link
    (fun b h => keyIn b (List.mem_range.mp h)) (fun b h => cacheIn b (List.mem_range.mp h))
  obtain ⟨t,time,exitPC,fields,fr,lab⟩ := witness
  rw [List.length_range] at time
  refine ⟨t,time,exitPC,fun b hb => fields b (List.mem_range.mpr hb),?_,lab⟩
  intro a ha off; exact fr a ha (fun b hb => off b (List.mem_range.mp hb))

end BankInsertProof.AllRepair

namespace BankInsertProof.StableImage

open DynBrooks

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem identifies {pages : List ℕ} {row f q b k : ℕ} (nd : pages.Nodup) (pos : 0 < row)
    (fq : f%4 < 2) (look : pages[row-1]?=some q) (odd : q%2=1) (found : directorySlot k∈pages) :
    (f/4,2*(q/2)+f%4)=(b,k) ↔ row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 := by
  have sk := slot_odd k
  have sh := slot_half k
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp look
  have idx : pages.idxOf q=row-1 := by simpa only [← eq] using nd.idxOf_getElem (row-1) valid
  constructor
  · intro h
    have be := congrArg Prod.fst h
    have ke := congrArg Prod.snd h
    change f/4=b at be
    change 2*(q/2)+f%4=k at ke
    have qm : q=directorySlot k := by omega
    rw [qm] at idx
    exact ⟨by omega,by omega⟩
  · rintro ⟨reg,lane⟩
    have r : row-1=pages.idxOf (directorySlot k) := by omega
    rw [r,List.getElem?_idxOf found] at look
    have qm : directorySlot k=q := Option.some.inj look
    apply Prod.ext <;> dsimp only <;> omega

private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem liveOdd {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages) :
    ∀ q∈pages,q%2=1 := by
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  rw [live.2] at mem
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp mem
  exact eq ▸ slot_odd a.2

private theorem image {w B b k : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w) (newCache : ℕ → ℕ) (hb : b<B) (live : LiveDirectoryPages cells pages) (found : directorySlot k∈pages)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B pages (cells.update (b,k) v) (Function.update cache b newCache) j f =
      stableBankField B b k pages (cells.update (b,k) v) v newCache j f (sharedLaneWord B pages cells cache j f) := by
  let i := pages.idxOf (directorySlot k)+1
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let n := pages.length
  have ip : 0 < i := by dsimp [i]; omega
  have inside : i ≤ n := by simpa [i,n] using List.idxOf_lt_length_of_mem found
  have pl : p < 4*B := by dsimp [p]; omega
  have ml : m < 4*B := by dsimp [m]; omega
  have cl : 4*B < c := by dsimp [c,sharedCacheField]; omega
  have pp : p%4<2 := by dsimp [p]; omega
  have mm : m%4=2 := by dsimp [m]; omega
  change _=if j=i ∧ f=p then v else if j=i ∧ f=m then _ else if 0<j ∧ f=c then _ else _
  by_cases out : j=0 ∨ pages.length<j
  · have jp : j≠i := by dsimp [n] at inside; omega
    simp only [sharedLaneWord,if_pos out,jp,false_and,if_false]
    by_cases h : 0<j ∧ f=c
    · have lt : pages.length<j := by omega
      simp only [if_pos h,tournamentCacheWord,if_neg (by omega : ¬ j ≤ pages.length)]
    · rw [if_neg h]
  · have pos : 0<j := by omega
    have le : j ≤ pages.length := by omega
    have idx : j-1<pages.length := by omega
    let bucket := pages[j-1]
    have get : pages[j-1]?=some bucket := List.getElem?_eq_getElem idx
    have odd : bucket%2=1 := liveOdd live _ (List.mem_of_getElem? get)
    have matchRow : j=i ↔ bucket=directorySlot k := by
      have atIdx : pages.idxOf bucket=j-1 := live.1.idxOf_getElem (j-1) idx
      constructor
      · intro same
        have atTarget : j-1=pages.idxOf (directorySlot k) := by dsimp [i] at same; omega
        rw [atTarget,List.getElem?_idxOf found] at get
        exact (Option.some.inj get).symm
      · intro h; rw [h] at atIdx; dsimp [i]; omega
    by_cases data : f<4*B
    · have nc : ¬(0<j ∧ f=c) := by omega
      by_cases payload : f%4<2
      · have nm : ¬(j=i ∧ f=m) := by omega
        simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_pos payload,
          Finsupp.update_apply,if_neg nm,if_neg nc]
        exact if_congr (identifies live.1 pos payload get odd found) rfl rfl
      · have np : ¬(j=i ∧ f=p) := by omega
        by_cases minField : f%4=2
        · simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_neg payload,if_pos minField,if_neg np,if_neg nc]
          by_cases target : j=i ∧ f=m
          · rw [if_pos target]
            have bank : f/4=b := by dsimp [m] at target; omega
            rw [bank,matchRow.mp target.1]
          · rw [if_neg target]
            have err : f/4≠b ∨ bucket≠directorySlot k := by
              by_cases same : bucket=directorySlot k
              · left; intro bank; apply target; exact ⟨matchRow.mpr same,by dsimp [m]; omega⟩
              · exact Or.inr same
            rw [other_cell cells b k (f/4) bucket v odd err]
        · have nm : ¬(j=i ∧ f=m) := by omega
          simp only [sharedLaneWord,if_neg out,if_pos data,if_neg payload,if_neg minField,if_neg np,if_neg nm,if_neg nc]
    · have np : ¬(j=i ∧ f=p) := by omega
      have nm : ¬(j=i ∧ f=m) := by omega
      by_cases header : f=4*B
      · have nc : ¬(0<j ∧ f=c) := by omega
        simp only [sharedLaneWord,if_neg out,if_neg data,if_pos header,if_neg np,if_neg nm,if_neg nc]
      · have good : f<5*B+1 := hf
        simp only [sharedLaneWord,if_neg out,if_neg data,if_neg header,if_pos good,if_neg np,if_neg nm,pos,true_and]
        by_cases isCache : f=c
        · have bank : f-(4*B+1)=b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_pos isCache,bank,Function.update_self,tournamentCacheWord,if_pos le]
        · have bank : f-(4*B+1)≠b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_neg isCache,Function.update_of_ne bank]

theorem result (hplan : SharedBankWritePlanSpec) : StableBankImageSpec := by
  refine ⟨fun _ _ _ _ cells pages cache v updated => image cells pages cache v updated,?_⟩
  intro R B w cells m st b k v m'
  dsimp only; intro hw hb hk found occupied fit size pages counts dir words
  let after := cells.update (b,k) v
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let newCache := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
  have postPages : afterBankPages B cells st.pages b k v=st.pages := by simp [afterBankPages,found,occupied]
  have postCache : afterBankCache B cells st.pages st.cache b k v=Function.update st.cache b newCache := by
    funext a
    by_cases same : a=b
    · subst a; simp [afterBankCache,found,occupied,after,newCache,i,q]
    · simp [afterBankCache,found,occupied,same]
  have plan := hplan R B w cells m st b k v hb hk hw
  obtain ⟨_,_,_,_,_,_,assemble⟩ := plan
  rw [postPages,postCache] at assemble
  obtain ⟨newSt,_,_⟩ := assemble m' fit size (pages.trans st.pageWord) counts
    (fun p hp => by rw [dir p hp]; exact st.directory p hp) (by
      intro j f hf
      rw [words j f hf,st.arena j f hf]
      exact (image cells st.pages st.cache v newCache hb st.live found j f hf).symm)
  exact ⟨newSt⟩

end BankInsertProof.StableImage

namespace BankInsertProof.ExistingArm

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

theorem result (hput : InstalledBankPayloadSpec) (hrepair : InstalledBankRepairSpec)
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

end BankInsertProof.ExistingArm

namespace BankInsertProof.Entry

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private def testSize : Program := [.one 0,.add 2 28 0,.add 4 2 0,.add 8 12 0,.mul 4 4 8,.add 4 4 12]
private def branchSize (atPC : ℕ) : Program := [.bltz 4 (atPC+2),.jmp (atPC+3),.halt]

private theorem guardShape (R B e : ℕ) :
    let X := packedLiteral 12 (sharedBankGuard R B)
    (PhysicalBankChanges.guard R B).emit e = X++(testSize++branchSize (e+X.length+6)) := by rfl

private theorem sizeFormula (R B : ℕ) : (PhysicalBankChanges.guard R B).size=(packedLiteral 12 (sharedBankGuard R B)).length+9 := rfl

private def work : Finset ℕ := {0,2,4,8,12}
private theorem testWrites : Writes work testSize := by repeat first | exact writesZero | apply writesCons rfl (by simp [work])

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

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private theorem cut {P : Program} {e : ℕ} {x y : RelocatableBankBlock} (h : PackedCodeAt P e ((x.seq y).emit e)) :
    PackedCodeAt P e (x.emit e) ∧ PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by
  have H : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := h
  exact ⟨leftCode H,by simpa only [x.length] using rightCode H⟩

private theorem chainCut {P : Program} {e : ℕ} {x : RelocatableBankBlock} {L}
    (h : PackedCodeAt P e ((RelocatableBankBlock.chain (x::L)).emit e)) :
    PackedCodeAt P e (x.emit e) ∧
    PackedCodeAt P (e+x.size) ((RelocatableBankBlock.chain L).emit (e+x.size)) :=
  cut (x:=x) (y:=RelocatableBankBlock.chain L) h

private def ge (R B e : ℕ) := e+(PhysicalBankChanges.guard R B).size
private def ie (R B e : ℕ) := ge R B e+(identify R B).size
private def ce (R B b e : ℕ) := ie R B e+(counterUpdate R b true).size
private def test (R B b : ℕ) := RelocatableBankBlock.zero (row R B) (newArm R B b) (existingArm R B b)

private structure Layout (R B b e done : ℕ) (P : Program) : Prop where
  guardAt : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e)
  idAt : PackedCodeAt P (ge R B e) ((identify R B).emit (ge R B e))
  countAt : PackedCodeAt P (ie R B e) ((counterUpdate R b true).emit (ie R B e))
  testAt : PackedCodeAt P (ce R B b e) ((test R B b).emit (ce R B b e))
  finishAt : PackedCodeAt P (insertJoin R B b e) ((finish R B done).emit (insertJoin R B b e))

private theorem layout {R B b e done : ℕ} {P : Program} (h : PackedCodeAt P e (code R B true b e done)) : Layout R B b e done P := by
  have hd : PackedCodeAt P e (((PhysicalBankChanges.insert R B b).seq (finish R B done)).emit e) := h
  obtain ⟨inserted,finished⟩ := cut hd
  let L := [PhysicalBankChanges.guard R B,identify R B,counterUpdate R b true,test R B b]
  have yes : PackedCodeAt P e ((RelocatableBankBlock.chain L).emit e) := inserted
  obtain ⟨g,rem1⟩ := chainCut (x:=PhysicalBankChanges.guard R B) (L:=[identify R B,counterUpdate R b true,test R B b]) yes
  obtain ⟨id,rem2⟩ := chainCut rem1
  obtain ⟨c,rem3⟩ := chainCut rem2
  obtain ⟨z,_⟩ := chainCut rem3
  have last : e+(PhysicalBankChanges.insert R B b).size=insertJoin R B b e := by
    change e+((PhysicalBankChanges.guard R B).size+((identify R B).size+((counterUpdate R b true).size+((3+(2+(existingArm R B b).size+(newArm R B b).size))+0))))=_
    unfold insertJoin newEntry existingEntry; omega
  rw [last] at finished
  exact ⟨g,id,c,z,finished⟩

private theorem guardRanges {w} {P : Program} (ω : ℕ → BitVec w) (s : Config w)
    (R B e : ℕ) (pc : s.pc=e) (link : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e)) :
    ∀ u<(packedLiteral 12 (sharedBankGuard R B)).length+8, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<ge R B e := by
  let L := packedLiteral 12 (sharedBankGuard R B)
  let d := run P ω s L.length
  have has : PackedCodeAt P e (L++(testSize++branchSize (e+L.length+6))) := guardShape R B e ▸ link
  have left := leftCode has
  have rest := rightCode has
  have mid := (straight ω s left pc (literalWrites 12 (sharedBankGuard R B)) L.length le_rfl).1
  have pcBefore (u : ℕ) (hu : u ≤ L.length+6) : (run P ω s u).pc=e+u := by
    by_cases h : u ≤ L.length
    · exact (straight ω s left pc (literalWrites _ _) u h).1
    · let j := u-L.length
      have split : u=L.length+j := by dsimp [j]; omega
      have small : j ≤ 6 := by omega
      rw [split,forward]
      simpa only [Nat.add_assoc] using (straight ω d (leftCode rest) mid testWrites j small).1
  have first : P[e+L.length+6]?=some (.bltz 4 (e+L.length+6+2)) := by
    simpa [branchSize,testSize,Nat.add_assoc] using rightCode rest 0 (by simp [branchSize])
  intro u hu; change u<L.length+8 at hu
  have large : ge R B e=e+(L.length+9) := by unfold ge; rw [sizeFormula]
  rw [large]
  by_cases h : u ≤ L.length+6
  · rw [pcBefore u h]; omega
  · have eq : u=(L.length+6)+1 := by omega
    rw [eq,next]
    let t := run P ω s (L.length+6)
    have p : t.pc=e+L.length+6 := by simpa only [Nat.add_assoc] using pcBefore (L.length+6) le_rfl
    change e ≤ (step P ω t).pc ∧ (step P ω t).pc<_
    simp only [step,p,first]
    split <;> dsimp only <;> omega
private def temps (R B b : ℕ) : Finset ℕ := {0,2,4,8,12,14,18,28,packedCountReg R b,row R B,bucket R B}

private theorem fillPrepared {w R B b : ℕ} (hm : SharedBankStorageSpec) (s d : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem) (hb : b<B)
    (r : d.mem (row R B)=BitVec.ofNat w (pageNumber st.pages (directorySlot (s.mem 6).toNat)))
    (q : (d.mem (bucket R B)).toNat=directorySlot (s.mem 6).toNat)
    (n : d.mem 28=BitVec.ofNat w (cells.update (b,(s.mem 6).toNat) (s.mem 10)).support.card)
    (counts : ∀ a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation (cells.update (b,(s.mem 6).toNat) (s.mem 10)) a))
    (frame : ∀ a,a∉temps R B b → d.mem a=s.mem a) : InsertPrepared R B b s d cells st := by
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let A := packedPageField base stride
  let count := packedCountReg R b
  let rowReg := row R B
  let bucketReg := bucket R B
  have countRange : 32 ≤ count ∧ count<2*base := by dsimp [count,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have rbig : 32 ≤ rowReg := highField
  have qbig : 32 ≤ bucketReg := highField
  have re : rowReg%2=0 := evenField _ _ _ _
  have qe : bucketReg%2=0 := evenField _ _ _ _
  have ceven : count%2=0 := by simp [count,packedCountReg,packedCoreReg]
  have ok (a : ℕ) (lo : 30 ≤ a) (nC : a≠count) (nR : a≠rowReg) (nQ : a≠bucketReg) : a∉temps R B b := by
    change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have source (a : ℕ) (n0 : a≠0) (n2 : a≠2) (n4 : a≠4) (n8 : a≠8) (n12 : a≠12) (n14 : a≠14)
      (n18 : a≠18) (n28 : a≠28) (lo : a<32) : d.mem a=s.mem a := by
    apply frame; change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have od (a : ℕ) (h : a%2=1) : d.mem a=s.mem a := by
    apply frame; change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have sizeRow : 2<stride ∧ 3<stride := by dsimp [stride,sharedBankStride]; omega
  have goodField (j g : ℕ) (hg : g<stride) (otherR : ¬(j=0 ∧ g=2)) (otherQ : ¬(j=0 ∧ g=3)) : d.mem (A j g)=s.mem (A j g) := by
    have low : 2*base ≤ A j g := by dsimp [A,packedPageField]; omega
    apply frame
    apply ok _ (by omega) (by omega)
    · exact fun eq => otherR ((sameField hg sizeRow.1).mp eq)
    · exact fun eq => otherQ ((sameField hg sizeRow.2).mp eq)
  have old := (hm.2.2 R B w ⟨s,cells⟩ s st).1
  have view : BankPayloadView base B d cells := by
    intro a ha k hk
    have value := old a ha k hk
    have dir (t : ℕ) : (s.mem (directorySlot t)).toNat=2*stride*pageNumber st.pages (directorySlot t) := st.directory _ (slot_odd t)
    have fd := payloadField (base:=base) s.mem st.pages dir a k
    have identical : payloadAddress d.mem base a k=payloadAddress s.mem base a k := by simp only [payloadAddress,od _ (slot_odd _)]
    have gf : 4*a+k%2<stride := by dsimp [stride,sharedBankStride]; omega
    have changeWord : d.mem (payloadAddress s.mem base a k)=s.mem (payloadAddress s.mem base a k) := by
      rw [fd]; exact goodField _ _ gf (by omega) (by omega)
    dsimp only; rw [identical,changeWord]; exact value
  refine ⟨source 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    source 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    r,q,n,source 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    counts,view,od,?_,frame⟩
  intro j hj g hg; exact goodField j g hg (by omega) (by omega)

private theorem addRange {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (e a b x y : ℕ)
    (one : ∀u<a,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+x)
    (two : ∀u<b,e+x ≤ (run P ω (run P ω s a) u).pc ∧ (run P ω (run P ω s a) u).pc<e+x+y) :
    ∀u<a+b,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(x+y) := by
  intro u hu; by_cases h : u<a
  · obtain ⟨lo,up⟩ := one u h; exact ⟨lo,by omega⟩
  · let j := u-a; have uj : u=a+j := by dsimp [j]; omega
    have small : j<b := by omega
    rw [uj,forward]; obtain ⟨lo,up⟩ := two j small; exact ⟨by omega,by omega⟩
theorem result (hguard : InstalledBankGuardSpec) (hmeta : InstalledBankMetadataSpec)
    (hbranch : InstalledBankBranchesSpec) (hstorage : SharedBankStorageSpec) (hplan : SharedBankWritePlanSpec) :
    InstalledInsertEntrySpec := by
  intro R B b e done w P ω s cells st
  dsimp only; intro hw hb pc code old nonzero cap
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let after := cells.update (b,k) v
  let t0 := (packedLiteral 12 (sharedBankGuard R B)).length+8
  let t1 := (identify R B).size
  let t2 := (counterUpdate R b true).size
  let s0 := run P ω s t0
  let s1 := run P ω s0 t1
  let s2 := run P ω s1 t2
  let s3 := run P ω s2 4
  let r := row R B
  let u := bucket R B
  let c := packedCountReg R b
  let base := sharedBankBase R B
  have layout := layout code
  have plan := hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)
  have old' : cells (b,k)=0 := old
  have nonzero' : v≠0 := nonzero
  have population : after.support.card=cells.support.card+1 := by simpa only [after,old',if_pos rfl,if_neg nonzero',if_true] using plan.1
  have counts (a : ℕ) : bankPopulation after a=if a=b then bankPopulation cells a+1 else bankPopulation cells a := by
    simpa only [after,old',if_pos rfl,if_neg nonzero',if_true] using plan.2.1 a
  have good : bankFits (sharedBankGuard R B) w (cells.support.card+1) := population ▸ cap
  have guardRun := hguard.1 P e R B layout.guardAt w cells.support.card ω s (by omega) pc st.sizeWord st.capacity
  dsimp only at guardRun; rw [if_pos good,if_pos good] at guardRun
  have pc0 : s0.pc=ge R B e := guardRun.2.2
  have fr0 : ∀ a,a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → s0.mem a=s.mem a := (guardRun.2.1 t0 le_rfl).2.2.2.1
  have key0 : s0.mem 6=s.mem 6 := fr0 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have odd := slot_odd k
  have directory : (s0.mem (directorySlot (s0.mem 6).toNat)).toNat=
      2*sharedBankStride B*pageNumber st.pages (directorySlot (s0.mem 6).toNat) := by
    rw [key0]; change (s0.mem q).toNat=_
    rw [fr0 q (by omega) (by omega) (by omega) (by omega) (by omega)]; exact st.directory q odd
  have nFit : bankFits (sharedBankGuard R B) w st.pages.length := by
    have nd := st.live.1
    have np : st.pages.length ≤ cells.support.card := by
      have card := congrArg Finset.card st.live.2
      rw [List.toFinset_card_of_nodup nd] at card
      exact card.trans_le Finset.card_image_le
    have bound := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show st.pages.length+1 ≤ cells.support.card+1 by omega)
    have cap0 := st.capacity; unfold bankFits at cap0 ⊢; omega
  have idRun := hmeta.1 R B (ge R B e) w P ω s0 st.pages (by omega) pc0 layout.idAt nFit directory
  dsimp only at idRun; rw [key0] at idRun
  obtain ⟨bucket1,row1,fr1,pcId⟩ := idRun
  have pc1 : s1.pc=ie R B e := pcId t1 le_rfl
  have countRun := hmeta.2.1 R b (ie R B e) w true P ω s1 pc1 layout.countAt
  obtain ⟨size2,count2,fr2,pcCount⟩ := countRun
  have pc2 : s2.pc=ce R B b e := pcCount t2 le_rfl
  have crange : 32 ≤ c ∧ c<2*base := by dsimp [c,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have rlarge : 2*base ≤ r := by dsimp [r,row,packedPageField,base]; omega
  have ularge : 2*base ≤ u := by dsimp [u,bucket,packedPageField,base]; omega
  have zrun := hbranch.2 P (ce R B b e) r (newArm R B b) (existingArm R B b) w ω s2 (by omega)
    (by omega) pc2 layout.testAt
  obtain ⟨placements,zpc,zfr,zlabels⟩ := zrun
  have coord1 : ((s1.mem r).toNat)=pageNumber st.pages q := row1
  have r2 : s2.mem r=s1.mem r := fr2 _ (by omega) (by omega) (by omega)
  have r3 : s3.mem r=s1.mem r := (zfr _ (by omega) (by omega)).trans r2
  have u3 : s3.mem u=s1.mem u := (zfr _ (by omega) (by omega)).trans (fr2 _ (by omega) (by omega) (by omega))
  have undo (a : ℕ) (h0 : a≠0) (h2 : a≠2) (h4 : a≠4) (h8 : a≠8) (h12 : a≠12)
      (h14 : a≠14) (h18 : a≠18) (hr : a≠r) (hq : a≠u) : s1.mem a=s.mem a :=
    (fr1 a h0 h14 h18 hr hq).trans (fr0 a h0 h2 h4 h8 h12)
  have allfr (a : ℕ) (ha : a∉temps R B b) : s3.mem a=s.mem a := by
    change a∉({0,2,4,8,12,14,18,28,c,r,u}:Finset ℕ) at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    exact (zfr a (by omega) (by omega)).trans ((fr2 a (by omega) (by omega) (by omega)).trans
      (undo a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have finalSize : s3.mem 28=BitVec.ofNat w after.support.card := by
    have orig := undo 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    have native : s2.mem 28=s1.mem 28+1 := size2
    rw [show s3.mem 28=s2.mem 28 from zfr _ (by decide) (by decide),native,orig,st.sizeWord,population]
    exact BitVec.ofNat_add_ofNat _ 1
  have finalCount (a : ℕ) (ha : a<B) : s3.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation after a) := by
    let x := packedCountReg R a
    have xl : 32 ≤ x ∧ x<2*base := by dsimp [x,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
    have orig : s1.mem x=BitVec.ofNat w (bankPopulation cells a) :=
      (undo x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (st.counts a ha)
    change s3.mem x=_
    rw [show s3.mem x=s2.mem x from zfr _ (by omega) (by omega),counts]
    by_cases same : a=b
    · subst a
      rw [if_pos rfl,show s2.mem x=s1.mem x+1 from count2,orig]; exact BitVec.ofNat_add_ofNat _ 1
    · have off : x≠c := by dsimp [x,c,packedCountReg,packedCoreReg]; omega
      rw [if_neg same,show s2.mem x=s1.mem x from fr2 _ (by omega) (by omega) off]; exact orig
  have rowWord : s3.mem r=BitVec.ofNat w (pageNumber st.pages q) := by
    rw [r3]; apply BitVec.eq_of_toNat_eq
    rw [←coord1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (s1.mem r).isLt]
  have entryState := fillPrepared hstorage s s3 cells st hb rowWord ((congrArg BitVec.toNat u3).trans bucket1)
    finalSize finalCount allfr
  have address : ce R B b e+3+1=existingEntry R B b e := by unfold ce ie ge existingEntry; omega
  have addressY : ce R B b e+3+1+(existingArm R B b).size+1=newEntry R B b e := by rw [address]; rfl
  have place : PackedCodeAt P (existingEntry R B b e) ((existingArm R B b).emit (existingEntry R B b e)) ∧
      P[existingEntry R B b e+(existingArm R B b).size]?=some (.jmp (insertJoin R B b e)) ∧
      PackedCodeAt P (newEntry R B b e) ((newArm R B b).emit (newEntry R B b e)) := by
    unfold BankBranchLabels at placements
    rw [address] at placements; exact placements
  have label : s3.pc=(if q∈st.pages then existingEntry R B b e else newEntry R B b e) := by
    change (run P ω s2 4).pc=_; rw [zpc,addressY,address]
    by_cases present : q∈st.pages
    · have nz : s2.mem r≠0 := by
        intro z; have zz := congrArg BitVec.toNat (r2.symm.trans z)
        simp only [coord1,pageNumber,if_pos present] at zz; simp at zz
      rw [if_neg nz,if_pos present]
    · have zero : s2.mem r=0 := by
        rw [r2]; apply BitVec.eq_of_toNat_eq; simpa [pageNumber,present] using coord1
      rw [if_pos zero,if_neg present]
  refine ⟨place.1,place.2.1,place.2.2,layout.finishAt,t0+t1+t2+4,?_,?_,?_,?_⟩
  · have g := sizeFormula R B; dsimp only [t0,t1,t2]; omega
  · rw [forward,forward,forward]; exact label
  · rw [forward,forward,forward]; exact entryState
  · intro j hj
    have lim : existingEntry R B b e=ge R B e+t1+t2+4 := rfl
    by_cases first : j<t0
    · obtain ⟨lo,up⟩ := guardRanges ω s R B e pc layout.guardAt j first
      rw [lim]; exact ⟨lo,by omega⟩
    · let j1 := j-t0
      have split1 : j=t0+j1 := by dsimp [j1]; omega
      rw [split1,forward]; change e ≤ (run P ω s0 j1).pc ∧ _; rw [lim]
      by_cases second : j1<t1
      · rw [pcId j1 (by omega)]; unfold ge; omega
      · let j2 := j1-t1
        have split2 : j1=t1+j2 := by dsimp [j2]; omega
        rw [split2,forward]; change e ≤ (run P ω s1 j2).pc ∧ _
        by_cases third : j2<t2
        · rw [pcCount j2 (by omega)]; unfold ie ge; omega
        · let j3 := j2-t2
          have split3 : j2=t2+j3 := by dsimp [j3]; omega
          have small : j3<4 := by omega
          rw [split3,forward]; change e ≤ (run P ω s2 j3).pc ∧ _
          rw [zlabels j3 small]; unfold ce ie ge; omega

end BankInsertProof.Entry

namespace BankInsertProof.Actions

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem literalMemory {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (r n : ℕ) (nz : r≠0)
    (pc : s.pc=e) (link : PackedCodeAt P e (packedLiteral r n)) :
    (run P ω s (packedLiteral r n).length).mem=BankWordAction.applyMem (.literal r n) s.mem := by
  let L := packedLiteral r n
  let t := run P ω s L.length
  have frame := (straight ω s link pc (literalWrites r n) L.length le_rfl).2.1
  have val := literalWord P ω r n nz s link pc
  let head : Program := [.sub r r r,.one 0]
  have code : PackedCodeAt P e (head++packedLiteralDigits r n) := link
  have beg := leftCode code
  have op0 : P[e]?=some (.sub r r r) := by simpa [head] using beg 0 (by simp [head])
  have op1 : P[e+1]?=some (.one 0) := by simpa [head] using beg 1 (by simp [head])
  let s1 := s.assign r 0
  let s2 := s1.assign 0 1
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp [step,pc,op0,s1]
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have r2 : run P ω s 2=s2 := by rw [next s 1,r1]; simp only [step,p1,op1,s2]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have small : L.length=2+(packedLiteralDigits r n).length := by simp [L,packedLiteral]; omega
  have zero : t.mem 0=1 := by
    change (run P ω s L.length).mem 0=_
    rw [small,forward,r2]
    have f := (straight ω s2 (rightCode code) p2 (digitWrites r n) _ le_rfl).2.1 0 (by simpa using Ne.symm nz)
    exact f.trans (by simp [s2,Config.assign])
  funext a
  change t.mem a=Function.update (Function.update s.mem 0 1) r (BitVec.ofNat w n) a
  by_cases same : a=r
  · subst a; simpa only [Function.update_self] using val
  · rw [Function.update_of_ne same]; by_cases isZero : a=0
    · subst a; simpa only [Function.update_self] using zero
    · rw [Function.update_of_ne isZero]; exact frame a (by simp [same,isZero])

private theorem single (op : BankWordAction) (valid : op.valid) {w} (P : Program) (e : ℕ)
    (ω : ℕ → BitVec w) (s : Config w) (pc : s.pc=e) (link : PackedCodeAt P e op.emit) :
    (run P ω s op.emit.length).mem=op.applyMem s.mem ∧
    ∀u ≤ op.emit.length,(run P ω s u).pc=e+u := by
  cases op with
  | literal d n =>
    exact ⟨literalMemory P ω s d n valid pc link,fun u hu => (straight ω s link pc (literalWrites d n) u hu).1⟩
  | _ =>
    have l := link 0 (by simp [BankWordAction.emit])
    simp only [Nat.add_zero,BankWordAction.emit,List.getElem?_cons_zero] at l
    constructor
    · change (step P ω s).mem=_
      simp only [step,pc,l,PhysicalBankChanges.wordCopy,BankWordAction.applyMem,Config.assign,BitVec.or_self]
    · intro u hu; change u ≤ 1 at hu
      interval_cases u
      · change s.pc=e+0; simpa only [Nat.add_zero] using pc
      · change (step P ω s).pc=e+1
        simp only [step,pc,l,PhysicalBankChanges.wordCopy,Config.assign]

theorem result : NativeWordActionsSpec := by
  intro ops valid
  induction ops with
  | nil =>
    intro P e w ω s pc _
    refine ⟨rfl,?_⟩
    intro u hu; change u ≤ 0 at hu; obtain rfl : u=0 := by omega
    change s.pc=e+0; simpa only [Nat.add_zero] using pc
  | cons op ops ih =>
    intro P e w ω s pc link
    let X := op.emit
    let Y := BankWordAction.code ops
    have pieces : BankWordAction.code (op::ops)=X++Y := rfl
    rw [pieces] at link ⊢
    let d := run P ω s X.length
    have h := single op (valid _ (by simp)) P e ω s pc (leftCode link)
    have dword : d.mem=op.applyMem s.mem := h.1
    have dpc : d.pc=e+X.length := h.2 _ le_rfl
    have tail := ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)) P (e+X.length) w ω d dpc (rightCode link)
    constructor
    · rw [List.length_append,forward]
      exact tail.1.trans (congrArg (BankWordAction.execute ops) dword)
    · intro u hu; rw [List.length_append] at hu
      by_cases small : u ≤ X.length
      · exact h.2 u small
      · let j := u-X.length
        have uj : u=X.length+j := by dsimp [j]; omega
        have lim : j ≤ Y.length := by omega
        rw [uj,forward]
        simpa only [Nat.add_assoc] using tail.2 j lim

end BankInsertProof.Actions

namespace BankInsertProof.Allocation

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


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

private def headOps (R B : ℕ) : List BankWordAction :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  [.one 0,.add 30 30 0,.copy (row R B) 30,.literal 14 (2*stride),.mul 18 30 14,.store (bucket R B) 18,
   .literal 4 (packedPageField base stride 0 (4*B)),.add 4 4 18,.store 4 (bucket R B),
   .literal 4 (packedPageField base stride 0 2),.add 4 4 18,.one 0,.sub 2 0 0,.sub 2 2 0,.literal 12 8]

private def tile : List BankWordAction := [.store 4 2,.add 4 4 12]
private def paint : ℕ → List BankWordAction | 0 => [] | n+1 => tile++paint n
private def allocationOps (R B : ℕ) : List BankWordAction := headOps R B++paint B

private theorem paintCode (xs : List ℕ) : ∀e,
    (RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit e=
      BankWordAction.code (paint xs.length) := by
  induction xs with
  | nil => intro e; rfl
  | cons a xs ih =>
    intro e
    change [.store 4 2,.add 4 4 12]++(RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit (e+2)=BankWordAction.code (tile++paint xs.length)
    rw [ih]
    simp only [BankWordAction.code,List.flatMap_append]; rfl

private theorem shape (R B e : ℕ) : (allocate R B).emit e=BankWordAction.code (allocationOps R B) := by
  have chunks (site : ℕ) : (RelocatableBankBlock.allBanks B (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12])).emit site=
      BankWordAction.code (paint B) := by unfold RelocatableBankBlock.allBanks; simpa only [List.length_range] using paintCode (List.range B) site
  simp only [allocate,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq]
  rw [chunks]
  simp only [RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil,allocationOps,headOps,
    BankWordAction.code,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,BankWordAction.emit,List.append_assoc]
  rfl

private theorem valid (R B : ℕ) : ∀op∈allocationOps R B,op.valid := by
  have head : ∀ op∈headOps R B,op.valid := by
    intro op h
    simp only [headOps,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [BankWordAction.valid]
  have rest (l : ℕ) : ∀ op∈paint l,op.valid := by
    induction l with
    | zero => simp [paint]
    | succ l ih =>
      intro op mem
      cases List.mem_append.mp mem with
      | inr h => exact ih _ h
      | inl h => simp only [tile,List.mem_cons,List.mem_nil_iff,or_false] at h; rcases h with rfl|rfl <;> simp [BankWordAction.valid]
  intro op mem
  exact (List.mem_append.mp mem).elim (head op) (rest B op)

private theorem paintExec {w : ℕ} (start : ℕ) (large : 32 ≤ start) (v : BitVec w) (count : ℕ) :
    ∀ (i : ℕ) (m : ℕ → BitVec w), m 4=BitVec.ofNat w (start+8*i) → m 2=v → m 12=BitVec.ofNat w 8 →
    (∀j<count,start+8*(i+j)<2^w) →
    let d := BankWordAction.execute (paint count) m
    (∀j<count,d (start+8*(i+j))=v) ∧ (∀a,a≠4 → (∀j<count,a≠start+8*(i+j)) → d a=m a) := by
  induction count with
  | zero =>
    intro i m _ _ _ _
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩
  | succ n ih =>
    intro i m ptr val stepSize bounds
    let pos := start+8*i
    let off := start+8*(i+1)
    let m0 := Function.update m pos v
    let m1 := Function.update m0 4 (BitVec.ofNat w off)
    have fits : pos<2^w := by simpa [pos] using bounds 0 (by omega)
    have big : 32 ≤ pos := by dsimp [pos]; omega
    have pointer : (m 4).toNat=pos := by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    have tileRun : BankWordAction.execute tile m=m1 := by
      have first : (BankWordAction.store 4 2).applyMem m=m0 := by change Function.update m (m 4).toNat (m 2)=_; rw [pointer,val]
      change (BankWordAction.add 4 4 12).applyMem ((BankWordAction.store 4 2).applyMem m)=_
      rw [first]
      change Function.update m0 4 (m0 4+m0 12)=_
      have p4 : m0 4=m 4 := Function.update_of_ne (by omega : 4≠pos) _ _
      have p12 : m0 12=m 12 := Function.update_of_ne (by omega : 12≠pos) _ _
      rw [p4,p12,ptr,stepSize,BitVec.ofNat_add_ofNat]
      have addr : start+8*i+8=off := by dsimp [off]; omega
      rw [addr]
    have m4 : m1 4=BitVec.ofNat w off := Function.update_self ..
    have m2 : m1 2=v := by simpa [m1,m0,Function.update_of_ne (by omega : 2≠pos)] using val
    have m12 : m1 12=BitVec.ofNat w 8 := by simpa [m1,m0,Function.update_of_ne (by omega : 12≠pos)] using stepSize
    have bnd (j : ℕ) (hj : j<n) : start+8*(i+1+j)<2^w := by
      have := bounds (j+1) (by omega); omega
    have tail := ih (i+1) m1 m4 m2 m12 bnd
    have all : BankWordAction.execute (paint (n+1)) m=BankWordAction.execute (paint n) m1 := by
      change List.foldl _ m (tile++paint n)=_; rw [List.foldl_append]; exact congrArg (BankWordAction.execute (paint n)) tileRun
    dsimp only; rw [all]
    constructor
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,tail.2 _ (by omega) (by intro j hj; omega)]
        change m1 pos=v; simp [m1,m0,Function.update_of_ne (by omega : pos≠4)]
      | succ j =>
        have eq : i+(j+1)=i+1+j := by omega
        rw [eq]; exact tail.1 j (by omega)
    · intro a a4 diff
      have aPos : a≠pos := by simpa [pos] using diff 0 (by omega)
      have off' (j : ℕ) (hj : j<n) : a≠start+8*(i+1+j) := by
        have := diff (j+1) (by omega); omega
      rw [tail.2 a a4 off']
      simp [m1,m0,Function.update_of_ne a4,Function.update_of_ne aPos]
private theorem headEffect {w : ℕ} (R B n : ℕ) (mem : ℕ → BitVec w) (hb : 0<B)
    (count : mem 30=BitVec.ofNat w n) (odd : (mem (bucket R B)).toNat%2=1)
    (fit : bankFits (sharedBankGuard R B) w (n+1)) :
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let d := BankWordAction.execute (headOps R B) mem
    let q := (mem (bucket R B)).toNat
    d 30=BitVec.ofNat w (n+1) ∧ d (row R B)=BitVec.ofNat w (n+1) ∧
    (d q).toNat=2*sharedBankStride B*(n+1) ∧ d (F (n+1) (4*B))=mem (bucket R B) ∧
    d 4=BitVec.ofNat w (F (n+1) 2) ∧ d 2= ~~~(0 : BitVec w) ∧ d 12=BitVec.ofNat w 8 ∧
    ∀ a, a∉({0,2,4,12,14,18,30,row R B,q,F (n+1) (4*B)} : Finset ℕ) → d a=mem a := by
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let r := row R B
  let b := bucket R B
  let q := (mem b).toNat
  let H := F (n+1) (4*B)
  let A := F (n+1) 2
  let oh := F 0 (4*B)
  let oa := F 0 2
  let h := 2*stride
  let p := 2*stride*(n+1)
  have fH : 4*B<stride := by dsimp [stride,sharedBankStride]; omega
  have f2 : 2<stride := by dsimp [stride,sharedBankStride]; omega
  have hFit : H<2^w := fieldBound fit (by omega) fH
  have aFit : A<2^w := fieldBound fit (by omega) f2
  have deltaFits : p<2^w := by
    have le : p ≤ H := by dsimp [p,H,F,packedPageField]; nlinarith only [Nat.zero_le base,Nat.zero_le B]
    omega
  have adjH : oh+p=H := by dsimp [oh,p,H,F,packedPageField]; ring
  have adjA : oa+p=A := by dsimp [oa,p,A,F,packedPageField]; ring
  have big (j g : ℕ) : 32 ≤ F j g := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  have even (j g : ℕ) : F j g%2=0 := by simp [F,packedPageField]
  have rbig : 32 ≤ r := big 0 2
  have bbig : 32 ≤ b := big 0 3
  have hbig : 32 ≤ H := big _ _
  have re : r%2=0 := even 0 2
  have be : b%2=0 := even 0 3
  have he : H%2=0 := even _ _
  have qo : q%2=1 := odd
  have rb : r≠b := by dsimp [r,b,row,bucket,packedPageField]; omega
  have hbr : r<H ∧ b<H := by
    have mul := Nat.le_mul_of_pos_right stride (show 0<n+1 by omega)
    dsimp [r,b,row,bucket,H,F,packedPageField,base,stride,sharedBankStride] at *; omega
  have nadd : BitVec.ofNat w n + 1=BitVec.ofNat w (n+1) := BitVec.ofNat_add_ofNat _ 1
  have product : BitVec.ofNat w (n+1)*BitVec.ofNat w h=BitVec.ofNat w p := by
    rw [BitVec.ofNat_mul_ofNat]; congr 1; dsimp [h,p]; ring
  have hv : BitVec.ofNat w oh+BitVec.ofNat w p=BitVec.ofNat w H := by rw [BitVec.ofNat_add_ofNat,adjH]
  have av : BitVec.ofNat w oa+BitVec.ofNat w p=BitVec.ofNat w A := by rw [BitVec.ofNat_add_ofNat,adjA]
  have minus : (0 : BitVec w)-1= ~~~(0 : BitVec w) := by simp [BitVec.neg_one_eq_allOnes]
  let m1 := Function.update mem 0 (1)
  have a1 : (BankWordAction.one 0).applyMem mem=m1 := by
    rfl
  have read2_30 : m1 30 = BitVec.ofNat w n := by
    simp only [m1,Function.update_of_ne (show 30≠0 by omega),count]
  have read2_0 : m1 0 = 1 := by
    simp only [m1,Function.update_self]
  let m2 := Function.update m1 30 (BitVec.ofNat w (n+1))
  have a2 : (BankWordAction.add 30 30 0).applyMem m1=m2 := by
    simp only [BankWordAction.applyMem,read2_30,read2_0,nadd]
    rfl
  have read3_30 : m2 30 = BitVec.ofNat w (n+1) := by
    simp only [m2,Function.update_self]
  let m3 := Function.update m2 r (BitVec.ofNat w (n+1))
  have a3 : (BankWordAction.copy r 30).applyMem m2=m3 := by
    simp only [BankWordAction.applyMem,read3_30]
    rfl
  let m4 := Function.update m3 0 (1)
  let m5 := Function.update m4 14 (BitVec.ofNat w h)
  have a4 : (BankWordAction.literal 14 h).applyMem m3=m5 := by
    rfl
  have read5_30 : m5 30 = BitVec.ofNat w (n+1) := by
    simp only [m5,Function.update_of_ne (show 30≠14 by omega),m4,Function.update_of_ne (show 30≠0 by omega),m3,Function.update_of_ne (show 30≠r by omega),m2,Function.update_self]
  have read5_14 : m5 14 = BitVec.ofNat w h := by
    simp only [m5,Function.update_self]
  let m6 := Function.update m5 18 (BitVec.ofNat w p)
  have a5 : (BankWordAction.mul 18 30 14).applyMem m5=m6 := by
    simp only [BankWordAction.applyMem,read5_30,read5_14,product]
    rfl
  have read6_b : m6 b = mem b := by
    simp only [m6,Function.update_of_ne (show b≠18 by omega),m5,Function.update_of_ne (show b≠14 by omega),m4,Function.update_of_ne (show b≠0 by omega),m3,Function.update_of_ne (show b≠r by omega),m2,Function.update_of_ne (show b≠30 by omega),m1]
  have read6_18 : m6 18 = BitVec.ofNat w p := by
    simp only [m6,Function.update_self]
  let m7 := Function.update m6 q (BitVec.ofNat w p)
  have a6 : (BankWordAction.store b 18).applyMem m6=m7 := by
    simp only [BankWordAction.applyMem,read6_b,read6_18]
    rfl
  let m8 := Function.update m7 0 (1)
  let m9 := Function.update m8 4 (BitVec.ofNat w oh)
  have a7 : (BankWordAction.literal 4 oh).applyMem m7=m9 := by
    rfl
  have read8_4 : m9 4 = BitVec.ofNat w oh := by
    simp only [m9,Function.update_self]
  have read8_18 : m9 18 = BitVec.ofNat w p := by
    simp only [m9,Function.update_of_ne (show 18≠4 by omega),m8,Function.update_of_ne (show 18≠0 by omega),m7,Function.update_of_ne (show 18≠q by omega),m6,Function.update_self]
  let m10 := Function.update m9 4 (BitVec.ofNat w H)
  have a8 : (BankWordAction.add 4 4 18).applyMem m9=m10 := by
    simp only [BankWordAction.applyMem,read8_4,read8_18,hv]
    rfl
  have read9_4 : m10 4 = BitVec.ofNat w H := by
    simp only [m10,Function.update_self]
  have read9_b : m10 b = mem b := by
    simp only [m10,Function.update_of_ne (show b≠4 by omega),m9,m8,Function.update_of_ne (show b≠0 by omega),m7,Function.update_of_ne (show b≠q by omega),m6,Function.update_of_ne (show b≠18 by omega),m5,Function.update_of_ne (show b≠14 by omega),m4,m3,Function.update_of_ne (show b≠r by omega),m2,Function.update_of_ne (show b≠30 by omega),m1]
  let m11 := Function.update m10 H (mem b)
  have a9 : (BankWordAction.store 4 b).applyMem m10=m11 := by
    simp only [BankWordAction.applyMem,read9_4,read9_b,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hFit]
    rfl
  let m12 := Function.update m11 0 (1)
  let m13 := Function.update m12 4 (BitVec.ofNat w oa)
  have a10 : (BankWordAction.literal 4 oa).applyMem m11=m13 := by
    rfl
  have read11_4 : m13 4 = BitVec.ofNat w oa := by
    simp only [m13,Function.update_self]
  have read11_18 : m13 18 = BitVec.ofNat w p := by
    simp only [m13,Function.update_of_ne (show 18≠4 by omega),m12,Function.update_of_ne (show 18≠0 by omega),m11,Function.update_of_ne (show 18≠H by omega),m10,m9,m8,m7,Function.update_of_ne (show 18≠q by omega),m6,Function.update_self]
  let m14 := Function.update m13 4 (BitVec.ofNat w A)
  have a11 : (BankWordAction.add 4 4 18).applyMem m13=m14 := by
    simp only [BankWordAction.applyMem,read11_4,read11_18,av]
    rfl
  let m15 := Function.update m14 0 (1)
  have a12 : (BankWordAction.one 0).applyMem m14=m15 := by
    rfl
  have read13_0 : m15 0 = 1 := by
    simp only [m15,Function.update_self]
  let m16 := Function.update m15 2 (0)
  have a13 : (BankWordAction.sub 2 0 0).applyMem m15=m16 := by
    simp only [BankWordAction.applyMem,read13_0,BitVec.sub_self]
    rfl
  have read14_2 : m16 2 = 0 := by
    simp only [m16,Function.update_self]
  have read14_0 : m16 0 = 1 := by
    simp only [m16,Function.update_of_ne (show 0≠2 by omega),m15,Function.update_self]
  let m17 := Function.update m16 2 (~~~(0:BitVec w))
  have a14 : (BankWordAction.sub 2 2 0).applyMem m16=m17 := by
    simp only [BankWordAction.applyMem,read14_2,read14_0,minus]
    rfl
  let m18 := Function.update m17 0 (1)
  let m19 := Function.update m18 12 (BitVec.ofNat w 8)
  have a15 : (BankWordAction.literal 12 8).applyMem m17=m19 := by
    rfl
  have result : BankWordAction.execute (headOps R B) mem=m19 := by
    change BankWordAction.execute [
      .one 0,.add 30 30 0,.copy r 30,.literal 14 h,.mul 18 30 14,.store b 18,.literal 4 oh,.add 4 4 18,.store 4 b,.literal 4 oa,.add 4 4 18,.one 0,.sub 2 0 0,.sub 2 2 0,.literal 12 8] mem=_
    simp only [BankWordAction.execute,List.foldl_cons,List.foldl_nil,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15]
  dsimp only; rw [result]
  have readEnd_30 : m19 30 = BitVec.ofNat w (n+1) := by
    simp only [m19,Function.update_of_ne (show 30≠12 by omega),m18,Function.update_of_ne (show 30≠0 by omega),m17,Function.update_of_ne (show 30≠2 by omega),m16,m15,m14,Function.update_of_ne (show 30≠4 by omega),m13,m12,m11,Function.update_of_ne (show 30≠H by omega),m10,m9,m8,m7,Function.update_of_ne (show 30≠q by omega),m6,Function.update_of_ne (show 30≠18 by omega),m5,Function.update_of_ne (show 30≠14 by omega),m4,m3,Function.update_of_ne (show 30≠r by omega),m2,Function.update_self]
  have readEnd_r : m19 r = BitVec.ofNat w (n+1) := by
    simp only [m19,Function.update_of_ne (show r≠12 by omega),m18,Function.update_of_ne (show r≠0 by omega),m17,Function.update_of_ne (show r≠2 by omega),m16,m15,m14,Function.update_of_ne (show r≠4 by omega),m13,m12,m11,Function.update_of_ne (show r≠H by omega),m10,m9,m8,m7,Function.update_of_ne (show r≠q by omega),m6,Function.update_of_ne (show r≠18 by omega),m5,Function.update_of_ne (show r≠14 by omega),m4,m3,Function.update_self]
  have readEnd_q : m19 q = BitVec.ofNat w p := by
    simp only [m19,Function.update_of_ne (show q≠12 by omega),m18,Function.update_of_ne (show q≠0 by omega),m17,Function.update_of_ne (show q≠2 by omega),m16,m15,m14,Function.update_of_ne (show q≠4 by omega),m13,m12,m11,Function.update_of_ne (show q≠H by omega),m10,m9,m8,m7,Function.update_self]
  have readEnd_H : m19 H = mem b := by
    simp only [m19,Function.update_of_ne (show H≠12 by omega),m18,Function.update_of_ne (show H≠0 by omega),m17,Function.update_of_ne (show H≠2 by omega),m16,m15,m14,Function.update_of_ne (show H≠4 by omega),m13,m12,m11,Function.update_self]
  have readEnd_4 : m19 4 = BitVec.ofNat w A := by
    simp only [m19,Function.update_of_ne (show 4≠12 by omega),m18,Function.update_of_ne (show 4≠0 by omega),m17,Function.update_of_ne (show 4≠2 by omega),m16,m15,m14,Function.update_self]
  have readEnd_2 : m19 2 = ~~~(0:BitVec w) := by
    simp only [m19,Function.update_of_ne (show 2≠12 by omega),m18,Function.update_of_ne (show 2≠0 by omega),m17,Function.update_self]
  have readEnd_12 : m19 12 = BitVec.ofNat w 8 := by
    simp only [m19,Function.update_self]
  refine ⟨readEnd_30,readEnd_r,?_, readEnd_H,readEnd_4,readEnd_2,readEnd_12,?_⟩
  · change (m19 q).toNat=p; rw [readEnd_q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt deltaFits]
  · intro j hj; change j∉({0,2,4,12,14,18,30,r,q,H}:Finset ℕ) at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    simp only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,Function.update_of_ne (show j≠0 by omega),Function.update_of_ne (show j≠30 by omega),Function.update_of_ne (show j≠r by omega),Function.update_of_ne (show j≠14 by omega),Function.update_of_ne (show j≠18 by omega),Function.update_of_ne (show j≠q by omega),Function.update_of_ne (show j≠4 by omega),Function.update_of_ne (show j≠H by omega),Function.update_of_ne (show j≠2 by omega),Function.update_of_ne (show j≠12 by omega)]
theorem result (hops : NativeWordActionsSpec) : InstalledNewPageSpec := by
  intro R B e w n P ω s
  dsimp only; intro hb pc installed count odd fit
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let a := F (n+1) 2
  let H := F (n+1) (4*B)
  let r := row R B
  let b := bucket R B
  let q := (s.mem b).toNat
  let m := BankWordAction.execute (headOps R B) s.mem
  let out := BankWordAction.execute (paint B) m
  have rest := headEffect R B n s.mem hb count odd fit
  obtain ⟨pages,chosen,disp,header,start,value,stepSize,hframe⟩ := rest
  have big : 32 ≤ a := by dsimp [a,F,base,sharedBankBase,packedPageField]; omega
  have even (j : ℕ) : (a+8*j)%2=0 := by dsimp [a,F,packedPageField]; omega
  have coord (j : ℕ) : a+8*j=F (n+1) (4*j+2) := by dsimp [a,F,packedPageField]; ring
  have range (j : ℕ) (hj : j<B) : a+8*(0+j)<2^w := by
    rw [Nat.zero_add,coord]; apply fieldBound fit (by omega)
    dsimp [stride,sharedBankStride]; omega
  have paintResult := paintExec a big (~~~(0:BitVec w)) B 0 m (by simpa using start) value stepSize range
  simp only [Nat.zero_add] at paintResult
  obtain ⟨lane,keep⟩ := paintResult
  have outs : BankWordAction.execute (allocationOps R B) s.mem=out := by
    change List.foldl _ s.mem (headOps R B++paint B)=_; rw [List.foldl_append]; rfl
  have equal := shape R B e
  have link : PackedCodeAt P e (BankWordAction.code (allocationOps R B)) := equal ▸ installed
  have len : (BankWordAction.code (allocationOps R B)).length=(allocate R B).size := by rw [←equal,(allocate R B).length]
  have result := hops (allocationOps R B) (valid R B) P e w ω s pc link
  rw [len,outs] at result
  obtain ⟨endMem,clock⟩ := result
  rw [endMem]
  have rg : 32 ≤ r ∧ r<a := by
    dsimp [r,row,a,F,base,sharedBankBase,packedPageField]
    have positive : 0<stride*(n+1) := Nat.mul_pos (by dsimp [stride,sharedBankStride]; omega) (by omega)
    omega
  have hbig : 32 ≤ H := by dsimp [H,F,base,sharedBankBase,packedPageField]; omega
  have odd' : q%2=1 := odd
  have notH (j : ℕ) (hj : j<B) : H≠a+8*j := by
    rw [coord]; dsimp [H,F,packedPageField]; omega
  refine ⟨?_,?_,?_,?_,?_,?_,clock⟩
  · exact (keep 30 (by decide) (by intro j hj; omega)).trans pages
  · exact (keep r (by omega) (by intro j hj; omega)).trans chosen
  · have qold : out q=m q := keep q (by omega) (by intro j hj; have := even j; omega)
    exact (congrArg BitVec.toNat qold).trans disp
  · exact (keep H (by omega) notH).trans header
  · intro j hj; change out (F (n+1) (4*j+2))=_; rw [←coord]; exact lane j hj
  · intro x hx untouched
    have x4 : x≠4 := by intro eq; apply hx; simp [eq]
    exact (keep x x4 (fun j hj => by rw [coord]; exact untouched j hj)).trans (hframe x hx)

end BankInsertProof.Allocation

namespace BankInsertProof.FreshLayout

open DynBrooks

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem identifies {pages : List ℕ} {row f q b k : ℕ} (nd : pages.Nodup) (pos : 0 < row)
    (fq : f%4 < 2) (look : pages[row-1]?=some q) (odd : q%2=1) (found : directorySlot k∈pages) :
    (f/4,2*(q/2)+f%4)=(b,k) ↔ row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 := by
  have sk := slot_odd k
  have sh := slot_half k
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp look
  have idx : pages.idxOf q=row-1 := by simpa only [← eq] using nd.idxOf_getElem (row-1) valid
  constructor
  · intro h
    have be := congrArg Prod.fst h
    have ke := congrArg Prod.snd h
    change f/4=b at be
    change 2*(q/2)+f%4=k at ke
    have qm : q=directorySlot k := by omega
    rw [qm] at idx
    exact ⟨by omega,by omega⟩
  · rintro ⟨reg,lane⟩
    have r : row-1=pages.idxOf (directorySlot k) := by omega
    rw [r,List.getElem?_idxOf found] at look
    have qm : directorySlot k=q := Option.some.inj look
    apply Prod.ext <;> dsimp only <;> omega

private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem liveOdd {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages) :
    ∀ q∈pages,q%2=1 := by
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  rw [live.2] at mem
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp mem
  exact eq ▸ slot_odd a.2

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

private theorem image {w B b k : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w) (newCache : ℕ → ℕ) (hb : b<B) (uniq : pages.Nodup) (odds : ∀ q∈pages,q%2=1) (found : directorySlot k∈pages)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B pages (cells.update (b,k) v) (Function.update cache b newCache) j f =
      stableBankField B b k pages (cells.update (b,k) v) v newCache j f (sharedLaneWord B pages cells cache j f) := by
  let i := pages.idxOf (directorySlot k)+1
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let n := pages.length
  have ip : 0 < i := by dsimp [i]; omega
  have inside : i ≤ n := by simpa [i,n] using List.idxOf_lt_length_of_mem found
  have pl : p < 4*B := by dsimp [p]; omega
  have ml : m < 4*B := by dsimp [m]; omega
  have cl : 4*B < c := by dsimp [c,sharedCacheField]; omega
  have pp : p%4<2 := by dsimp [p]; omega
  have mm : m%4=2 := by dsimp [m]; omega
  change _=if j=i ∧ f=p then v else if j=i ∧ f=m then _ else if 0<j ∧ f=c then _ else _
  by_cases out : j=0 ∨ pages.length<j
  · have jp : j≠i := by dsimp [n] at inside; omega
    simp only [sharedLaneWord,if_pos out,jp,false_and,if_false]
    by_cases h : 0<j ∧ f=c
    · have lt : pages.length<j := by omega
      simp only [if_pos h,tournamentCacheWord,if_neg (by omega : ¬ j ≤ pages.length)]
    · rw [if_neg h]
  · have pos : 0<j := by omega
    have le : j ≤ pages.length := by omega
    have idx : j-1<pages.length := by omega
    let bucket := pages[j-1]
    have get : pages[j-1]?=some bucket := List.getElem?_eq_getElem idx
    have odd : bucket%2=1 := odds _ (List.mem_of_getElem? get)
    have matchRow : j=i ↔ bucket=directorySlot k := by
      have atIdx : pages.idxOf bucket=j-1 := uniq.idxOf_getElem (j-1) idx
      constructor
      · intro same
        have atTarget : j-1=pages.idxOf (directorySlot k) := by dsimp [i] at same; omega
        rw [atTarget,List.getElem?_idxOf found] at get
        exact (Option.some.inj get).symm
      · intro h; rw [h] at atIdx; dsimp [i]; omega
    by_cases data : f<4*B
    · have nc : ¬(0<j ∧ f=c) := by omega
      by_cases payload : f%4<2
      · have nm : ¬(j=i ∧ f=m) := by omega
        simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_pos payload,
          Finsupp.update_apply,if_neg nm,if_neg nc]
        exact if_congr (identifies uniq pos payload get odd found) rfl rfl
      · have np : ¬(j=i ∧ f=p) := by omega
        by_cases minField : f%4=2
        · simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_neg payload,if_pos minField,if_neg np,if_neg nc]
          by_cases target : j=i ∧ f=m
          · rw [if_pos target]
            have bank : f/4=b := by dsimp [m] at target; omega
            rw [bank,matchRow.mp target.1]
          · rw [if_neg target]
            have err : f/4≠b ∨ bucket≠directorySlot k := by
              by_cases same : bucket=directorySlot k
              · left; intro bank; apply target; exact ⟨matchRow.mpr same,by dsimp [m]; omega⟩
              · exact Or.inr same
            rw [other_cell cells b k (f/4) bucket v odd err]
        · have nm : ¬(j=i ∧ f=m) := by omega
          simp only [sharedLaneWord,if_neg out,if_pos data,if_neg payload,if_neg minField,if_neg np,if_neg nm,if_neg nc]
    · have np : ¬(j=i ∧ f=p) := by omega
      have nm : ¬(j=i ∧ f=m) := by omega
      by_cases header : f=4*B
      · have nc : ¬(0<j ∧ f=c) := by omega
        simp only [sharedLaneWord,if_neg out,if_neg data,if_pos header,if_neg np,if_neg nm,if_neg nc]
      · have good : f<5*B+1 := hf
        simp only [sharedLaneWord,if_neg out,if_neg data,if_neg header,if_pos good,if_neg np,if_neg nm,pos,true_and]
        by_cases isCache : f=c
        · have bank : f-(4*B+1)=b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_pos isCache,bank,Function.update_self,tournamentCacheWord,if_pos le]
        · have bank : f-(4*B+1)≠b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_neg isCache,Function.update_of_ne bank]

private theorem maxword (w : ℕ) : BitVec.ofNat w (2^w-1)= ~~~(0 : BitVec w) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega : 2^w-1<2^w)]

private theorem absent {w} {cells : (ℕ×ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages)
    {q : ℕ} (odd : q%2=1) (fresh : q∉pages) (a p : ℕ) (h : p<2) : cells (a,2*(q/2)+p)=0 := by
  by_contra nz
  apply fresh; apply List.mem_toFinset.mp; rw [live.2]
  refine Finset.mem_image.mpr ⟨(a,2*(q/2)+p),Finsupp.mem_support_iff.mpr nz,?_⟩
  have x := slot_odd (2*(q/2)+p); have y := slot_half (2*(q/2)+p); dsimp only; omega

private theorem emptyRow {w B : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (live : LiveDirectoryPages cells pages) (q : ℕ) (qodd : q%2=1) (fresh : q∉pages) (j f : ℕ)
    (hf : f<sharedBankStride B) :
    sharedLaneWord B (pages++[q]) cells (freshLeafCache w pages.length cache) j f=
      allocatedBankField B q pages.length j f (sharedLaneWord B pages cells cache j f) := by
  let n := pages.length
  have len : (pages++[q]).length=n+1 := by simp [n]
  have z (a : ℕ) (p : ℕ) (hp : p<2) := absent live qodd fresh a p hp
  have mn (a : ℕ) : bankPageMinimum cells a q=2^w-1 := by
    have e : cells (a,2*(q/2))=0 := by simpa using z a 0 (by decide)
    have o := z a 1 (by decide)
    simp [bankPageMinimum,e,o]
  by_cases newest : j=n+1
  · subst j
    have old : sharedLaneWord B pages cells cache (n+1) f=0 := by simp [sharedLaneWord,n]
    have find : (pages++[q])[n]?=some q := by simp [n]
    have pos : ¬(n+1=0 ∨ (pages++[q]).length<n+1) := by omega
    rw [old,sharedLaneWord,if_neg pos,Nat.add_one_sub_one,find,Option.getD_some]
    unfold allocatedBankField
    by_cases small : f<4*B
    · have hne : ¬(n+1=pages.length+1 ∧ f=4*B) := by omega
      rw [if_pos small,if_neg hne]
      by_cases payload : f%4<2
      · rw [if_pos payload,z _ _ payload,if_neg (by omega)]
      · rw [if_neg payload]; by_cases m : f%4=2
        · rw [if_pos m,if_pos ⟨rfl,small,m⟩,mn,maxword]
        · rw [if_neg m,if_neg (by omega)]
    · rw [if_neg small]
      by_cases hdr : f=4*B
      · rw [if_pos hdr,if_pos ⟨rfl,hdr⟩]
      · have nh : ¬(n+1=pages.length+1 ∧ f=4*B) := by omega
        have nm : ¬(n+1=pages.length+1 ∧ f<4*B ∧ f%4=2) := by omega
        have h : f<5*B+1 := hf
        rw [if_neg hdr,if_pos h,if_neg nh,if_neg nm]
        simp [freshLeafCache,n,maxword]
  · have same := newest
    change j≠pages.length+1 at same
    simp only [allocatedBankField,same,false_and,if_false]
    by_cases out : j=0 ∨ n<j
    · have out' : j=0 ∨ (pages++[q]).length<j := by omega
      rw [sharedLaneWord,if_pos out',sharedLaneWord,if_pos out]
    · have before : j-1<pages.length := by dsimp [n] at out; omega
      have inside : ¬(j=0 ∨ (pages++[q]).length<j) := by omega
      change ¬(j=0 ∨ pages.length<j) at out
      simp only [sharedLaneWord,if_neg out,if_neg inside,List.getElem?_append_left before,freshLeafCache,
        Function.update_of_ne same]

private theorem keysAppend {w} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (a q : ℕ) :
    sharedRowKeys cells (pages++[q]) a=insertedKeys pages.length (sharedRowKeys cells pages a) (bankPageMinimum cells a q) := by
  funext j
  by_cases last : j=pages.length+1
  · subst j; simp [sharedRowKeys,insertedKeys]
  · by_cases zero : j=0
    · subst j; simp [sharedRowKeys,insertedKeys]
    by_cases small : j-1<pages.length
    · simp [sharedRowKeys,insertedKeys,last,zero,List.getElem?_append_left small]
    · have outer : (pages++[q]).length ≤ j-1 := by simp; omega
      simp [sharedRowKeys,insertedKeys,last,zero,List.getElem?_eq_none outer,
        List.getElem?_eq_none (by omega : pages.length ≤ j-1)]

private theorem leafFirst (n : ℕ) (keys cache : ℕ → ℕ) (v max : ℕ) :
    refreshTournament (n+1) (insertedKeys n keys v) (Function.update cache (n+1) max) (n+1)=insertedCache n keys cache v := by
  have path : tournamentPath (n+1)=(n+1)::tournamentPath ((n+1)/2) := by rw [tournamentPath,dif_neg (by omega)]
  have first : bankNodeMin (n+1) (insertedKeys n keys v) (Function.update cache (n+1) max) (n+1)=v := by
    simp [bankNodeMin,insertedKeys,show ¬2*(n+1) ≤ n+1 by omega,show ¬2*(n+1)+1 ≤ n+1 by omega]
  simp only [insertedCache,refreshTournament,path,List.foldl_cons,first,Function.update_idem]

private theorem newCaches {w B : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (old newC : ℕ → ℕ → ℕ)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B L cells newC j f=if 0<j ∧ 4*B<f then tournamentCacheWord w L.length (newC (f-(4*B+1))) j
      else sharedLaneWord B L cells old j f := by
  by_cases c : 0<j ∧ 4*B<f
  · let a := f-(4*B+1)
    have ab : a<B := by dsimp [a,sharedBankStride] at *; omega
    have lane : sharedCacheField B a=f := by dsimp [sharedCacheField,a]; omega
    rw [if_pos c,← lane]; simpa only [sharedCacheField,Nat.add_sub_cancel_left] using cacheWord cells L newC ab c.1
  · rw [if_neg c]
    by_cases zero : j=0
    · simp [sharedLaneWord,zero]
    · have small : f<4*B ∨ f=4*B := by omega
      rcases small with small|eq
      · simp [sharedLaneWord,small]
      · simp [sharedLaneWord,eq]

theorem result : FreshBankLayoutSpec := by
  refine ⟨?_,fun _ _ => newCaches⟩
  intro w B b k cells pages cache v hb live fresh
  let q := directorySlot k
  let L := pages++[q]
  let o := freshLeafCache w pages.length cache
  let after := cells.update (b,k) v
  have found : q∈L := by simp [L]
  have uniq : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨live.1,by simp,?_⟩
    intro a ha b h eq
    obtain rfl : b=q := by simpa using h
    apply fresh
    change q∈pages
    rwa [←eq]
  have odds (a : ℕ) (mem : a∈L) : a%2=1 := by
    rcases List.mem_append.mp mem with old|here
    · exact liveOdd live a old
    · obtain rfl : a=q := by simpa using here
      exact slot_odd k
  have fq : q∉pages := fresh
  have idx : L.idxOf q=pages.length := by simp [L,List.idxOf_append_of_notMem fq]
  refine ⟨emptyRow cells pages cache live q (slot_odd k) fresh,?_,?_⟩
  · intro j f hf
    have h := image cells L o v (o b) hb uniq odds found j f hf
    have same : Function.update o b (o b)=o := by
      funext a; by_cases eq : a=b <;> simp [eq,Function.update_of_ne]
    rw [same] at h; rw [h]; unfold stableBankField; change (if j=L.idxOf q+1 ∧ f=4*b+k%2 then _ else
        if j=L.idxOf q+1 ∧ f=4*b+2 then _ else if 0<j ∧ f=sharedCacheField B b then _ else _)=_
    rw [idx]
    by_cases a : j=pages.length+1 ∧ f=4*b+k%2
    · rw [if_pos a,if_pos a]
    rw [if_neg a,if_neg a]; by_cases m : j=pages.length+1 ∧ f=4*b+2
    · rw [if_pos m,if_pos m]
    rw [if_neg m,if_neg m]; by_cases c : 0<j ∧ f=sharedCacheField B b
    · rw [if_pos c,c.2]; exact (cacheWord cells L o hb c.1).symm
    · rw [if_neg c]
  · intro occupied a
    change refreshTournament _ (sharedRowKeys after L a) (o a) _=afterBankCache B cells pages cache b k v a
    rw [show sharedRowKeys after L a=insertedKeys pages.length (sharedRowKeys after pages a) (bankPageMinimum after a q) from keysAppend _ _ _ _]
    rw [show o a=Function.update (cache a) (pages.length+1) (2^w-1) from rfl,leafFirst]
    simp only [afterBankCache,if_neg fresh,if_pos occupied]
    rfl

end BankInsertProof.FreshLayout

namespace BankInsertProof.PageImage

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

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

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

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

private theorem append_page (pages : List ℕ) (bucket key : ℕ) (fresh : bucket ∉ pages) :
    pageNumber (pages++[bucket]) key = if key=bucket then pages.length+1 else pageNumber pages key := by
  by_cases hk : key=bucket
  · subst key
    simp [pageNumber,List.idxOf_append_of_notMem fresh]
  · by_cases hm : key ∈ pages
    · simp [pageNumber,hk,hm,List.idxOf_append_of_mem hm]
    · simp [pageNumber,hk,hm]

private theorem view {w R B} (d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (cache : ℕ → ℕ → ℕ)
    (cap : bankFits (sharedBankGuard R B) w L.length)
    (support : ∀ b k,cells (b,k)≠0 → directorySlot k∈L)
    (dir : ∀a,a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a)
    (raw : ∀j,0<j → ∀f,f<sharedBankStride B → d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j f)=
      sharedLaneWord B L cells cache j f)
    (sent : ∀ b<B,∀p,p<2 → d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+p))=0) :
    BankPayloadView (sharedBankBase R B) B d cells := by
  intro b hb k _
  let f := 4*b+k%2
  let i := pageNumber L (directorySlot k)
  have hp : k%2 < 2 := Nat.mod_lt _ (by decide)
  have lanes : f < 4*B := by dsimp [f]; omega
  have fl : f < sharedBankStride B := by unfold sharedBankStride; omega
  have addr : payloadAddress d.mem (sharedBankBase R B) b k=
      packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
    rw [payloadAddress,dir _ (slot_odd k),packedPageField,payloadLane]
    dsimp [i,f]; ring
  have il : i ≤ L.length := pbound _ _
  change payloadAddress d.mem (sharedBankBase R B) b k < 2^w ∧ d.mem (payloadAddress d.mem (sharedBankBase R B) b k)=_
  rw [addr]
  refine ⟨fieldBound cap (by omega) fl,?_⟩
  by_cases present : directorySlot k∈L
  · have eq : i=L.idxOf (directorySlot k)+1 := by simp [i,pageNumber,present]
    have nz : i≠0 := by omega
    have rb : f/4=b := by dsimp [f]; omega
    have rp : f%4=k%2 := by dsimp [f]; omega
    rw [raw i (by omega) f fl,sharedLaneWord,if_neg (by omega : ¬(i=0 ∨ L.length < i))]
    simp only [if_pos lanes,
      rb,rp,if_pos hp,eq,Nat.add_one_sub_one,List.getElem?_idxOf present,Option.getD_some,slot_half,Nat.div_add_mod]
  · have z : cells (b,k)=0 := by by_contra v; exact present (support b k v)
    have iz : i=0 := by simp [i,pageNumber,present]
    rw [iz,z]; exact sent b hb _ hp
theorem result (hnew : InstalledNewPageSpec) (hlayout : FreshBankLayoutSpec) : InstalledBankPageImageSpec := by
  intro R B b e w P ω s pre cells st
  dsimp only
  intro hb fresh cap prep pc code
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let n := st.pages.length
  let L := st.pages++[q]
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let r := row R B
  let A := allocate R B
  let d := run P ω pre A.size
  obtain ⟨key,value,_,bucketWord,_,oldCount,_,_,odds,positives,oldFrame⟩ := prep
  have odd : q%2=1 := slot_odd _
  have Bpos : 0<B := by omega
  have hwq : (pre.mem (bucket R B)).toNat=q := bucketWord
  have u := hnew R B e w n P ω pre Bpos pc code (oldCount.trans st.pageWord) (hwq ▸ odd) cap
  change _ ∧ _ ∧ (d.mem (pre.mem (bucket R B)).toNat).toNat=_ ∧ _ at u
  rw [hwq] at u
  obtain ⟨count,rowWord,position,header,mins,frame,clock⟩ := u
  change ∀a,a∉({0,2,4,12,14,18,30,r,q,F (n+1) (4*B)}:Finset ℕ) →
    (∀b<B,a≠F (n+1) (4*b+2)) → d.mem a=pre.mem a at frame
  have low (j f : ℕ) : 32 ≤ F j f := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  have allEven (j f : ℕ) : F j f%2=0 := by simp [F,packedPageField]
  have rsmall : 2<stride ∧ 4*B<stride := by dsimp [stride,sharedBankStride]; omega
  have msmall (a : ℕ) (h : a<B) : 4*a+2<stride := by dsimp [stride,sharedBankStride]; omega
  have rlo : 32 ≤ r := low 0 2
  have re : r%2=0 := allEven 0 2
  have src (a : ℕ) (h : a=6 ∨ a=10) : d.mem a=pre.mem a := by
    apply frame
    · have := low (n+1) (4*B); simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    · intro t _; have := low (n+1) (4*t+2); omega
  have dir (a : ℕ) (h : a%2=1) : (d.mem a).toNat=2*stride*pageNumber L a := by
    rw [show pageNumber L a=(if a=q then n+1 else pageNumber st.pages a) from append_page _ _ _ fresh]
    by_cases same : a=q
    · rw [if_pos same,same]; exact position
    rw [if_neg same]
    have fr : d.mem a=pre.mem a := by
      apply frame
      · have := allEven (n+1) (4*B); simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      · intro t _; have := allEven (n+1) (4*t+2); omega
    rw [fr,odds a h,st.directory a h]
  have preg (j f : ℕ) (hj : 0<j) (hf : f<stride) : pre.mem (F j f)=sharedLaneWord B st.pages cells st.cache j f :=
    (positives j hj f hf).trans (st.arena j f hf)
  have image := (hlayout.1 w B b k cells st.pages st.cache (s.mem 10) hb st.live fresh).1
  have raw (j : ℕ) (hj : 0<j) (f : ℕ) (hf : f<stride) : d.mem (F j f)=sharedLaneWord B L cells (freshLeafCache w n st.cache) j f := by
    rw [image j f hf]
    unfold allocatedBankField
    by_cases hdr : j=n+1 ∧ f=4*B
    · rw [if_pos hdr,hdr.1,hdr.2,header]
      change pre.mem (bucket R B)=BitVec.ofNat w q
      rw [←hwq]; simp
    rw [if_neg hdr]; by_cases m : j=n+1 ∧ f<4*B ∧ f%4=2
    · rw [if_pos m,m.1]
      have eq : f=4*(f/4)+2 := by omega
      conv_lhs => arg 2; arg 2; rw [eq]
      exact mins (f/4) (by omega)
    rw [if_neg m,←preg j f hj hf]
    apply frame
    · have ge := low j f; have ev := allEven j f
      have off : F j f≠r := fun eq => by have := ((sameField hf rsmall.1).mp eq).1; omega
      have noH : F j f≠F (n+1) (4*B) := fun eq => hdr ((sameField hf rsmall.2).mp eq)
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    · intro t ht eq; obtain ⟨x,y⟩ := (sameField hf (msmall t ht)).mp eq; exact m ⟨x,by omega,by omega⟩
  have support (a t : ℕ) (val : cells (a,t)≠0) : directorySlot t∈L := by
    apply List.mem_append_left
    apply List.mem_toFinset.mp
    rw [st.live.2]
    exact Finset.mem_image.mpr ⟨(a,t),Finsupp.mem_support_iff.mpr val,rfl⟩
  have sent (a : ℕ) (ab : a<B) (p : ℕ) (hp : p<2) : d.mem (F 0 (4*a+p))=0 := by
    let f := 4*a+p
    have hf : f<stride := by dsimp [f,stride,sharedBankStride]; omega
    have nf : f≠2 ∧ f≠3 := by dsimp [f]; omega
    have nr : F 0 f≠r := fun eq => nf.1 ((sameField hf rsmall.1).mp eq).2
    have off (g : ℕ) (hg : g<stride) : F 0 f≠F (n+1) g := fun eq => by have := ((sameField hf hg).mp eq).1; omega
    have low0 := low 0 f; have ev := allEven 0 f
    have df : d.mem (F 0 f)=pre.mem (F 0 f) := by
      apply frame
      · have ng := off (4*B) rsmall.2; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      · intro t ht; exact off _ (msmall _ ht)
    have pf : pre.mem (F 0 f)=s.mem (F 0 f) := by
      apply oldFrame
      have sp : 3<stride := by dsimp [stride,sharedBankStride]; omega
      have nt : F 0 f≠bucket R B := fun eq => nf.2 ((sameField hf sp).mp eq).2
      have cr : packedCountReg R b<F 0 f := by dsimp [packedCountReg,packedCoreReg,F,packedPageField,base,sharedBankBase]; omega
      change F 0 f∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,bucket R B}:Finset ℕ)
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    change d.mem (F 0 f)=0
    rw [df,pf,st.arena 0 f hf]; simp [sharedLaneWord]
  have cL : bankFits (sharedBankGuard R B) w L.length := by simpa [L,n] using cap
  exact ⟨(src _ (Or.inl rfl)).trans key,(src _ (Or.inr rfl)).trans value,rowWord,count,dir,raw,
    view d cells L (freshLeafCache w n st.cache) cL support dir raw sent,frame,clock⟩

end BankInsertProof.PageImage

namespace BankInsertProof.FreshArm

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

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0<j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

theorem result (halloc : InstalledBankPageImageSpec) (hput : InstalledBankPayloadSpec)
    (hrepair : InstalledBankRepairAllSpec) (hlayout : FreshBankLayoutSpec) (hplan : SharedBankWritePlanSpec) :
    FreshBankArmSpec := by
  intro R B b e w P ω s pre cells st
  dsimp only; intro hw hb fresh occupied cap prepared pc code
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let v := s.mem 10
  let n := st.pages.length+1
  let L := st.pages++[q]
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let p := 4*b+k%2
  let m := 4*b+2
  let src := row R B
  let after := cells.update (b,k) v
  let old := freshLeafCache w st.pages.length st.cache
  let newC := afterBankCache B cells st.pages st.cache b k v
  let A := allocate R B
  let S := payloadUpdate R B b
  let T := repairAll R B src
  let e1 := e+A.size
  let e2 := e1+S.size
  let C := newArm R B b
  have total : C.size=A.size+S.size+T.size := by
    change A.size+(S.size+(T.size+0))=_
    omega
  have installed : PackedCodeAt P e (A.emit e++(S.emit e1++T.emit e2)) := by
    convert code using 1
    change _ = A.emit e++(S.emit e1++(T.emit e2++[]))
    simp
  have tail' : PackedCodeAt P e1 (S.emit e1++T.emit e2) := by simpa only [A.length] using rightCode installed
  have tCode : PackedCodeAt P e2 (T.emit e2) := by simpa only [S.length] using rightCode tail'
  let a := run P ω pre A.size
  have opened := halloc R B b e w P ω s pre cells st hb fresh cap prepared pc (leftCode installed)
  dsimp only at opened
  change a.mem 6=s.mem 6 ∧ a.mem 10=v ∧ a.mem src=BitVec.ofNat w n ∧ a.mem 30=BitVec.ofNat w n ∧
    (∀j,j%2=1 → (a.mem j).toNat=2*stride*pageNumber L j) ∧
    (∀j,0<j → ∀f,f<stride → a.mem (F j f)=sharedLaneWord B L cells old j f) ∧
    BankPayloadView base B a cells ∧
    (∀j,j∉({0,2,4,12,14,18,30,src,q,F n (4*B)}:Finset ℕ) → (∀t<B,j≠F n (4*t+2)) → a.mem j=pre.mem j) ∧
    ∀u≤A.size,(run P ω pre u).pc=e+u at opened
  obtain ⟨key,value,rowWord,pageWord,directory,raw,payload,allocFrame,allocTime⟩ := opened
  have has : q∈L := by simp [L]
  have missing : q∉st.pages := fresh
  have index : pageNumber L q=n := by simp [pageNumber,has,L,n,List.idxOf_append_of_notMem missing]
  have ln : L.length=n := by simp [L,n]
  have fitsL : bankFits (sharedBankGuard R B) w L.length := ln ▸ cap
  let d := run P ω a S.size
  have updated := hput R B b hb P e1 w ω a cells L (by omega) (allocTime _ le_rfl) (leftCode tail') payload
    (fun j => directory _ (slot_odd j)) (by rw [key]; exact has) fitsL
  dsimp only at updated
  rw [key,value] at updated
  change BankPayloadView base B d after ∧ d.mem (F (pageNumber L q) p)=v ∧
    d.mem (F (pageNumber L q) m)=BitVec.ofNat w (bankPageMinimum after b q) ∧
    (∀i,i≠0 → i≠2 → i≠4 → i≠8 → i≠12 → i≠14 → i≠F (pageNumber L q) p → i≠F (pageNumber L q) m → d.mem i=a.mem i) ∧
    ∀u≤S.size,(run P ω a u).pc=e1+u at updated
  rw [index] at updated
  obtain ⟨_,put,min,putFrame,putTime⟩ := updated
  have fs : 2<stride ∧ 4*B<stride := by dsimp [stride,sharedBankStride]; omega
  have pp : p<stride := by dsimp [p,stride,sharedBankStride]; omega
  have mp : m<stride := by dsimp [m,stride,sharedBankStride]; omega
  have ms (a : ℕ) (ab : a<B) : 4*a+2<stride := by dsimp [stride,sharedBankStride]; omega
  have cs (a : ℕ) (ab : a<B) : sharedCacheField B a<stride := by dsimp [stride,sharedBankStride,sharedCacheField]; omega
  have high (j f : ℕ) : 32 ≤ F j f := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  have even (j f : ℕ) : F j f%2=0 := by simp [F,packedPageField]
  have npos : 0<n := by dsimp [n]; omega
  have eqF (j j' f g : ℕ) (hf : f<stride) (hg : g<stride) : F j f=F j' g ↔ j=j' ∧ f=g := sameField hf hg
  have layout := hlayout.1 w B b k cells st.pages st.cache v hb st.live missing
  have midImage (j : ℕ) (hj : 0<j) (f : ℕ) (hf : f<stride) : d.mem (F j f)=sharedLaneWord B L after old j f := by
    rw [layout.2.1 j f hf]
    change _=if j=n ∧ f=p then v else if j=n ∧ f=m then _ else sharedLaneWord B L cells old j f
    by_cases hit : j=n ∧ f=p
    · rw [if_pos hit,hit.1,hit.2]; exact put
    rw [if_neg hit]; by_cases lh : j=n ∧ f=m
    · rw [if_pos lh,lh.1,lh.2]; exact min
    rw [if_neg lh]
    have big := high j f
    exact (putFrame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun h => hit ((eqF _ _ _ _ hf pp).mp h)) (fun h => lh ((eqF _ _ _ _ hf mp).mp h))).trans (raw j hj f hf)
  have oldBound (b : ℕ) (bh : b<B) (j : ℕ) (jp : 0<j) (jl : j≤n) : old b j<2^w := by
    by_cases eq : j=n
    · change Function.update (st.cache b) n (2^w-1) j<2^w
      rw [eq,Function.update_self]; have := Nat.two_pow_pos w; omega
    · change Function.update (st.cache b) n (2^w-1) j<2^w
      rw [Function.update_of_ne eq]; exact (st.bounded b bh j jp (by dsimp [n] at jl eq; omega)).2
  have bounds := (hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)).2.2.2.2.2.1
  have updL : afterBankPages B cells st.pages b k v=L := by
    change (if q∈st.pages then _ else if bankPageOccupied B after q then _ else _)=L
    rw [if_neg missing,if_pos occupied]
  rw [updL] at bounds
  have keys (b : ℕ) (bh : b<B) (j : ℕ) (jp : 0<j) (jl : j ≤ n) : sharedRowKeys after L b j<2^w ∧
      old b j<2^w ∧ d.mem (F j (4*b+2))=BitVec.ofNat w (sharedRowKeys after L b j) := by
    have le : j ≤ L.length := ln ▸ jl
    exact ⟨(bounds b bh j jp le).1,oldBound b bh j jp jl,(midImage j jp _ (ms b bh)).trans (keyWord after L old bh jp le)⟩
  have caches (b : ℕ) (bh : b<B) (j : ℕ) (jp : 0<j) : d.mem (F j (sharedCacheField B b))=tournamentCacheWord w n (old b) j := by
    rw [←ln]; exact (midImage j jp _ (cs b bh)).trans (cacheWord after L old bh jp)
  have noScratch (i : ℕ) (hi : 28 ≤ i) : i∉installedRepairTemps := by
    simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
  have srcForm : src=F 0 2 := rfl
  have sbig : 32 ≤ src := srcForm ▸ high 0 2
  have srcOff (j : ℕ) (jp : 0<j) (f : ℕ) (hf : f<stride) : src≠F j f :=
    fun h => by rw [srcForm] at h; have z := ((eqF _ _ _ _ fs.1 hf).mp h).1; omega
  have srcOk := (putFrame src (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (srcOff n npos p pp) (srcOff n npos m mp)).trans rowWord
  obtain ⟨t,tBound,tEnd,result,repairFrame,safe⟩ := hrepair R B src e2 w P ω d n n
    (fun b => sharedRowKeys after L b) old hw le_rfl cap (putTime _ le_rfl) srcOk (noScratch src (by omega))
    (fun b hb j h => srcOff j (pathPositive n j h) _ (cs b hb)) tCode keys caches
  let z := run P ω d t
  change z.pc=e2+T.size at tEnd
  change t ≤ T.size+B*(29*(tournamentPath n).length+2) at tBound
  change ∀b<B,∀j,0<j → z.mem (F j (sharedCacheField B b))=tournamentCacheWord w n
    (refreshTournament n (sharedRowKeys after L b) (old b) n) j at result
  change ∀i,i∉installedRepairTemps → (∀b<B,∀j∈tournamentPath n,i≠F j (sharedCacheField B b)) → z.mem i=d.mem i at repairFrame
  have secondFrame (i : ℕ) (off : ∀j,0<j → ∀f,f<stride → i≠F j f) (sr : i∉installedRepairTemps) :
      z.mem i=a.mem i := by
    have rs : i≠0 ∧ i≠2 ∧ i≠4 ∧ i≠8 ∧ i≠12 ∧ i≠14 := by
      simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton] at sr; omega
    exact (repairFrame i sr (fun b bh j h => off j (pathPositive n j h) _ (cs b bh))).trans
      (putFrame i rs.1 rs.2.1 rs.2.2.1 rs.2.2.2.1 rs.2.2.2.2.1 rs.2.2.2.2.2 (off _ npos _ pp) (off _ npos _ mp))
  have finalImage (j : ℕ) (jp : 0<j) (f : ℕ) (hf : f<stride) : z.mem (F j f)=sharedLaneWord B L after newC j f := by
    rw [hlayout.2 w B after L old newC j f hf]
    by_cases gt : 4*B<f
    · rw [if_pos ⟨jp,gt⟩]
      let b' := f-(4*B+1)
      have bh : b'<B := by dsimp [b',stride,sharedBankStride] at *; omega
      have loc : sharedCacheField B b'=f := by dsimp [sharedCacheField,b']; omega
      have h := result b' bh j jp
      rw [loc,layout.2.2 occupied b'] at h
      rw [ln]; exact h
    · rw [if_neg (by omega : ¬(0<j ∧ 4*B<f))]
      have off (b : ℕ) (bh : b<B) (l : ℕ) (_ : l∈tournamentPath n) : F j f≠F l (sharedCacheField B b) := by
        intro eq; have z' := ((eqF _ _ _ _ hf (cs b bh)).mp eq).2; unfold sharedCacheField at z'; omega
      exact (repairFrame _ (noScratch _ (by have := high j f; omega)) off).trans (midImage j jp f hf)
  have combined : run P ω pre (A.size+S.size+t)=z := by rw [forward,forward]
  refine ⟨A.size+S.size+t,?_,?_,?_,?_,?_,?_,?_⟩
  · change _ ≤ C.size+B*(29*(tournamentPath n).length+2); rw [total]; omega
  · rw [combined]; change z.pc=e+C.size; rw [total]; dsimp [e2,e1] at tEnd; omega
  · rw [combined]
    exact (secondFrame 30 (fun j _ f _ => by have := high j f; omega) (noScratch _ (by decide))).trans pageWord
  · intro i odd; rw [combined]
    have o : ∀j,0<j → ∀f,f<stride → i≠F j f := fun j _ f _ => by have := even j f; omega
    have nr : i∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    rw [secondFrame i o nr]; exact directory i odd
  · intro j jp f hf; rw [combined]; exact finalImage j jp f hf
  · intro i hi ev nt ns off; rw [combined,secondFrame i off (noScratch i hi)]
    apply allocFrame
    · have hq := slot_odd k; change q%2=1 at hq
      have zz : i≠F n (4*B) := off n npos (4*B) fs.2
      change i≠src at ns
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    · intro b' h; exact off n npos _ (ms b' h)
  · intro u hu
    change e ≤ (run P ω pre u).pc ∧ (run P ω pre u).pc<e+C.size
    rw [total]
    by_cases early : u<A.size
    · rw [allocTime u (by omega)]; omega
    by_cases middle : u<A.size+S.size
    · have eq : u=A.size+(u-A.size) := by omega
      rw [eq,forward]; change e ≤ (run P ω a (u-A.size)).pc ∧ (run P ω a (u-A.size)).pc<_
      rw [putTime _ (by omega)]; dsimp [e1]; omega
    · have eq : u=(A.size+S.size)+(u-(A.size+S.size)) := by omega
      have inner : u-(A.size+S.size)<t := by omega
      have sp := safe _ inner
      rw [eq,forward,forward]; change e ≤ (run P ω d _).pc ∧ (run P ω d _).pc<_
      change e2 ≤ (run P ω d _).pc ∧ (run P ω d _).pc<e2+T.size at sp
      dsimp [e2,e1] at sp; omega

end BankInsertProof.FreshArm

namespace BankInsertProof.Existing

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

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0<j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

private theorem closeImage {R B b w} (hw : 0<w) (hb : b<B) (himage : StableBankImageSpec)
    (s pre : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (prepared : InsertPrepared R B b s pre cells st) (mid final : ℕ → BitVec w) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let i := st.pages.idxOf q+1
    let v := s.mem 10
    let after := cells.update (b,k) v
    let updated := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let p := 4*b+k%2
    let m := 4*b+2
    let c := sharedCacheField B b
    q∈st.pages → bankPageOccupied B after q=true → bankFits (sharedBankGuard R B) w after.support.card →
    (∀j,0<j → ∀g,g<sharedBankStride B → mid (F j g)=stableBankField B b k st.pages after v updated j g (s.mem (F j g))) →
    (∀a,a∉installedRepairTemps → a≠F i p → a≠F i m → (∀j∈tournamentPath i,a≠F j c) → mid a=pre.mem a) →
    final (row R B)=0 → final (bucket R B)=0 → final (last R B)=0 → final (parent R B)=0 →
    (∀a,a≠row R B → a≠bucket R B → a≠last R B → a≠parent R B → final a=mid a) →
    Nonempty (SharedBankStorage R B w after final) ∧ ∀a<R,final (packedCoreReg a)=s.mem (packedCoreReg a) := by
  dsimp only; intro found occupied cap fields midFrame zR zQ zL zP finFrame
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let after := cells.update (b,k) v
  let updated := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let r := row R B
  let t := bucket R B
  let l := last R B
  let h := parent R B
  obtain ⟨_,_,_,_,size,pages,counts,_,dir,_,prepFrame⟩ := prepared
  have hd (j g : ℕ) : 2*base ≤ F j g := by dsimp [F,packedPageField]; omega
  have ge : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have rge : 2*base ≤ r := hd 0 2
  have tge : 2*base ≤ t := hd 0 3
  have lge : 2*base ≤ l := hd 0 (4*B)
  have hge : 2*base ≤ h := hd 0 (4*B+1)
  have source (a : ℕ) (lo : 28 ≤ a) (up : a<2*base) : final a=pre.mem a := by
    have nd (j g : ℕ) : a≠F j g := by have := hd j g; omega
    have scratch : a∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    exact (finFrame a (by change a≠r; omega) (by change a≠t; omega) (by change a≠l; omega) (by change a≠h; omega)).trans
      (midFrame a scratch (nd i p) (nd i m) (fun j _ => nd j c))
  have even (j g : ℕ) : F j g%2=0 := by simp [F,packedPageField]
  have od (a : ℕ) (odd : a%2=1) : final a=s.mem a := by
    have nd (j g : ℕ) : a≠F j g := by have := even j g; omega
    have scratch : a∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    exact (finFrame a (nd 0 2) (nd 0 3) (nd 0 (4*B)) (nd 0 (4*B+1))).trans
      ((midFrame a scratch (nd i p) (nd i m) (fun j _ => nd j c)).trans (dir a odd))
  have cs (a : ℕ) (ha : a<B) : 32 ≤ packedCountReg R a ∧ packedCountReg R a<2*base := by
    dsimp [base,sharedBankBase,packedCountReg,packedCoreReg]; omega
  have rt : 2<stride ∧ 3<stride ∧ 4*B<stride ∧ 4*B+1<stride := by dsimp [stride,sharedBankStride]; omega
  have Psmall : p<stride := by dsimp [p,stride,sharedBankStride]; omega
  have Msmall : m<stride := by dsimp [m,stride,sharedBankStride]; omega
  have Csmall : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have ip : 0 < i := by dsimp [i]; omega
  have raw (j g : ℕ) (hg : g<stride) : final (F j g)=stableBankField B b k st.pages after v updated j g (s.mem (F j g)) := by
    by_cases zero : j=0
    · subst j
      have orig : s.mem (F 0 g)=0 := by rw [st.arena _ _ hg]; simp [sharedLaneWord]
      have rhs : stableBankField B b k st.pages after v updated 0 g (s.mem (F 0 g))=0 := by
        simp [stableBankField,orig]
      rw [rhs]
      by_cases fr : g=2
      · subst g; exact zR
      by_cases ft : g=3
      · subst g; exact zQ
      by_cases fl : g=4*B
      · subst g; exact zL
      by_cases fh : g=4*B+1
      · subst g; exact zP
      have diff (a : ℕ) (ha : a<stride) (other : g≠a) : F 0 g≠F 0 a := fun e => other ((sameField hg ha).mp e).2
      have low := hd 0 g
      have scratch : F 0 g∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
      have later (a j : ℕ) (ha : a<stride) (jpos : 0<j) : F 0 g≠F j a := by
        intro eq; have z := ((sameField hg ha).mp eq).1; omega
      have untouched : pre.mem (F 0 g)=s.mem (F 0 g) := by
        apply prepFrame; change F 0 g∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
        have ar : F 0 g≠r := diff 2 rt.1 fr
        have at' : F 0 g≠t := diff 3 rt.2.1 ft
        have countBound := cs b hb
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      exact (finFrame (F 0 g) (diff _ rt.1 fr) (diff _ rt.2.1 ft) (diff _ rt.2.2.1 fl) (diff _ rt.2.2.2 fh)).trans
        ((midFrame _ scratch (later p i Psmall ip) (later m i Msmall ip)
          (fun j mem => later c j Csmall (pathPositive i j mem))).trans (untouched.trans orig))
    · have off (a : ℕ) (ha : a<stride) : F j g≠F 0 a := fun eq => zero ((sameField hg ha).mp eq).1
      exact (finFrame _ (off _ rt.1) (off _ rt.2.1) (off _ rt.2.2.1) (off _ rt.2.2.2)).trans (fields j (by omega) g hg)
  refine ⟨himage.2 R B w cells s.mem st b k v final hw hb (s.mem 6).isLt found occupied cap
    ((source 28 (by decide) (by omega)).trans size) ((source 30 (by decide) (by omega)).trans pages)
    (fun a ha => (source _ (by have := (cs a ha).1; omega) (cs a ha).2).trans (counts a ha)) od raw,?_⟩
  intro a ha
  have bounds : 32 ≤ packedCoreReg a ∧ packedCoreReg a < packedCountReg R b := by dsimp [packedCoreReg,packedCountReg]; omega
  have bc := cs b hb
  apply (source _ (by omega) (by omega)).trans; apply prepFrame
  change packedCoreReg a∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
  simp only [Finset.mem_insert,Finset.mem_singleton]; omega
private theorem codeLength (R B b e done : ℕ) :
    (code R B true b e done).length=(PhysicalBankChanges.guard R B).size+(identify R B).size+
      (counterUpdate R b true).size+4+(existingArm R B b).size+1+(newArm R B b).size+5 := by
  rw [code,(chunk R B true b done).length]
  change ((PhysicalBankChanges.guard R B).size+((identify R B).size+((counterUpdate R b true).size+
    ((3+(2+(existingArm R B b).size+(newArm R B b).size))+0))))+5=_
  omega

private theorem ticks {R B b e done : ℕ} (hb : b<B) (t0 t1 i M : ℕ) (hi : i ≤ M)
    (time0 : t0 ≤ (PhysicalBankChanges.guard R B).size+(identify R B).size+(counterUpdate R b true).size+4)
    (time1 : t1 ≤ (existingArm R B b).size+29*(tournamentPath i).length+2) :
    ((t0+t1+1+5:ℕ):ℝ) ≤ timeFactor R B*((Nat.clog 2 (M+2):ℝ)+1) := by
  let L := Nat.clog 2 (M+2)
  have room := Nat.le_pow_clog (b:=2) (by decide) (M+2)
  have path : (tournamentPath i).length ≤ L := path_bound L i (by dsimp [L]; omega)
  have prog := codeBound R B true b e done hb
  rw [codeLength] at prog
  let H := 10*(B+1)*(span R B+1)
  have a : 10*(span R B+1) ≤ H := Nat.mul_le_mul_right _ (show 10 ≤ 10*(B+1) by omega)
  have hl : 29 ≤ H := by omega
  have hs : span R B+2 ≤ H := by omega
  have bump := Nat.mul_le_mul_right L hl
  have cost : t0+t1+1+5 ≤ H*(L+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  change ((t0+t1+1+5:ℕ):ℝ) ≤ (H:ℝ)*((L:ℝ)+1)
  exact_mod_cast cost

theorem result (hentry : InstalledInsertEntrySpec) (harm : StableBankArmSpec) (hmeta : InstalledBankMetadataSpec)
    (himage : StableBankImageSpec) (hplan : SharedBankWritePlanSpec) (R B : ℕ) : SuccessfulInsertCase R B true := by
  intro b hb P e done w ω s cells st
  dsimp only; intro hw pc codeAt old value cap chosen
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let after := cells.update (b,k) v
  let E := existingEntry R B b e
  let J := insertJoin R B b e
  let X := existingArm R B b
  let S := (code R B true b e done).length
  have found : q∈st.pages := of_decide_eq_true chosen
  have occupied : bankPageOccupied B after q=true := by
    have plan := hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)
    apply plan.2.2.1.mpr
    have nz : (cells.update (b,k) v) (b,k)≠0 := by simpa only [Finsupp.update_apply,if_pos rfl,if_true] using value
    exact Finset.mem_image.mpr ⟨(b,k),Finsupp.mem_support_iff.mpr nz,rfl⟩
  have first := hentry R B b e done w P ω s cells st hw hb pc codeAt old value cap
  obtain ⟨armAt,skip,_,finishAt,t0,time0,zeroPC,prepared,early⟩ := first
  let pre := run P ω s t0
  have prepPC : pre.pc=E := by change pre.pc=(if q∈st.pages then E else newEntry R B b e) at zeroPC; rwa [if_pos found] at zeroPC
  have key : pre.mem 6=s.mem 6 := prepared.1
  have val : pre.mem 10=s.mem 10 := prepared.2.1
  have arg : pre.mem (row R B)=BitVec.ofNat w i := by
    have idx : pageNumber st.pages q=i := by simp [pageNumber,found,i]
    exact prepared.2.2.1.trans (congrArg (BitVec.ofNat w) idx)
  have view := prepared.2.2.2.2.2.2.2.1
  have dirs := prepared.2.2.2.2.2.2.2.2.1
  have arena := prepared.2.2.2.2.2.2.2.2.2.1
  have arm := harm R B b E w P ω pre cells s.mem st
  dsimp only at arm; rw [key,val] at arm
  obtain ⟨t1,time1,armPC,fields,frame,during⟩ := arm hw hb prepPC armAt found occupied arg view dirs arena
  let post := run P ω pre t1
  let jumped : Config w := {post with pc:=J}
  have jmp : step P ω post=jumped := by
    have label : post.pc=E+X.size := armPC
    change P[E+X.size]?=some (.jmp J) at skip
    simp only [step,label,skip,jumped]
  have closing := hmeta.2.2 R B J done w P ω jumped rfl finishAt
  obtain ⟨donePC,rowZero,bucketZero,lastZero,parentZero,clearFrame,late⟩ := closing
  let final := run P ω jumped 5
  have finalRun : run P ω s (t0+t1+1+5)=final := by
    rw [forward,forward,forward]; change run P ω (step P ω post) 5=final; rw [jmp]
  have image := closeImage (by omega) hb himage s pre cells st prepared post.mem final.mem
    found occupied cap fields frame rowZero bucketZero lastZero parentZero clearFrame
  have digits : e+S=J+5 := by
    dsimp [S,J]; rw [codeLength]; unfold insertJoin newEntry existingEntry; omega
  have body : E+X.size+1 ≤ J := by dsimp [E,X,J,insertJoin,newEntry]; omega
  have e0 : e ≤ E := by dsimp [E,existingEntry]; omega
  refine ⟨t0+t1+1+5,by omega,?_,?_,?_,?_,?_⟩
  · rw [finalRun]; exact donePC
  · rw [finalRun]; exact image.1
  · rw [finalRun]; exact image.2
  · intro j hj
    change e ≤ (run P ω s j).pc ∧ (run P ω s j).pc<e+S
    by_cases h0 : j<t0
    · obtain ⟨lo,up⟩ := early j h0; change (run P ω s j).pc<E at up; exact ⟨lo,by omega⟩
    · let j1 := j-t0
      have eq1 : j=t0+j1 := by dsimp [j1]; omega
      rw [eq1,forward]; change e ≤ (run P ω pre j1).pc ∧ (run P ω pre j1).pc<e+S
      by_cases h1 : j1<t1
      · obtain ⟨lo,up⟩ := during j1 h1; change (run P ω pre j1).pc<E+X.size at up; exact ⟨e0.trans lo,by omega⟩
      · let j2 := j1-t1
        have eq2 : j1=t1+j2 := by dsimp [j2]; omega
        rw [eq2,forward]; change e ≤ (run P ω post j2).pc ∧ (run P ω post j2).pc<e+S
        by_cases jump : j2=0
        · rw [jump]; change e ≤ post.pc ∧ post.pc<e+S; have reached : post.pc=E+X.size := armPC; omega
        · let j3 := j2-1
          have eq3 : j2=1+j3 := by dsimp [j3]; omega
          have l3 : j3<5 := by omega
          rw [eq3,forward]; change e ≤ (run P ω (step P ω post) j3).pc ∧ (run P ω (step P ω post) j3).pc<e+S
          rw [jmp,late j3 l3]; omega
  · have il : i ≤ st.pages.length := by dsimp [i]; exact List.idxOf_lt_length_of_mem found
    have ns := nbound st.live
    have lim : i ≤ max cells.support.card after.support.card := il.trans (ns.trans (le_max_left _ _))
    exact ticks (e:=e) (done:=done) hb t0 t1 i _ lim time0 time1

end BankInsertProof.Existing

namespace BankInsertProof.Fresh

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

theorem result (hentry : InstalledInsertEntrySpec) (hpayload : InstalledBankPayloadSpec)
    (hrepair : InstalledBankRepairAllSpec) (hmeta : InstalledBankMetadataSpec)
    (hplan : SharedBankWritePlanSpec) (_hopen : PackedPageAllocationSpec) (R B : ℕ) :
    SuccessfulInsertCase R B false := by
  have layout := BankInsertProof.FreshLayout.result
  have opening := BankInsertProof.Allocation.result BankInsertProof.Actions.result
  have image := BankInsertProof.PageImage.result opening layout
  have arm := BankInsertProof.FreshArm.result image hpayload hrepair layout hplan
  exact closeFresh hentry arm hmeta hplan R B

end BankInsertProof.Fresh

open DynBrooks
open DynBrooks.PhysicalBankChanges

theorem solution (hput : PackedPutSpec) (hrepair : TournamentRepairRAMSpec) (hopen : PackedPageAllocationSpec)
    (hstorage : SharedBankStorageSpec) (hminimum : RawBankPageMinimumSpec) (hplan : SharedBankWritePlanSpec) :
    ∀ R B, Executes R B true := by
  intro R B
  have guard := BankInsertProof.Guard.result
  have metadata := BankInsertProof.Metadata.result
  have branches := BankInsertProof.Branches.result
  have entry := BankInsertProof.Entry.result guard metadata branches hstorage hplan
  have payload := BankInsertProof.Payload.result hput hminimum
  have repair := BankInsertProof.Repair.result hrepair
  have allRepair := BankInsertProof.AllRepair.result repair
  have image := BankInsertProof.StableImage.result hplan
  have arm := BankInsertProof.ExistingArm.result payload repair image hplan
  have existing := BankInsertProof.Existing.result entry arm metadata image hplan R B
  have fresh := BankInsertProof.Fresh.result entry payload allRepair metadata hplan hopen R B
  apply BankInsertProof.Accounting.result guard hstorage
  intro b hb P e done w ω s cells hw pc st link _
  dsimp only; intro _ mode cap
  have grow : cells (b,(s.mem 6).toNat)=0 ∧ s.mem 10≠0 := mode
  by_cases found : directorySlot (s.mem 6).toNat∈st.pages
  · exact existing b hb P e done w ω s cells st hw pc link grow.1 grow.2 cap (decide_eq_true found)
  · exact fresh b hb P e done w ω s cells st hw pc link grow.1 grow.2 cap (decide_eq_false found)
