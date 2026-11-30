-- Prove2me | solution 1 for RandomDimReduction.Channel.HookContent.algorithm_validity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:33.273138+00:00
-- url     : https://prove2.me/submissions/f484f657-ff47-4a8c-a5eb-19a5fb30779e

import Mathlib
import Definitions.hex_1a.hex_6a.Def_RDR_HookContent_Core
-- Self-contained proof of RandomDimReduction.Channel.RTP_efficient.
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false
-- BEGIN Solutions.BooleanPrograms
section p2mFlat_Solutions_BooleanPrograms
/- Adapted from the accepted proof of QAlgorithms.gf2_nullvector_circuit,
submission 63bb1527-8a3c-4873-a725-6590f479b916. -/
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
@[simp] lemma bool_false : false = (0 : Bool) := rfl
@[simp] lemma bool_true : true = (1 : Bool) := rfl
end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanPrograms
-- END Solutions.BooleanPrograms
attribute [-simp] RandomDimReduction.Channel.BooleanPrograms.bool_false RandomDimReduction.Channel.BooleanPrograms.bool_true
-- BEGIN Solutions.HookGridColumnOrder
section p2mFlat_Solutions_HookGridColumnOrder
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma cellCode_bound {B : ℕ} (c : HookGrid B) : cellCode c < B*B := by
  exact (finProdFinEquiv (c.2,c.1)).isLt
lemma cellCode_codeCell {B : ℕ} (i : Fin (B*B)) : cellCode (codeCell i)=i.val := by
  change (finProdFinEquiv (finProdFinEquiv.symm i)).val=i.val
  rw [Equiv.apply_symm_apply]
lemma codeCell_cellCode {B : ℕ} (c : HookGrid B) : codeCell ⟨cellCode c,cellCode_bound c⟩=c := by
  change ((finProdFinEquiv.symm (finProdFinEquiv (c.2,c.1))).2,
    (finProdFinEquiv.symm (finProdFinEquiv (c.2,c.1))).1)=c
  rw [Equiv.symm_apply_apply]
lemma cellCode_injective (B : ℕ) : Function.Injective (@cellCode B) := by
  intro c d he
  have hh : (⟨cellCode c,cellCode_bound c⟩ : Fin (B*B))=⟨cellCode d,cellCode_bound d⟩:=Fin.ext he
  have hv:=congrArg codeCell hh
  simpa only [codeCell_cellCode] using hv
lemma cellCode_mono {B : ℕ} {a b : HookGrid B} (h : a ≤ b) : cellCode a ≤ cellCode b := by
  change a.1.val+B*a.2.val ≤ b.1.val+B*b.2.val
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_left B h.2)
lemma cellCode_row_strict {B : ℕ} {a b : HookGrid B} (hr : a.1=b.1) (hc : a.2.val < b.2.val) :
    cellCode a < cellCode b := by
  have hB : 0 < B:=Nat.zero_le a.1.val |>.trans_lt a.1.isLt
  change a.1.val+B*a.2.val < b.1.val+B*b.2.val
  rw [hr]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hc hB) _
lemma cellCode_col_strict {B : ℕ} {a b : HookGrid B} (hc : a.2=b.2) (hr : a.1.val < b.1.val) :
    cellCode a < cellCode b := by
  change a.1.val+B*a.2.val < b.1.val+B*b.2.val
  rw [hc]
  exact Nat.add_lt_add_right hr _
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookGridColumnOrder
-- END Solutions.HookGridColumnOrder
-- BEGIN Solutions.BoundedIncreasingIteration
section p2mFlat_Solutions_BoundedIncreasingIteration
set_option autoImplicit false
namespace RandomDimReduction.Channel
/-- An iteration that stays fixed or increases a bounded integer potential
must reach a fixed point within the common potential bound. -/
lemma iterate_fixed_of_bounded_increase {X : Type} (f : X → X) (potential : X → ℕ) (M : ℕ)
    (hbound : ∀ x,potential x < M)
    (hstep : ∀ x,f x=x ∨ potential (f x)=potential x+1) (x : X) :
    f ((f^[M]) x)=(f^[M]) x := by
  have hg : ∀ n : ℕ,f ((f^[n]) x)≠(f^[n]) x → n ≤ potential ((f^[n]) x) := by
    intro n
    induction n with
    | zero=>intro _;exact Nat.zero_le _
    | succ n ih=>
      intro hn
      have hp : f ((f^[n]) x)≠(f^[n]) x := by
        intro he
        have hi : (f^[n+1]) x=(f^[n]) x:=by rw [Function.iterate_succ_apply',he]
        exact hn (by rw [hi,he])
      have hprev:=ih hp
      have hinc : potential (f ((f^[n]) x))=potential ((f^[n]) x)+1:=
        (hstep ((f^[n]) x)).resolve_left hp
      rw [Function.iterate_succ_apply',hinc]
      omega
  by_contra hh
  have hlo:=hg M hh
  have hhi:=hbound ((f^[M]) x)
  omega
end RandomDimReduction.Channel
end p2mFlat_Solutions_BoundedIncreasingIteration
-- END Solutions.BoundedIncreasingIteration
-- BEGIN Solutions.HookContentJTMoves
section p2mFlat_Solutions_HookContentJTMoves
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma rightCell_spec {B : ℕ} {c d : HookGrid B} (he : rightCell c=some d) :
    d.1=c.1 ∧ d.2.val=c.2.val+1 := by
  unfold rightCell at he
  split_ifs at he with h
  · have hd:=Option.some.inj he
    cases hd
    exact ⟨rfl,rfl⟩
lemma downCell_spec {B : ℕ} {c d : HookGrid B} (he : downCell c=some d) :
    d.1.val=c.1.val+1 ∧ d.2=c.2 := by
  unfold downCell at he
  split_ifs at he with h
  · have hd:=Option.some.inj he
    cases hd
    exact ⟨rfl,rfl⟩
/-- The completed step either stops or performs one of the source's two
local moves. This elementary relation omits the branching inequalities. -/
inductive StepResult {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) : JTState B → Prop
  | fixed : StepResult grid state state
  | right (d : HookGrid B) (hd : rightCell state.2=some d) (hg : grid d=true) :
      StepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d+1)) d (state.1 state.2),d)
  | down (d : HookGrid B) (hd : downCell state.2=some d) (hg : grid d=true) :
      StepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d)
lemma jtStep_result {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) :
    StepResult grid state (jtStep grid state) := by
  unfold jtStep
  dsimp only
  split_ifs with hs hdir
  · exact .fixed
  · cases hr : rightCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [hg,cond_false];exact .fixed
      | true=>simp only [hg,cond_true];exact .right d hr hg
  · cases hd : downCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [hg,cond_false];exact .fixed
      | true=>simp only [hg,cond_true];exact .down d hd hg
def cellRank {B : ℕ} (state : JTState B) : ℕ:=state.2.1.val+state.2.2.val
lemma jtStep_rank {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) :
    jtStep grid state=state ∨ cellRank (jtStep grid state)=cellRank state+1 := by
  have hout:=jtStep_result grid state
  generalize he : jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact Or.inl rfl
  | right d hd hg=>
    right
    have hh:=rightCell_spec hd
    dsimp only [cellRank]
    rw [hh.1,hh.2]
    omega
  | down d hd hg=>
    right
    have hh:=downCell_spec hd
    dsimp only [cellRank]
    rw [hh.1,hh.2]
    omega
lemma jtStep_present {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) (hs : grid state.2=true) :
    grid (jtStep grid state).2=true := by
  have hout:=jtStep_result grid state
  generalize he : jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hs
  | right d hd hg=>exact hg
  | down d hd hg=>exact hg
lemma jtRun_fixed {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B) :
    jtStep grid (jtRun grid T start)=jtRun grid T start := by
  apply iterate_fixed_of_bounded_increase (jtStep grid) cellRank (2*B)
  · intro state
    have hr:=state.2.1.isLt
    have hc:=state.2.2.isLt
    dsimp only [cellRank]
    omega
  · exact jtStep_rank grid
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTMoves
-- END Solutions.HookContentJTMoves
-- BEGIN Solutions.HookContentShiftedEntries
section p2mFlat_Solutions_HookContentShiftedEntries
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma rightCell_content {B : ℕ} {c d : HookGrid B} (hd : rightCell c=some d) :
    cellContent d=cellContent c+1 := by
  obtain ⟨hr,hc⟩:=rightCell_spec hd
  simp only [cellContent,hr,hc,Nat.cast_add,Nat.cast_one]
  omega
lemma downCell_content {B : ℕ} {c d : HookGrid B} (hd : downCell c=some d) :
    cellContent d=cellContent c-1 := by
  obtain ⟨hr,hc⟩:=downCell_spec hd
  simp only [cellContent,hr,hc,Nat.cast_add,Nat.cast_one]
  omega
lemma rightCell_ne {B : ℕ} {c d : HookGrid B} (hd : rightCell c=some d) : c≠d := by
  intro he
  have hh:=rightCell_spec hd
  have hv:=congrArg (fun z : HookGrid B=>z.2.val) he
  omega
lemma downCell_ne {B : ℕ} {c d : HookGrid B} (hd : downCell c=some d) : c≠d := by
  intro he
  have hh:=downCell_spec hd
  have hv:=congrArg (fun z : HookGrid B=>z.1.val) he
  omega
/-- After adding cell contents, ordinary entries undergo an unmodified
jeu-de-taquin slide. Only the moving special entry changes its shifted value. -/
lemma rightMove_shifted {B : ℕ} (T : Filling B) {c d : HookGrid B} (hd : rightCell c=some d) :
    let U:=Function.update (Function.update T c (T d+1)) d (T c)
    shiftedFilling U c=shiftedFilling T d ∧ shiftedFilling U d=shiftedFilling T c+1 := by
  dsimp only [shiftedFilling]
  rw [Function.update_of_ne (rightCell_ne hd),Function.update_self,Function.update_self]
  have hc:=rightCell_content hd
  constructor <;> omega
lemma downMove_shifted {B : ℕ} (T : Filling B) {c d : HookGrid B} (hd : downCell c=some d) :
    let U:=Function.update (Function.update T c (T d-1)) d (T c)
    shiftedFilling U c=shiftedFilling T d ∧ shiftedFilling U d=shiftedFilling T c-1 := by
  dsimp only [shiftedFilling]
  rw [Function.update_of_ne (downCell_ne hd),Function.update_self,Function.update_self]
  have hc:=downCell_content hd
  constructor <;> omega
lemma jtChoice_shifted {B : ℕ} (T : Filling B) {c d e : HookGrid B}
    (hd : rightCell c=some d) (he : downCell c=some e) :
    T d+1 < T e ↔ shiftedFilling T d ≤ shiftedFilling T e := by
  have hdc:=rightCell_content hd
  have hec:=downCell_content he
  dsimp only [shiftedFilling]
  omega
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentShiftedEntries
-- END Solutions.HookContentShiftedEntries
-- BEGIN Solutions.HoleTableauGeometry
section p2mFlat_Solutions_HoleTableauGeometry
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
/-- Order-convex cell regions include all skew Young diagrams. -/
def RegionConvex {B : ℕ} (P : Set (HookGrid B)) : Prop :=
  ∀ a b z : HookGrid B,a∈P → b∈P → a ≤ z → z ≤ b → z∈P
/-- Shifted tableaux are strict along rows and weak along columns. A hole
is excluded from both ends of every comparison. -/
def HoleOrdered {B : ℕ} (P : Set (HookGrid B)) (A : Filling B) (hole : HookGrid B) : Prop :=
  (∀ a b : HookGrid B,a∈P → b∈P → a≠hole → b≠hole → a.1=b.1 → a.2.val < b.2.val → A a < A b) ∧
  (∀ a b : HookGrid B,a∈P → b∈P → a≠hole → b≠hole → a.2=b.2 → a.1.val < b.1.val → A a ≤ A b)
lemma holeOrdered_row_le {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {hole : HookGrid B}
    (h : HoleOrdered P A hole) {a b : HookGrid B} (ha : a∈P) (hb : b∈P) (han : a≠hole) (hbn : b≠hole)
    (hr : a.1=b.1) (hc : a.2.val ≤ b.2.val) : A a ≤ A b := by
  by_cases he : a.2=b.2
  · have hh : a=b:=Prod.ext hr he
    rw [hh]
  · have hlt : a.2.val < b.2.val:=lt_of_le_of_ne hc (fun hh=>he (Fin.ext hh))
    exact (h.1 a b ha hb han hbn hr hlt).le
lemma holeOrdered_col_le {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {hole : HookGrid B}
    (h : HoleOrdered P A hole) {a b : HookGrid B} (ha : a∈P) (hb : b∈P) (han : a≠hole) (hbn : b≠hole)
    (hc : a.2=b.2) (hr : a.1.val ≤ b.1.val) : A a ≤ A b := by
  by_cases he : a.1=b.1
  · have hh : a=b:=Prod.ext he hc
    rw [hh]
  · have hlt : a.1.val < b.1.val:=lt_of_le_of_ne hr (fun hh=>he (Fin.ext hh))
    exact h.2 a b ha hb han hbn hc hlt
/-- The right neighbor's value is below every cell beneath the hole when
it was the selected smaller neighbor. -/
lemma rightSlide_below {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : rightCell c=some d)
    (hchoice : ∀ e : HookGrid B,downCell c=some e → e∈P → A d ≤ A e)
    (b : HookGrid B) (hb : b∈P) (hcol : c.2=b.2) (hrow : c.1.val < b.1.val) : A d ≤ A b := by
  let e : HookGrid B:=(⟨c.1.val+1,by have hbb:=b.1.isLt;omega⟩,c.2)
  have hce : c ≤ e:=⟨by change c.1.val ≤ c.1.val+1;omega,le_rfl⟩
  have heb : e ≤ b:=⟨by change c.1.val+1 ≤ b.1.val;omega,hcol.le⟩
  have heP : e∈P:=hP c b e hc hb hce heb
  have hed : downCell c=some e := by
    unfold downCell
    rw [dif_pos (by have hbb:=b.1.isLt;omega)]
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;dsimp only [e] at hv;omega
  have hbn : b≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;omega
  exact (hchoice e hed heP).trans (holeOrdered_col_le ho heP hb hen hbn hcol heb.1)
/-- Every cell above the hole is below the right neighbor's value. -/
lemma rightSlide_above {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : rightCell c=some d)
    (a : HookGrid B) (ha : a∈P) (hcol : a.2=c.2) (hrow : a.1.val < c.1.val) : A a ≤ A d := by
  obtain ⟨hdr,hdc⟩:=rightCell_spec hd
  let e : HookGrid B:=(a.1,d.2)
  have hae : a ≤ e:=⟨le_rfl,by change a.2.val ≤ d.2.val;have hh:=congrArg Fin.val hcol;omega⟩
  have hed : e ≤ d:=⟨by change a.1.val ≤ d.1.val;have hh:=congrArg Fin.val hdr;omega,le_rfl⟩
  have heP : e∈P:=hP a d e ha hdp hae hed
  have han : a≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;omega
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;dsimp only [e] at hv;omega
  have hdn : d≠c:=Ne.symm (rightCell_ne hd)
  have hrowae : a.2.val < e.2.val:=by dsimp only [e];have hh:=congrArg Fin.val hcol;omega
  exact (ho.1 a e ha heP han hen rfl hrowae).le.trans
    (holeOrdered_col_le ho heP hdp hen hdn rfl hed.1)
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauGeometry
-- END Solutions.HoleTableauGeometry
-- BEGIN Solutions.HoleTableauDownGeometry
section p2mFlat_Solutions_HoleTableauDownGeometry
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
/-- A selected bottom neighbor is strictly below every value right of
the hole; strictness reflects that ties are resolved toward the right. -/
lemma downSlide_right {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : downCell c=some d)
    (hchoice : ∀ e : HookGrid B,rightCell c=some e → e∈P → A d < A e)
    (b : HookGrid B) (hb : b∈P) (hrow : c.1=b.1) (hcol : c.2.val < b.2.val) : A d < A b := by
  let e : HookGrid B:=(c.1,⟨c.2.val+1,by have hbb:=b.2.isLt;omega⟩)
  have hce : c ≤ e:=⟨le_rfl,by change c.2.val ≤ c.2.val+1;omega⟩
  have heb : e ≤ b:=⟨hrow.le,by change c.2.val+1 ≤ b.2.val;omega⟩
  have heP : e∈P:=hP c b e hc hb hce heb
  have hed : rightCell c=some e := by
    unfold rightCell
    rw [dif_pos (by have hbb:=b.2.isLt;omega)]
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;dsimp only [e] at hv;omega
  have hbn : b≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;omega
  exact (hchoice e hed heP).trans_le (holeOrdered_row_le ho heP hb hen hbn hrow heb.2)
lemma downSlide_left {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : downCell c=some d)
    (a : HookGrid B) (ha : a∈P) (hrow : a.1=c.1) (hcol : a.2.val < c.2.val) : A a < A d := by
  obtain ⟨hdr,hdc⟩:=downCell_spec hd
  let e : HookGrid B:=(d.1,a.2)
  have hae : a ≤ e:=⟨by change a.1.val ≤ d.1.val;have hh:=congrArg Fin.val hrow;omega,le_rfl⟩
  have hed : e ≤ d:=⟨le_rfl,by change a.2.val ≤ d.2.val;have hh:=congrArg Fin.val hdc;omega⟩
  have heP : e∈P:=hP a d e ha hdp hae hed
  have han : a≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;omega
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;dsimp only [e] at hv;omega
  have hdn : d≠c:=Ne.symm (downCell_ne hd)
  have hcoled : e.2.val < d.2.val:=by dsimp only [e];have hh:=congrArg Fin.val hdc;omega
  exact (holeOrdered_col_le ho ha heP han hen rfl hae.1).trans_lt
    (ho.1 e d heP hdp hen hdn rfl hcoled)
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauDownGeometry
-- END Solutions.HoleTableauDownGeometry
-- BEGIN Solutions.HoleTableauRightSlide
section p2mFlat_Solutions_HoleTableauRightSlide
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
def holeSlide {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) : Filling B :=
  Function.update (Function.update A c (A d)) d special
lemma holeSlide_old {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) (hcd : c≠d) :
    holeSlide A c d special c=A d := by
  rw [holeSlide,Function.update_of_ne hcd,Function.update_self]
lemma holeSlide_other {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) (a : HookGrid B)
    (had : a≠d) (hac : a≠c) : holeSlide A c d special a=A a := by
  rw [holeSlide,Function.update_of_ne had,Function.update_of_ne hac]
/-- Sliding the right neighbor into a hole preserves all ordinary shifted
tableau comparisons; the new special value is excluded from these comparisons. -/
lemma rightSlide_holeOrdered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : rightCell c=some d)
    (hchoice : ∀ e : HookGrid B,downCell c=some e → e∈P → A d ≤ A e) (special : ℤ) :
    HoleOrdered P (holeSlide A c d special) d := by
  have hcd:=rightCell_ne hd
  have hdn:=Ne.symm hcd
  obtain ⟨hdr,hdc⟩:=rightCell_spec hd
  constructor
  · intro a b ha hb han hbn hrow hcol
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hcol).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      have hdb : d.2.val < b.2.val := by
        by_contra hh
        have hval : b.2.val=d.2.val:=by omega
        have heq : b=d:=Prod.ext (hrow.symm.trans hdr.symm) (Fin.ext hval)
        exact hbn heq
      exact ho.1 d b hdp hb hdn hbc (hdr.trans hrow) hdb
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact ho.1 a d ha hdp hac hdn (hrow.trans hdr.symm) (by omega)
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.1 a b ha hb hac hbc hrow hcol
  · intro a b ha hb han hbn hcol hrow
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hrow).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      exact rightSlide_below hP ho hc hdp hd hchoice b hb hcol hrow
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact rightSlide_above hP ho hc hdp hd a ha hcol hrow
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.2 a b ha hb hac hbc hcol hrow
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauRightSlide
-- END Solutions.HoleTableauRightSlide
-- BEGIN Solutions.HoleTableauDownSlide
section p2mFlat_Solutions_HoleTableauDownSlide
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma downSlide_holeOrdered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : downCell c=some d)
    (hchoice : ∀ e : HookGrid B,rightCell c=some e → e∈P → A d < A e) (special : ℤ) :
    HoleOrdered P (holeSlide A c d special) d := by
  have hcd:=downCell_ne hd
  have hdn:=Ne.symm hcd
  obtain ⟨hdr,hdc⟩:=downCell_spec hd
  constructor
  · intro a b ha hb han hbn hrow hcol
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hcol).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      exact downSlide_right hP ho hc hdp hd hchoice b hb hrow hcol
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact downSlide_left hP ho hc hdp hd a ha hrow hcol
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.1 a b ha hb hac hbc hrow hcol
  · intro a b ha hb han hbn hcol hrow
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hrow).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      exact holeOrdered_col_le ho hdp hb hdn hbc (hdc.trans hcol) (by omega)
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact holeOrdered_col_le ho ha hdp hac hdn (hcol.trans hdc.symm) (by omega)
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.2 a b ha hb hac hbc hcol hrow
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauDownSlide
-- END Solutions.HoleTableauDownSlide
-- BEGIN Solutions.HoleTableauIncoming
section p2mFlat_Solutions_HoleTableauIncoming
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
def IncomingOrdered {B : ℕ} (P : Set (HookGrid B)) (A : Filling B) (c : HookGrid B) : Prop :=
  (∀ a : HookGrid B,a∈P → a.1=c.1 → a.2.val < c.2.val → A a < A c) ∧
  (∀ a : HookGrid B,a∈P → a.2=c.2 → a.1.val < c.1.val → A a ≤ A c)
lemma holeSlide_new {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) :
    holeSlide A c d special d=special:=Function.update_self _ _ _
lemma holeSlide_incoming_strict {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (ho : HoleOrdered P A c) (hdp : d∈P) (hdn : d≠c) (special : ℤ) (hs : A d < special) :
    IncomingOrdered P (holeSlide A c d special) d := by
  constructor
  · intro a ha hr hcol
    rw [holeSlide_new]
    have had : a≠d:=by intro hh;subst a;exact Nat.lt_irrefl _ hcol
    by_cases hac : a=c
    · subst a
      rw [holeSlide_old A c d special had]
      exact hs
    · rw [holeSlide_other A c d special a had hac]
      exact (ho.1 a d ha hdp hac hdn hr hcol).trans hs
  · intro a ha hc hrow
    rw [holeSlide_new]
    have had : a≠d:=by intro hh;subst a;exact Nat.lt_irrefl _ hrow
    by_cases hac : a=c
    · subst a
      rw [holeSlide_old A c d special had]
      exact hs.le
    · rw [holeSlide_other A c d special a had hac]
      exact (ho.2 a d ha hdp hac hdn hc hrow).trans hs.le
lemma downSlide_incoming {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (ho : HoleOrdered P A c) (hdp : d∈P) (hd : downCell c=some d)
    (special : ℤ) (hs : A d ≤ special) : IncomingOrdered P (holeSlide A c d special) d := by
  have hdn:=Ne.symm (downCell_ne hd)
  have hdc:=downCell_spec hd
  constructor
  · intro a ha hr hcol
    rw [holeSlide_new]
    have had : a≠d:=by intro hh;subst a;exact Nat.lt_irrefl _ hcol
    have hac : a≠c := by
      intro hh
      subst a
      have hrv:=congrArg Fin.val hr
      omega
    rw [holeSlide_other A c d special a had hac]
    exact (ho.1 a d ha hdp hac hdn hr hcol).trans_le hs
  · intro a ha hc hrow
    rw [holeSlide_new]
    have had : a≠d:=by intro hh;subst a;exact Nat.lt_irrefl _ hrow
    by_cases hac : a=c
    · subst a
      rw [holeSlide_old A c d special had]
      exact hs
    · rw [holeSlide_other A c d special a had hac]
      exact (ho.2 a d ha hdp hac hdn hc hrow).trans hs
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauIncoming
-- END Solutions.HoleTableauIncoming
-- BEGIN Solutions.HookContentJTChoices
section p2mFlat_Solutions_HookContentJTChoices
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma special_gt_right (s x : ℤ) (y : WithTop ℤ)
    (hs : ¬((s : WithTop ℤ) ≤ (x : WithTop ℤ) ∧ (s : WithTop ℤ) < y))
    (hd : (x : WithTop ℤ)+1 < y) : x < s := by
  by_contra hh
  have hle : s ≤ x:=le_of_not_gt hh
  have hle' : (s : WithTop ℤ) ≤ (x : WithTop ℤ):=by exact_mod_cast hle
  have hxx : (x : WithTop ℤ) ≤ (x : WithTop ℤ)+1:=by exact_mod_cast (show x ≤ x+1 by omega)
  exact hs ⟨hle',hle'.trans_lt (hxx.trans_lt hd)⟩
lemma down_le_special (s y : ℤ) (x : WithTop ℤ)
    (hs : ¬((s : WithTop ℤ) ≤ x ∧ (s : WithTop ℤ) < (y : WithTop ℤ)))
    (hd : ¬x+1 < (y : WithTop ℤ)) : y ≤ s := by
  by_contra hh
  have hsy : s < y:=lt_of_not_ge hh
  have hsy' : (s : WithTop ℤ) < (y : WithTop ℤ):=by exact_mod_cast hsy
  have hxs : x < (s : WithTop ℤ):=lt_of_not_ge (fun h=>hs ⟨h,hsy'⟩)
  have hx : x≠⊤:=ne_top_of_lt hxs
  lift x to ℤ using hx
  have hxs' : x < s:=by exact_mod_cast hxs
  apply hd
  exact_mod_cast (show x+1 < y by omega)
/-- A right move occurs only when the neighbor is smaller than the special
entry; a down move occurs only when it is at most the special entry. -/
inductive DetailedStepResult {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) : JTState B → Prop
  | fixed : DetailedStepResult grid state state
  | right (d : HookGrid B) (hd : rightCell state.2=some d) (hg : grid d=true)
      (hsmall : state.1 d < state.1 state.2)
      (hchoice : neighbor grid state.1 (rightCell state.2)+1 < neighbor grid state.1 (downCell state.2)) :
      DetailedStepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d+1)) d (state.1 state.2),d)
  | down (d : HookGrid B) (hd : downCell state.2=some d) (hg : grid d=true)
      (hsmall : state.1 d ≤ state.1 state.2)
      (hchoice : ¬neighbor grid state.1 (rightCell state.2)+1 < neighbor grid state.1 (downCell state.2)) :
      DetailedStepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d)
lemma jtStep_detailedResult {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) :
    DetailedStepResult grid state (jtStep grid state) := by
  unfold jtStep
  dsimp only
  split_ifs with hs hdir
  · exact .fixed
  · cases hr : rightCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        have hsmall : state.1 d < state.1 state.2 := by
          apply special_gt_right _ _ _
          · simpa only [hr,neighbor,hg,cond_true] using hs
          · simpa only [hr,neighbor,hg,cond_true] using hdir
        exact .right d hr hg hsmall hdir
  · cases hd : downCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        have hsmall : state.1 d ≤ state.1 state.2 := by
          apply down_le_special _ _ _
          · simpa only [hd,neighbor,hg,cond_true] using hs
          · simpa only [hd,neighbor,hg,cond_true] using hdir
        exact .down d hd hg hsmall hdir
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTChoices
-- END Solutions.HookContentJTChoices
-- BEGIN Solutions.HookContentShiftedUpdates
section p2mFlat_Solutions_HookContentShiftedUpdates
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma shiftedFilling_update {B : ℕ} (T : Filling B) (c : HookGrid B) (v : ℤ) :
    shiftedFilling (Function.update T c v)=Function.update (shiftedFilling T) c (v+cellContent c) := by
  funext d
  by_cases hd : d=c
  · subst d
    simp only [shiftedFilling,Function.update_self]
  · simp only [shiftedFilling,Function.update_of_ne hd]
lemma rightMove_shifted_function {B : ℕ} (T : Filling B) {c d : HookGrid B} (hd : rightCell c=some d) :
    shiftedFilling (Function.update (Function.update T c (T d+1)) d (T c))=
      Function.update (Function.update (shiftedFilling T) c (shiftedFilling T d)) d (shiftedFilling T c+1) := by
  rw [shiftedFilling_update,shiftedFilling_update]
  have hr:=rightCell_content hd
  have h1 : T d+1+cellContent c=shiftedFilling T d:=by dsimp only [shiftedFilling];omega
  have h2 : T c+cellContent d=shiftedFilling T c+1:=by dsimp only [shiftedFilling];omega
  rw [h1,h2]
lemma downMove_shifted_function {B : ℕ} (T : Filling B) {c d : HookGrid B} (hd : downCell c=some d) :
    shiftedFilling (Function.update (Function.update T c (T d-1)) d (T c))=
      Function.update (Function.update (shiftedFilling T) c (shiftedFilling T d)) d (shiftedFilling T c-1) := by
  rw [shiftedFilling_update,shiftedFilling_update]
  have hr:=downCell_content hd
  have h1 : T d-1+cellContent c=shiftedFilling T d:=by dsimp only [shiftedFilling];omega
  have h2 : T c+cellContent d=shiftedFilling T c-1:=by dsimp only [shiftedFilling];omega
  rw [h1,h2]
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentShiftedUpdates
-- END Solutions.HookContentShiftedUpdates
-- BEGIN Solutions.HookContentHoleInvariant
section p2mFlat_Solutions_HookContentHoleInvariant
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
/-- Modified jeu de taquin preserves the shifted hole-tableau invariant
on any order-convex processed region closed toward present southeast cells. -/
lemma jtStep_holeInvariant {B : ℕ} (grid : HookGrid B → Bool) (P : Set (HookGrid B))
    (hP : RegionConvex P) (hsub : ∀ c,c∈P → grid c=true)
    (hup : ∀ c,c∈P → ∀ d,c ≤ d → grid d=true → d∈P)
    (state : JTState B) (hp : state.2∈P)
    (ho : HoleOrdered P (shiftedFilling state.1) state.2)
    (hi : IncomingOrdered P (shiftedFilling state.1) state.2) :
    (jtStep grid state).2∈P ∧
      HoleOrdered P (shiftedFilling (jtStep grid state).1) (jtStep grid state).2 ∧
      IncomingOrdered P (shiftedFilling (jtStep grid state).1) (jtStep grid state).2 := by
  have hout:=jtStep_detailedResult grid state
  generalize he : jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact ⟨hp,ho,hi⟩
  | right d hd hg hsmall hchoice=>
    have hcoords:=rightCell_spec hd
    have hcd : state.2 ≤ d := by
      constructor
      · rw [hcoords.1]
      · change state.2.2.val ≤ d.2.val
        rw [hcoords.2]
        omega
    have hdp : d∈P:=hup state.2 hp d hcd hg
    have hmin : ∀ e : HookGrid B,downCell state.2=some e → e∈P →
        shiftedFilling state.1 d ≤ shiftedFilling state.1 e := by
      intro e he heP
      have hh:=hchoice
      have hex : neighbor grid state.1 (rightCell state.2)=(state.1 d : WithTop ℤ):=by simp only [hd,neighbor,hg,cond_true]
      have hey : neighbor grid state.1 (downCell state.2)=(state.1 e : WithTop ℤ):=by simp only [he,neighbor,hsub e heP,cond_true]
      rw [hex,hey] at hh
      have hint : state.1 d+1 < state.1 e:=by exact_mod_cast hh
      exact (jtChoice_shifted state.1 hd he).mp hint
    have hspecial : shiftedFilling state.1 d < shiftedFilling state.1 state.2+1 := by
      have hc:=rightCell_content hd
      dsimp only [shiftedFilling]
      omega
    refine ⟨hdp,?_,?_⟩
    · rw [rightMove_shifted_function state.1 hd]
      exact rightSlide_holeOrdered hP ho hp hdp hd hmin _
    · rw [rightMove_shifted_function state.1 hd]
      exact holeSlide_incoming_strict ho hdp (Ne.symm (rightCell_ne hd)) _ hspecial
  | down d hd hg hsmall hchoice=>
    have hcoords:=downCell_spec hd
    have hcd : state.2 ≤ d := by
      constructor
      · change state.2.1.val ≤ d.1.val
        rw [hcoords.1]
        omega
      · rw [hcoords.2]
    have hdp : d∈P:=hup state.2 hp d hcd hg
    have hmin : ∀ e : HookGrid B,rightCell state.2=some e → e∈P →
        shiftedFilling state.1 d < shiftedFilling state.1 e := by
      intro e he heP
      have hh:=hchoice
      have hex : neighbor grid state.1 (rightCell state.2)=(state.1 e : WithTop ℤ):=by simp only [he,neighbor,hsub e heP,cond_true]
      have hey : neighbor grid state.1 (downCell state.2)=(state.1 d : WithTop ℤ):=by simp only [hd,neighbor,hg,cond_true]
      rw [hex,hey] at hh
      have hint : ¬state.1 e+1 < state.1 d:=by exact_mod_cast hh
      exact lt_of_not_ge (fun hle=>hint ((jtChoice_shifted state.1 he hd).mpr hle))
    have hspecial : shiftedFilling state.1 d ≤ shiftedFilling state.1 state.2-1 := by
      have hc:=downCell_content hd
      dsimp only [shiftedFilling]
      omega
    refine ⟨hdp,?_,?_⟩
    · rw [downMove_shifted_function state.1 hd]
      exact downSlide_holeOrdered hP ho hp hdp hd hmin _
    · rw [downMove_shifted_function state.1 hd]
      exact downSlide_incoming ho hdp hd _ hspecial
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentHoleInvariant
-- END Solutions.HookContentHoleInvariant
-- BEGIN Solutions.HoleTableauClosing
section p2mFlat_Solutions_HoleTableauClosing
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
def OutgoingOrdered {B : ℕ} (P : Set (HookGrid B)) (A : Filling B) (c : HookGrid B) : Prop :=
  (∀ d : HookGrid B,rightCell c=some d → d∈P → A c < A d) ∧
  (∀ d : HookGrid B,downCell c=some d → d∈P → A c ≤ A d)
lemma closeHole_ordered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hi : IncomingOrdered P A c)
    (hx : OutgoingOrdered P A c) (hc : c∈P) : RegionOrdered P A := by
  constructor
  · intro a b ha hb hrow hcol
    by_cases hac : a=c
    · subst a
      let e : HookGrid B:=(c.1,⟨c.2.val+1,by have hbb:=b.2.isLt;omega⟩)
      have hce : c ≤ e:=⟨le_rfl,by change c.2.val ≤ c.2.val+1;omega⟩
      have heb : e ≤ b:=⟨hrow.le,by change c.2.val+1 ≤ b.2.val;omega⟩
      have heP : e∈P:=hP c b e hc hb hce heb
      have her : rightCell c=some e:=by unfold rightCell;rw [dif_pos (by have hbb:=b.2.isLt;omega)]
      have hen : e≠c:=Ne.symm (rightCell_ne her)
      have hbn : b≠c:=by intro hh;subst b;exact Nat.lt_irrefl _ hcol
      exact (hx.1 e her heP).trans_le (holeOrdered_row_le ho heP hb hen hbn hrow heb.2)
    · by_cases hbc : b=c
      · subst b;exact hi.1 a ha hrow hcol
      · exact ho.1 a b ha hb hac hbc hrow hcol
  · intro a b ha hb hcol hrow
    by_cases hac : a=c
    · subst a
      let e : HookGrid B:=(⟨c.1.val+1,by have hbb:=b.1.isLt;omega⟩,c.2)
      have hce : c ≤ e:=⟨by change c.1.val ≤ c.1.val+1;omega,le_rfl⟩
      have heb : e ≤ b:=⟨by change c.1.val+1 ≤ b.1.val;omega,hcol.le⟩
      have heP : e∈P:=hP c b e hc hb hce heb
      have hed : downCell c=some e:=by unfold downCell;rw [dif_pos (by have hbb:=b.1.isLt;omega)]
      have hen : e≠c:=Ne.symm (downCell_ne hed)
      have hbn : b≠c:=by intro hh;subst b;exact Nat.lt_irrefl _ hrow
      exact (hx.2 e hed heP).trans (holeOrdered_col_le ho heP hb hen hbn hcol heb.1)
    · by_cases hbc : b=c
      · subst b;exact hi.2 a ha hcol hrow
      · exact ho.2 a b ha hb hac hbc hcol hrow
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauClosing
-- END Solutions.HoleTableauClosing
-- BEGIN Solutions.HookContentJTStop
section p2mFlat_Solutions_HookContentJTStop
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true
lemma neighbor_ne_top_iff {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (o : Option (HookGrid B)) :
    neighbor grid T o≠⊤ ↔ ∃ c,o=some c ∧ grid c=true := by
  cases o with
  | none=>simp [neighbor]
  | some c=>cases hc : grid c <;> simp [neighbor,hc]
def CanStop {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B) : Prop :=
  (T c : WithTop ℤ) ≤ neighbor grid T (rightCell c) ∧ (T c : WithTop ℤ) < neighbor grid T (downCell c)
lemma rightChoice_present {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B)
    (hd : neighbor grid T (rightCell c)+1 < neighbor grid T (downCell c)) :
    ∃ d,rightCell c=some d ∧ grid d=true := by
  apply (neighbor_ne_top_iff grid T _).mp
  intro hh
  rw [hh,top_add] at hd
  exact not_top_lt hd
lemma downChoice_present {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B)
    (hs : ¬CanStop grid T c)
    (hd : ¬neighbor grid T (rightCell c)+1 < neighbor grid T (downCell c)) :
    ∃ d,downCell c=some d ∧ grid d=true := by
  apply (neighbor_ne_top_iff grid T _).mp
  intro hy
  by_cases hx : neighbor grid T (rightCell c)=⊤
  · apply hs
    simp only [CanStop,hx,hy,le_top,WithTop.coe_lt_top,and_self]
  · have hadd : neighbor grid T (rightCell c)+1≠⊤:=WithTop.add_ne_top.mpr ⟨hx,by simp⟩
    apply hd
    rw [hy]
    exact WithTop.lt_top_iff_ne_top.mpr hadd
lemma jtStep_fixed_iff_stop {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) :
    jtStep grid state=state ↔ CanStop grid state.1 state.2 := by
  constructor
  · intro hfix
    by_contra hs
    unfold CanStop at hs
    unfold jtStep at hfix
    dsimp only at hfix
    rw [if_neg hs] at hfix
    by_cases hd : neighbor grid state.1 (rightCell state.2)+1 < neighbor grid state.1 (downCell state.2)
    · rw [if_pos hd] at hfix
      obtain ⟨d,hr,hg⟩:=rightChoice_present grid state.1 state.2 hd
      simp only [hr,hg,cond_true] at hfix
      have hpos:=congrArg Prod.snd hfix
      exact rightCell_ne hr hpos.symm
    · rw [if_neg hd] at hfix
      obtain ⟨d,hr,hg⟩:=downChoice_present grid state.1 state.2 hs hd
      simp only [hr,hg,cond_true] at hfix
      have hpos:=congrArg Prod.snd hfix
      exact downCell_ne hr hpos.symm
  · intro hs
    exact if_pos hs
lemma jtRun_canStop {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B) :
    CanStop grid (jtRun grid T start).1 (jtRun grid T start).2 :=
  (jtStep_fixed_iff_stop grid _).mp (jtRun_fixed grid T start)
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTStop
-- END Solutions.HookContentJTStop
-- BEGIN Solutions.HookContentRunOrder
section p2mFlat_Solutions_HookContentRunOrder
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma jtStop_shiftedOutgoing {B : ℕ} (grid : HookGrid B → Bool) (P : Set (HookGrid B))
    (hsub : ∀ c,c∈P → grid c=true) (T : Filling B) (c : HookGrid B) (hs : CanStop grid T c) :
    OutgoingOrdered P (shiftedFilling T) c := by
  constructor
  · intro d hd hdp
    have hh:=hs.1
    simp only [hd,neighbor,hsub d hdp,cond_true] at hh
    have hval : T c ≤ T d:=by exact_mod_cast hh
    have hcontent:=rightCell_content hd
    dsimp only [shiftedFilling]
    omega
  · intro d hd hdp
    have hh:=hs.2
    simp only [hd,neighbor,hsub d hdp,cond_true] at hh
    have hval : T c < T d:=by exact_mod_cast hh
    have hcontent:=downCell_content hd
    dsimp only [shiftedFilling]
    omega
lemma jtRun_holeInvariant {B : ℕ} (grid : HookGrid B → Bool) (P : Set (HookGrid B))
    (hP : RegionConvex P) (hsub : ∀ c,c∈P → grid c=true)
    (hup : ∀ c,c∈P → ∀ d,c ≤ d → grid d=true → d∈P)
    (T : Filling B) (start : HookGrid B) (hp : start∈P)
    (ho : HoleOrdered P (shiftedFilling T) start) (hi : IncomingOrdered P (shiftedFilling T) start) :
    (jtRun grid T start).2∈P ∧
      HoleOrdered P (shiftedFilling (jtRun grid T start).1) (jtRun grid T start).2 ∧
      IncomingOrdered P (shiftedFilling (jtRun grid T start).1) (jtRun grid T start).2 := by
  have hiter : ∀ n : ℕ,(((jtStep grid)^[n]) (T,start)).2∈P ∧
      HoleOrdered P (shiftedFilling (((jtStep grid)^[n]) (T,start)).1) (((jtStep grid)^[n]) (T,start)).2 ∧
      IncomingOrdered P (shiftedFilling (((jtStep grid)^[n]) (T,start)).1) (((jtStep grid)^[n]) (T,start)).2 := by
    intro n
    induction n with
    | zero=>exact ⟨hp,ho,hi⟩
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      exact jtStep_holeInvariant grid P hP hsub hup _ ih.1 ih.2.1 ih.2.2
  exact hiter (2*B)
/-- Modified jeu de taquin closes its hole into a correctly ordered shifted
tableau on the processed skew region. -/
lemma jtRun_regionOrdered {B : ℕ} (grid : HookGrid B → Bool) (P : Set (HookGrid B))
    (hP : RegionConvex P) (hsub : ∀ c,c∈P → grid c=true)
    (hup : ∀ c,c∈P → ∀ d,c ≤ d → grid d=true → d∈P)
    (T : Filling B) (start : HookGrid B) (hp : start∈P)
    (ho : HoleOrdered P (shiftedFilling T) start) (hi : IncomingOrdered P (shiftedFilling T) start) :
    RegionOrdered P (shiftedFilling (jtRun grid T start).1) := by
  have hout:=jtRun_holeInvariant grid P hP hsub hup T start hp ho hi
  exact closeHole_ordered hP hout.2.1 hout.2.2
    (jtStop_shiftedOutgoing grid P hsub _ _ (jtRun_canStop grid T start)) hout.1
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentRunOrder
-- END Solutions.HookContentRunOrder
-- BEGIN Solutions.HookContentCellOrder
section p2mFlat_Solutions_HookContentCellOrder
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
/-- The part of a diagram at or after a fixed position in column order. -/
lemma processedRegion_convex (B : ℕ) (nu : YoungDiagram) (k : ℕ) :
    RegionConvex (processedRegion B nu k) := by
  intro a b c ha hb hac hcb
  exact ⟨nu.up_left_mem hcb.1 hcb.2 hb.1,ha.2.trans (cellCode_mono hac)⟩
lemma processedRegion_present (B : ℕ) (nu : YoungDiagram) (k : ℕ) (c : HookGrid B)
    (hc : c∈processedRegion B nu k) : diagramHookGrid B nu c=true :=decide_eq_true hc.1
lemma processedRegion_upward (B : ℕ) (nu : YoungDiagram) (k : ℕ) (c : HookGrid B)
    (hc : c∈processedRegion B nu k) (d : HookGrid B) (hcd : c ≤ d) (hd : diagramHookGrid B nu d=true) :
    d∈processedRegion B nu k :=⟨of_decide_eq_true hd,hc.2.trans (cellCode_mono hcd)⟩
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentCellOrder
-- END Solutions.HookContentCellOrder
-- BEGIN Solutions.HookContentProcessOrder
section p2mFlat_Solutions_HookContentProcessOrder
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma regionOrdered_mono {B : ℕ} {P Q : Set (HookGrid B)} {A : Filling B}
    (h : RegionOrdered Q A) (hPQ : P ⊆ Q) : RegionOrdered P A :=
  ⟨fun a b ha hb=>h.1 a b (hPQ ha) (hPQ hb),fun a b ha hb=>h.2 a b (hPQ ha) (hPQ hb)⟩
lemma processedRegion_nonhole {B : ℕ} (nu : YoungDiagram) (k : ℕ) (hk : k < B*B)
    (a : HookGrid B) (ha : a∈processedRegion B nu k) (hn : a≠codeCell ⟨k,hk⟩) :
    a∈processedRegion B nu (k+1) := by
  refine ⟨ha.1,?_⟩
  have hne : cellCode a≠k := by
    intro he
    apply hn
    apply cellCode_injective B
    exact he.trans (cellCode_codeCell ⟨k,hk⟩).symm
  have hle:=ha.2
  omega
/-- Processing the next cell enlarges the sorted region by precisely that
cell, or leaves it unchanged when the square-grid cell is absent. -/
lemma processCell_regionOrdered {B : ℕ} (nu : YoungDiagram) (k : ℕ) (hk : k < B*B) (state : HCState B)
    (hprev : RegionOrdered (processedRegion B nu (k+1)) (shiftedFilling state.1)) :
    RegionOrdered (processedRegion B nu k)
      (shiftedFilling (processCell (diagramHookGrid B nu) state (codeCell ⟨k,hk⟩)).1) := by
  let c : HookGrid B:=codeCell ⟨k,hk⟩
  have hcode : cellCode c=k:=cellCode_codeCell ⟨k,hk⟩
  change RegionOrdered (processedRegion B nu k) (shiftedFilling (processCell (diagramHookGrid B nu) state c).1)
  unfold processCell
  cases hg : diagramHookGrid B nu c with
  | false=>
    apply regionOrdered_mono hprev
    intro a ha
    apply processedRegion_nonhole nu k hk a ha
    intro he
    subst a
    have hh:=processedRegion_present B nu k c ha
    rw [hg] at hh
    cases hh
  | true=>
    have hp : c∈processedRegion B nu k:=⟨of_decide_eq_true hg,hcode.ge⟩
    have ho : HoleOrdered (processedRegion B nu k) (shiftedFilling state.1) c := by
      constructor
      · intro a b ha hb han hbn hr hcol
        exact hprev.1 a b (processedRegion_nonhole nu k hk a ha han)
          (processedRegion_nonhole nu k hk b hb hbn) hr hcol
      · intro a b ha hb han hbn hcol hr
        exact hprev.2 a b (processedRegion_nonhole nu k hk a ha han)
          (processedRegion_nonhole nu k hk b hb hbn) hcol hr
    have hi : IncomingOrdered (processedRegion B nu k) (shiftedFilling state.1) c := by
      constructor
      · intro a ha hr hcol
        have hlt:=cellCode_row_strict hr hcol
        have hle:=ha.2
        omega
      · intro a ha hcol hr
        have hlt:=cellCode_col_strict hcol hr
        have hle:=ha.2
        omega
    exact jtRun_regionOrdered (diagramHookGrid B nu) (processedRegion B nu k)
      (processedRegion_convex B nu k) (processedRegion_present B nu k) (processedRegion_upward B nu k)
      state.1 c hp ho hi
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentProcessOrder
-- END Solutions.HookContentProcessOrder
-- BEGIN Solutions.HookContentSweepOrder
section p2mFlat_Solutions_HookContentSweepOrder
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
def sweepCells (B k : ℕ) (hk : k ≤ B*B) : List (HookGrid B) :=
  (List.ofFn (fun t : Fin k=>codeCell (Fin.castLE hk t))).reverse
lemma sweepCells_succ (B k : ℕ) (hk : k+1 ≤ B*B) :
    sweepCells B (k+1) hk=codeCell ⟨k,by omega⟩::sweepCells B k (by omega) := by
  unfold sweepCells
  rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  rfl
lemma sweepCells_full (B : ℕ) : sweepCells B (B*B) le_rfl=gridOrder B := by
  unfold sweepCells gridOrder
  rw [List.ofFn_eq_map,←List.map_reverse]
  rfl
lemma sweepCells_regionOrdered (B : ℕ) (nu : YoungDiagram) (k : ℕ) (hk : k ≤ B*B)
    (state : HCState B) (hprev : RegionOrdered (processedRegion B nu k) (shiftedFilling state.1)) :
    RegionOrdered (processedRegion B nu 0)
      (shiftedFilling ((sweepCells B k hk).foldl (processCell (diagramHookGrid B nu)) state).1) := by
  induction k generalizing state with
  | zero=>exact hprev
  | succ k ih=>
    rw [sweepCells_succ,List.foldl_cons]
    exact ih (by omega) _ (processCell_regionOrdered nu k (by omega) state hprev)
/-- The complete forward hook-content algorithm produces an ordered shifted
filling on the entire present grid. -/
lemma algorithm_regionOrdered (B : ℕ) (nu : YoungDiagram) (C : Filling B) :
    RegionOrdered (processedRegion B nu 0) (shiftedFilling (algorithm (diagramHookGrid B nu) C).1) := by
  have hinit : RegionOrdered (processedRegion B nu (B*B)) (shiftedFilling C) := by
    have hempty : ∀ a : HookGrid B,a∉processedRegion B nu (B*B) := by
      intro a ha
      exact Nat.not_lt_of_ge ha.2 (cellCode_bound a)
    exact ⟨fun a b ha=>(hempty a ha).elim,fun a b ha=>(hempty a ha).elim⟩
  have h:=sweepCells_regionOrdered B nu (B*B) le_rfl (C,fun _=>0) hinit
  rw [sweepCells_full] at h
  exact h
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentSweepOrder
-- END Solutions.HookContentSweepOrder
-- BEGIN Solutions.HookContentEntryBounds
section p2mFlat_Solutions_HookContentEntryBounds
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
def EntryBounds {B : ℕ} (grid : HookGrid B → Bool) (b : ℤ) (T : Filling B) : Prop :=
  (∀ c,grid c=true → T c ≤ b) ∧ (∀ c,grid c=true → 1 ≤ shiftedFilling T c)
lemma jtStep_upper {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) (b : ℤ)
    (hp : grid state.2=true) (hb : ∀ c,grid c=true → state.1 c ≤ b) :
    ∀ c,grid c=true → (jtStep grid state).1 c ≤ b := by
  have hout:=jtStep_detailedResult grid state
  generalize he : jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hb
  | right d hd hg hsmall hchoice=>
    dsimp only
    intro c hc
    by_cases hcd : c=d
    · subst c
      rw [Function.update_self]
      exact hb state.2 hp
    · rw [Function.update_of_ne hcd]
      by_cases hcs : c=state.2
      · subst c
        rw [Function.update_self]
        have hh:=hb state.2 hp
        omega
      · rw [Function.update_of_ne hcs]
        exact hb c hc
  | down d hd hg hsmall hchoice=>
    dsimp only
    intro c hc
    by_cases hcd : c=d
    · subst c
      rw [Function.update_self]
      exact hb state.2 hp
    · rw [Function.update_of_ne hcd]
      by_cases hcs : c=state.2
      · subst c
        rw [Function.update_self]
        have hh:=hb d hg
        omega
      · rw [Function.update_of_ne hcs]
        exact hb c hc
lemma jtStep_shifted_lower {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B)
    (hp : grid state.2=true) (hb : ∀ c,grid c=true → 1 ≤ shiftedFilling state.1 c) :
    ∀ c,grid c=true → 1 ≤ shiftedFilling (jtStep grid state).1 c := by
  have hout:=jtStep_detailedResult grid state
  generalize he : jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hb
  | right d hd hg hsmall hchoice=>
    dsimp only
    intro c hc
    by_cases hcd : c=d
    · subst c
      dsimp only [shiftedFilling]
      rw [Function.update_self]
      have hh:=hb state.2 hp
      have hcontent:=rightCell_content hd
      dsimp only [shiftedFilling] at hh
      omega
    · by_cases hcs : c=state.2
      · subst c
        rw [(rightMove_shifted state.1 hd).1]
        exact hb d hg
      · dsimp only [shiftedFilling]
        rw [Function.update_of_ne hcd,Function.update_of_ne hcs]
        exact hb c hc
  | down d hd hg hsmall hchoice=>
    dsimp only
    intro c hc
    by_cases hcd : c=d
    · subst c
      dsimp only [shiftedFilling]
      rw [Function.update_self]
      have hh:=hb d hg
      dsimp only [shiftedFilling] at hh
      omega
    · by_cases hcs : c=state.2
      · subst c
        rw [(downMove_shifted state.1 hd).1]
        exact hb d hg
      · dsimp only [shiftedFilling]
        rw [Function.update_of_ne hcd,Function.update_of_ne hcs]
        exact hb c hc
lemma jtStep_entryBounds {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) (b : ℤ)
    (hp : grid state.2=true) (hb : EntryBounds grid b state.1) : EntryBounds grid b (jtStep grid state).1 :=
  ⟨jtStep_upper grid state b hp hb.1,jtStep_shifted_lower grid state hp hb.2⟩
lemma jtRun_entryBounds {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B) (b : ℤ)
    (hp : grid start=true) (hb : EntryBounds grid b T) : EntryBounds grid b (jtRun grid T start).1 := by
  have hi : ∀ n : ℕ,grid (((jtStep grid)^[n]) (T,start)).2=true ∧
      EntryBounds grid b (((jtStep grid)^[n]) (T,start)).1 := by
    intro n
    induction n with
    | zero=>exact ⟨hp,hb⟩
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      exact ⟨jtStep_present grid _ ih.1,jtStep_entryBounds grid _ b ih.1 ih.2⟩
  exact (hi (2*B)).2
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentEntryBounds
-- END Solutions.HookContentEntryBounds
-- BEGIN Solutions.HookContentAlgorithmBounds
section p2mFlat_Solutions_HookContentAlgorithmBounds
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma isContentTabloid_iff_entryBounds {B : ℕ} (grid : HookGrid B → Bool) (b : ℕ) (C : Filling B) :
    IsContentTabloid grid b C ↔ EntryBounds grid (b : ℤ) C := by
  constructor
  · intro h
    refine ⟨fun c hc=>(h c hc).2,?_⟩
    intro c hc
    have hh:=(h c hc).1
    dsimp only [shiftedFilling,cellContent]
    omega
  · intro h c hc
    refine ⟨?_,h.1 c hc⟩
    have hh:=h.2 c hc
    dsimp only [shiftedFilling,cellContent] at hh
    omega
lemma processCell_entryBounds {B : ℕ} (grid : HookGrid B → Bool) (state : HCState B)
    (start : HookGrid B) (b : ℤ) (hb : EntryBounds grid b state.1) :
    EntryBounds grid b (processCell grid state start).1 := by
  unfold processCell
  cases hg : grid start with
  | false=>exact hb
  | true=>exact jtRun_entryBounds grid state.1 start b hg hb
/-- Throughout Algorithm HC the current filling retains both the common
upper bound and the content-adjusted lower bounds of the original input. -/
lemma algorithm_entryBounds {B : ℕ} (grid : HookGrid B → Bool) (C : Filling B) (b : ℤ)
    (hb : EntryBounds grid b C) : EntryBounds grid b (algorithm grid C).1 := by
  have hi : ∀ cells : List (HookGrid B),∀ state : HCState B,EntryBounds grid b state.1 →
      EntryBounds grid b (cells.foldl (processCell grid) state).1 := by
    intro cells
    induction cells with
    | nil=>intro state hs;exact hs
    | cons c cells ih=>
      intro state hs
      exact ih _ (processCell_entryBounds grid state c b hs)
  exact hi (gridOrder B) (C,fun _=>0) hb
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentAlgorithmBounds
-- END Solutions.HookContentAlgorithmBounds
-- BEGIN Solutions.ShiftedGridSemistandard
section p2mFlat_Solutions_ShiftedGridSemistandard
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma shiftedGrid_row_weak {B : ℕ} (nu : YoungDiagram) (T : Filling B)
    (h : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (row : Fin B) (a b : Fin B) (hab : a.val ≤ b.val) (hb : (row.val,b.val)∈nu) :
    T (row,a) ≤ T (row,b) := by
  cases B with
  | zero=>exact Fin.elim0 row
  | succ B=>
    have hi : ∀ b : Fin (B+1),∀ a : Fin (B+1),a.val ≤ b.val → (row.val,b.val)∈nu → T (row,a) ≤ T (row,b) := by
      intro b
      induction b using Fin.induction with
      | zero=>
        intro a ha hp
        change a.val ≤ 0 at ha
        have he : a=0:=Fin.ext (by change a.val=0;omega)
        rw [he]
      | succ j ih=>
        intro a ha hp
        change a.val ≤ j.val+1 at ha
        by_cases haj : a.val ≤ j.val
        · have hprev : (row.val,j.castSucc.val)∈nu:=nu.up_left_mem le_rfl (by change j.val ≤ j.val+1;omega) hp
          have hh:=ih a haj hprev
          have hadj:=h.1 (row,j.castSucc) (row,j.succ) ⟨hprev,Nat.zero_le _⟩ ⟨hp,Nat.zero_le _⟩ rfl
            (by change j.val < j.val+1;omega)
          have hstep : T (row,j.castSucc) ≤ T (row,j.succ) := by
            dsimp only [shiftedFilling,cellContent] at hadj
            simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at hadj
            omega
          exact hh.trans hstep
        · have he : a=j.succ:=Fin.ext (by change a.val=j.val+1;omega)
          rw [he]
    exact hi b a hab hb
lemma shiftedGrid_col_strict {B : ℕ} (nu : YoungDiagram) (T : Filling B)
    (h : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (a b : HookGrid B) (ha : (a.1.val,a.2.val)∈nu) (hb : (b.1.val,b.2.val)∈nu)
    (hc : a.2=b.2) (hr : a.1.val < b.1.val) : T a < T b := by
  have hh:=h.2 a b ⟨ha,Nat.zero_le _⟩ ⟨hb,Nat.zero_le _⟩ hc hr
  have hcv:=congrArg Fin.val hc
  dsimp only [shiftedFilling,cellContent] at hh
  omega
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_ShiftedGridSemistandard
-- END Solutions.ShiftedGridSemistandard
-- BEGIN Solutions.HookContentPositiveEntries
section p2mFlat_Solutions_HookContentPositiveEntries
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma shiftedGrid_positive {B : ℕ} (nu : YoungDiagram) (T : Filling B) (b : ℤ)
    (ho : RegionOrdered (processedRegion B nu 0) (shiftedFilling T)) (hb : EntryBounds (diagramHookGrid B nu) b T)
    (c : HookGrid B) (hc : (c.1.val,c.2.val)∈nu) : 1 ≤ T c := by
  have hB : 0 < B:=Nat.zero_le c.1.val |>.trans_lt c.1.isLt
  let z : Fin B:=⟨0,hB⟩
  have hcorner : (z.val,z.val)∈nu:=nu.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  have hzeroRow : (z.val,c.2.val)∈nu:=nu.up_left_mem (Nat.zero_le _) le_rfl hc
  have hl:=hb.2 (z,z) (decide_eq_true hcorner)
  have hl' : 1 ≤ T (z,z) := by
    dsimp only [shiftedFilling,cellContent,z] at hl
    simpa only [Nat.cast_zero,sub_self,add_zero] using hl
  have hr:=shiftedGrid_row_weak nu T ho z z c.2 (Nat.zero_le _) hzeroRow
  have hv : T (z,c.2) ≤ T c := by
    by_cases hrow : c.1.val=0
    · have hz : c.1=z:=Fin.ext hrow
      have he : (z,c.2)=c:=Prod.ext hz.symm rfl
      rw [he]
    · exact (shiftedGrid_col_strict nu T ho (z,c.2) c hzeroRow hc rfl (by change 0 < c.1.val;omega)).le
  exact hl'.trans (hr.trans hv)
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentPositiveEntries
-- END Solutions.HookContentPositiveEntries
-- BEGIN Solutions.HookContentRunInvariants
section p2mFlat_Solutions_HookContentRunInvariants
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
lemma jtStep_position_mono {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) :
    state.2.1.val ≤ (jtStep grid state).2.1.val ∧ state.2.2.val ≤ (jtStep grid state).2.2.val := by
  have hout:=jtStep_result grid state
  generalize he : jtStep grid state=out at hout ⊢
  cases hout with
  | fixed=>exact ⟨le_rfl,le_rfl⟩
  | right d hd hg=>
    obtain ⟨hr,hc⟩:=rightCell_spec hd
    rw [hr,hc]
    exact ⟨le_rfl,Nat.le_succ _⟩
  | down d hd hg=>
    obtain ⟨hr,hc⟩:=downCell_spec hd
    rw [hr,hc]
    exact ⟨Nat.le_succ _,le_rfl⟩
lemma jtRun_present {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B)
    (hs : grid start=true) : grid (jtRun grid T start).2=true := by
  have hi : ∀ n : ℕ,grid (((jtStep grid)^[n]) (T,start)).2=true := by
    intro n
    induction n with
    | zero=>exact hs
    | succ n ih=>rw [Function.iterate_succ_apply'];exact jtStep_present grid _ ih
  exact hi (2*B)
lemma jtRun_position_mono {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B) :
    start.1.val ≤ (jtRun grid T start).2.1.val ∧ start.2.val ≤ (jtRun grid T start).2.2.val := by
  have hi : ∀ n : ℕ,start.1.val ≤ (((jtStep grid)^[n]) (T,start)).2.1.val ∧
      start.2.val ≤ (((jtStep grid)^[n]) (T,start)).2.2.val := by
    intro n
    induction n with
    | zero=>exact ⟨le_rfl,le_rfl⟩
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      have hh:=jtStep_position_mono grid (((jtStep grid)^[n]) (T,start))
      exact ⟨ih.1.trans hh.1,ih.2.trans hh.2⟩
  exact hi (2*B)
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentRunInvariants
-- END Solutions.HookContentRunInvariants
-- BEGIN Solutions.HookContentHookBounds
section p2mFlat_Solutions_HookContentHookBounds
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
def IsHookTabloid {B : ℕ} (nu : YoungDiagram) (H : Filling B) : Prop :=
  ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu →
    (c.2.val : ℤ)+1-(nu.rowLen c.1.val : ℤ) ≤ H c ∧
      H c ≤ (nu.colLen c.2.val : ℤ)-(c.1.val : ℤ)-1
lemma zero_isHookTabloid (B : ℕ) (nu : YoungDiagram) : IsHookTabloid (B:=B) nu (fun _=>0) := by
  intro c hc
  have hr:=YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hcol:=YoungDiagram.mem_iff_lt_colLen.mp hc
  constructor <;> dsimp only <;> omega
lemma hookUpdate_isHookTabloid {B : ℕ} (nu : YoungDiagram) (H : Filling B) (hh : IsHookTabloid nu H)
    (start finish : HookGrid B) (hrow : start.1.val ≤ finish.1.val) (hcol : start.2.val ≤ finish.2.val)
    (hf : (finish.1.val,finish.2.val)∈nu) : IsHookTabloid nu (hookUpdate H start finish) := by
  intro c hc
  unfold hookUpdate
  split_ifs with hm he
  · let d : HookGrid B:=(⟨c.1.val+1,by have hfin:=finish.1.isLt;omega⟩,c.2)
    have hd : (d.1.val,d.2.val)∈nu:=nu.up_left_mem (by change c.1.val+1 ≤ finish.1.val;omega)
      (by rw [hm.1];exact hcol) hf
    have hb:=hh d hd
    have hlen:=nu.rowLen_anti c.1.val (c.1.val+1) (Nat.le_succ _)
    dsimp only [d] at hb
    simp only [Nat.cast_add,Nat.cast_one] at hb
    constructor <;> omega
  · subst c
    have hlen:=YoungDiagram.mem_iff_lt_rowLen.mp hf
    have hleg : finish.1.val < nu.colLen start.2.val:=
      YoungDiagram.mem_iff_lt_colLen.mp (nu.up_left_mem le_rfl hcol hf)
    constructor <;> dsimp only <;> omega
  · exact hh c hc
lemma processCell_hookBounds {B : ℕ} (nu : YoungDiagram) (state : HCState B)
    (start : HookGrid B) (hh : IsHookTabloid nu state.2) :
    IsHookTabloid nu (processCell (diagramHookGrid B nu) state start).2 := by
  unfold processCell
  cases hg : diagramHookGrid B nu start with
  | false=>exact hh
  | true=>
    have hm:=jtRun_position_mono (diagramHookGrid B nu) state.1 start
    have hp:=jtRun_present (diagramHookGrid B nu) state.1 start hg
    have hf : ((jtRun (diagramHookGrid B nu) state.1 start).2.1.val,
        (jtRun (diagramHookGrid B nu) state.1 start).2.2.val)∈nu:=of_decide_eq_true hp
    exact hookUpdate_isHookTabloid nu state.2 hh start _ hm.1 hm.2 hf
lemma algorithm_hookBounds {B : ℕ} (nu : YoungDiagram) (C : Filling B) :
    IsHookTabloid nu (algorithm (diagramHookGrid B nu) C).2 := by
  have hi : ∀ cells : List (HookGrid B),∀ state : HCState B,IsHookTabloid nu state.2 →
      IsHookTabloid nu (cells.foldl (processCell (diagramHookGrid B nu)) state).2 := by
    intro cells
    induction cells with
    | nil=>intro state hh;exact hh
    | cons c cells ih=>intro state hh;exact ih _ (processCell_hookBounds nu state c hh)
  exact hi (gridOrder B) (C,fun _=>0) (zero_isHookTabloid B nu)
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentHookBounds
-- END Solutions.HookContentHookBounds
-- BEGIN Solutions.Sol_HookContentValid
section p2mFlat_Solutions_Sol_HookContentValid
set_option autoImplicit false
noncomputable section
open RandomDimReduction.Channel RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution :
    (∀ (B : ℕ) (nu : YoungDiagram) (C : Filling B),
      RegionOrdered (processedRegion B nu 0) (shiftedFilling (algorithm (diagramHookGrid B nu) C).1)) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (C : Filling B) (b : ℕ),
      IsContentTabloid (diagramHookGrid B nu) b C → ∀ c : HookGrid B,
      (c.1.val,c.2.val) ∈ nu →
      1 ≤ (algorithm (diagramHookGrid B nu) C).1 c ∧ (algorithm (diagramHookGrid B nu) C).1 c ≤ (b : ℤ)) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (C : Filling B) (c : HookGrid B),
      (c.1.val,c.2.val) ∈ nu →
      (c.2.val : ℤ)+1-(nu.rowLen c.1.val : ℤ) ≤ (algorithm (diagramHookGrid B nu) C).2 c ∧
      (algorithm (diagramHookGrid B nu) C).2 c ≤ (nu.colLen c.2.val : ℤ)-(c.1.val : ℤ)-1) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (T : Filling B),
      RegionOrdered (processedRegion B nu 0) (shiftedFilling T) →
      ∀ (row a b : Fin B), a.val ≤ b.val → (row.val,b.val) ∈ nu → T (row,a) ≤ T (row,b)) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (T : Filling B),
      RegionOrdered (processedRegion B nu 0) (shiftedFilling T) →
      ∀ (a b : HookGrid B), (a.1.val,a.2.val) ∈ nu → (b.1.val,b.2.val) ∈ nu →
      a.2=b.2 → a.1.val < b.1.val → T a < T b) := by
  refine ⟨algorithm_regionOrdered,?_,?_,shiftedGrid_row_weak,shiftedGrid_col_strict⟩
  · intro B nu C b hC c hc
    have ho := algorithm_regionOrdered B nu C
    have hb := algorithm_entryBounds (diagramHookGrid B nu) C (b : ℤ)
      ((isContentTabloid_iff_entryBounds _ _ _).mp hC)
    exact ⟨shiftedGrid_positive nu _ (b : ℤ) ho hb c hc,hb.1 c (decide_eq_true hc)⟩
  · intro B nu C c hc
    exact algorithm_hookBounds nu C c hc
end
end p2mFlat_Solutions_Sol_HookContentValid
-- END Solutions.Sol_HookContentValid
