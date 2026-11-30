-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundConditional.ordinary_destroying_cover
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-26T19:33:04.215198+00:00
-- url     : https://prove2.me/submissions/c0f87593-1029-414b-bd99-835b822b4495

import Definitions.hex_ac.hex_a2.Def_Sensitivity213981Formal_ConditionalOrdinary
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_48.hex_db.Def_Sensitivity213981Formal_WitnessLifting
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


namespace Sensitivity213981Formal
section
/-
Common block and positive-sensitivity witnesses for a broad two-child
guarded construction. These are lower-bound witnesses; no upper sensitivity
transfer theorem is asserted here.
-/


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ThreeBoundWitness
open OAI.Paper320

variable {L I V : Type}









theorem parent_true_iff [Fintype V] (S : Stage L I V)
    (F : L → (I → Bool) → Bool) (l : L)
    (x : ((V × Bool) × I) → Bool) :
    parent S F l x = true ↔ ∃ v : V,
      (failed S F l x v).card ≤  S.tolerance l ∧
      S.target l (failed S F l x v).card (child x v false) (child x v true) = true := by
  classical
  simp [parent]



















theorem child_flip_same (x : ((V × Bool) × I) → Bool) (v : V) (c : Bool) (i : I) :
    child (_root_.OAI.Paper320.flip x {((v,c),i)}) v c = _root_.OAI.Paper320.flip (child x v c) {i} := by
  classical
  funext a
  simp [child, _root_.OAI.Paper320.flip]

theorem child_flip_other (x : ((V × Bool) × I) → Bool)
    (v w : V) (c e : Bool) (i : I) (h : (w,e) ≠ (v,c)) :
    child (_root_.OAI.Paper320.flip x {((v,c),i)}) w e = child x w e := by
  classical
  funext a
  have hh : ((w,e),a) ≠ ((v,c),i) := by
    intro he
    exact h (congrArg Prod.fst he)
  simp [child, _root_.OAI.Paper320.flip, hh]

























/- Reindexing lemmas follow the accepted Apache-2.0 source by @yousofy:
   Sol_Paley11987Verified_CompactFiniteProfile11987_actual_seeds_of_label_and_certificate,
   together with Definitions.Def_Paley11987Support_053. -/










end ThreeBoundWitness








end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section
/-
Ordinary-component conditional transfers for the actual guarded Boolean family.
This development uses the shared campaign bit-flip definitions throughout.
-/


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace ThreeBoundConditional
open OAI.Paper320 ThreeBoundWitness ThreeBoundProfiles ThreeBoundPositive
open scoped BigOperators Classical
noncomputable section

variable {L I V : Type} [LinearOrder L] [Fintype I] [Fintype V]









@[simp] theorem ordinary_failed (S : Stage L I V) (F : L → (I → Bool) → Bool)
    (t g l : L) (q : ℕ) (x : ((V × Bool) × I) → Bool) (v : V) :
    failed (ordinaryStage S F t g q) F l x v = guardFailures S F g x v := rfl

@[simp] theorem ordinary_parent_true (S : Stage L I V) (F : L → (I → Bool) → Bool)
    (t g : L) (q : ℕ) (x : ((V × Bool) × I) → Bool) :
    ordinaryParent S F t g q x = true ↔ ∃ v, ordinaryRow S F t g q x v := by
  simp only [ordinaryParent, parent_true_iff, ordinary_failed, ordinaryStage,
    Bool.and_eq_true, ordinaryRow]
  constructor
  · rintro ⟨v,hc,hf,ht⟩
    exact ⟨v, fun c => by cases c <;> assumption, hc⟩
  · rintro ⟨v,ht,hc⟩
    exact ⟨v,hc,ht false,ht true⟩

@[simp] theorem mem_guardFailures (S : Stage L I V) (F : L → (I → Bool) → Bool)
    (g : L) (x : ((V × Bool) × I) → Bool) (v w : V) :
    w ∈ guardFailures S F g x v ↔ S.Adj v w ∧ F g (child x w (S.label v w)) = true := by
  simp [guardFailures]


























theorem ordinary_destroying_cover (S : Stage L I V)
    (F : L → (I → Bool) → Bool) (hF : Nested F) (ti tj gi gj : L)
    (ht : ti ≤  tj) (hg : gj ≤  gi) (qi q : ℕ) (hq : q ≤  qi)
    (x : ((V × Bool) × I) → Bool) (v : V) (hv : ordinaryRow S F tj gj q x v)
    (w : V) (c : Bool) (a : I)
    (hoff : ordinaryParent S F ti gi qi (_root_.OAI.Paper320.flip x {((w,c),a)}) = false) :
    (w = v ∧ F ti (_root_.OAI.Paper320.flip (child x v c) {a}) = false) ∨
      (S.Adj v w ∧ S.label v w = c ∧ F gj (child x w c) = false ∧
        F gi (_root_.OAI.Paper320.flip (child x w c) {a}) = true) := by
  by_cases he : S.Adj v w ∧ S.label v w = c ∧ F gj (child x w c) = false ∧
        F gi (_root_.OAI.Paper320.flip (child x w c) {a}) = true
  · exact Or.inr he
  · have hsub : guardFailures S F gi (_root_.OAI.Paper320.flip x {((w,c),a)}) v ⊆ guardFailures S F gj x v := by
      intro z hz
      obtain ⟨hR,hf⟩ := (mem_guardFailures S F gi _ v z).1 hz
      apply (mem_guardFailures S F gj x v z).2
      refine ⟨hR,?_⟩
      by_cases hp : (z,S.label v z) = (w,c)
      · have hzw : z = w := congrArg Prod.fst hp
        have hl : S.label v z = c := congrArg Prod.snd hp
        subst z
        rw [hl,child_flip_same] at hf
        cases hb : F gj (child x w c) with
        | true => simpa only [hl] using hb
        | false => exact False.elim (he ⟨hR,hl,hb,hf⟩)
      · rw [child_flip_other x w z c (S.label v z) a hp] at hf
        exact hF _ _ hg _ hf
    have hc : (guardFailures S F gi (_root_.OAI.Paper320.flip x {((w,c),a)}) v).card ≤  qi :=
      (Finset.card_le_card hsub).trans (hv.2.trans hq)
    left
    by_cases hw : w = v
    · subst w
      refine ⟨rfl,?_⟩
      cases hf : F ti (_root_.OAI.Paper320.flip (child x v c) {a}) with
      | false => rfl
      | true =>
        have hon : ordinaryParent S F ti gi qi (_root_.OAI.Paper320.flip x {((v,c),a)}) = true := by
          apply (ordinary_parent_true S F ti gi qi _).2
          refine ⟨v,?_,hc⟩
          intro e
          by_cases hec : e = c
          · subst e; simpa only [child_flip_same] using hf
          · rw [child_flip_other x v v c e a (fun h => hec (congrArg Prod.snd h))]
            exact hF _ _ ht _ (hv.1 e)
        rw [hoff] at hon
        contradiction
    · have hon : ordinaryParent S F ti gi qi (_root_.OAI.Paper320.flip x {((w,c),a)}) = true := by
        apply (ordinary_parent_true S F ti gi qi _).2
        refine ⟨v,?_,hc⟩
        intro e
        rw [child_flip_other x w v c e a (fun h => hw (congrArg Prod.fst h).symm)]
        exact hF _ _ ht _ (hv.1 e)
      rw [hoff] at hon
      contradiction


































end
end ThreeBoundConditional




end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
∀ {L I V : Type} [inst : LinearOrder.{0} L] [Fintype.{0} I] [inst_2 : Fintype.{0} V]
  (S : Sensitivity213981Formal.ThreeBoundWitness.Stage L I V) (F : L → (I → Bool) → Bool)
  (hF :
    @Sensitivity213981Formal.ThreeBoundProfiles.Nested L I
      (@PartialOrder.toPreorder.{0} L
        (@SemilatticeInf.toPartialOrder.{0} L
          (@Lattice.toSemilatticeInf.{0} L
            (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
      F)
  (ti tj gi gj : L)
  (ht :
    @LE.le.{0} L
      (@Preorder.toLE.{0} L
        (@PartialOrder.toPreorder.{0} L
          (@SemilatticeInf.toPartialOrder.{0} L
            (@Lattice.toSemilatticeInf.{0} L
              (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst))))))
      ti tj)
  (hg :
    @LE.le.{0} L
      (@Preorder.toLE.{0} L
        (@PartialOrder.toPreorder.{0} L
          (@SemilatticeInf.toPartialOrder.{0} L
            (@Lattice.toSemilatticeInf.{0} L
              (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst))))))
      gj gi)
  (qi q : Nat) (hq : @LE.le.{0} Nat instLENat q qi) (x : Prod.{0, 0} (Prod.{0, 0} V Bool) I → Bool) (v : V)
  (hv : @Sensitivity213981Formal.ThreeBoundConditional.ordinaryRow L I V inst_2 S F tj gj q x v) (w : V) (c : Bool)
  (a : I)
  (hoff :
    @Eq.{1} Bool
      (@Sensitivity213981Formal.ThreeBoundConditional.ordinaryParent L I V inst_2 S F ti gi qi
        (@OAI.Paper320.flip (Prod.{0, 0} (Prod.{0, 0} V Bool) I) x
          (@Singleton.singleton.{0, 0} (Prod.{0, 0} (Prod.{0, 0} V Bool) I)
            (Finset.{0} (Prod.{0, 0} (Prod.{0, 0} V Bool) I))
            (@Finset.instSingleton.{0} (Prod.{0, 0} (Prod.{0, 0} V Bool) I))
            (@Prod.mk.{0, 0} (Prod.{0, 0} V Bool) I (@Prod.mk.{0, 0} V Bool w c) a))))
      Bool.false),
  Or
    (And (@Eq.{1} V w v)
      (@Eq.{1} Bool
        (F ti
          (@OAI.Paper320.flip I (@Sensitivity213981Formal.ThreeBoundWitness.child I V x v c)
            (@Singleton.singleton.{0, 0} I (Finset.{0} I) (@Finset.instSingleton.{0} I) a)))
        Bool.false))
    (And (@Sensitivity213981Formal.ThreeBoundWitness.Stage.Adj L I V S v w)
      (And (@Eq.{1} Bool (@Sensitivity213981Formal.ThreeBoundWitness.Stage.label L I V S v w) c)
        (And (@Eq.{1} Bool (F gj (@Sensitivity213981Formal.ThreeBoundWitness.child I V x w c)) Bool.false)
          (@Eq.{1} Bool
            (F gi
              (@OAI.Paper320.flip I (@Sensitivity213981Formal.ThreeBoundWitness.child I V x w c)
                (@Singleton.singleton.{0, 0} I (Finset.{0} I) (@Finset.instSingleton.{0} I) a)))
            Bool.true)))) := @Sensitivity213981Formal.ThreeBoundConditional.ordinary_destroying_cover
