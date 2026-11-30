-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.trHl_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:55.036642+00:00
-- url     : https://prove2.me/submissions/06e398fa-12dd-4a4c-be3a-73b7a1c8e63d

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
variable (l : ℕ) [Fact l.Prime]
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.EtC.Tr
namespace _root_.GlobalTheory.EtC.Tr
theorem _root_.solution {Z X : Scheme.{0}} {f : Z ⟶ X} {n i : ℤ}
    (h : _root_.GlobalTheory.EtC.Tr.RedCompat l f n i) :
    _root_.GlobalTheory.EtC.Tr.IsTrHl l f n i (_root_.GlobalTheory.EtC.Tr.trHl l f n i) := by
  apply _root_.GlobalTheory.EtC.pick_spec
  refine ⟨{ toFun := fun x => ⟨fun k => _root_.GlobalTheory.EtC.Tr.trHt (l ^ k) f n i (x.1 k), ?_⟩
            map_add' := ?_
            map_smul' := ?_ }, fun x k => rfl⟩
  · intro k
    show _root_.GlobalTheory.EtC.red (l ^ (k + 1)) (l ^ k) (_root_.GlobalTheory.EtC.sch.obj X) n i
        (_root_.GlobalTheory.EtC.Tr.trHt (l ^ (k + 1)) f n i (x.1 (k + 1))) =
      _root_.GlobalTheory.EtC.Tr.trHt (l ^ k) f n i (x.1 k)
    rw [h k (x.1 (k + 1))]
    congr 1
    exact x.2 k
  · intro x y
    apply Subtype.ext
    funext k
    exact map_add (_root_.GlobalTheory.EtC.Tr.trHt (l ^ k) f n i) (x.1 k) (y.1 k)
  · intro r x
    apply Subtype.ext
    funext k
    have h1 := _root_.GlobalTheory.EtC.HtL.smul_eq l k k le_rfl
      (_root_.GlobalTheory.EtC.sch.obj Z) n i r (x.1 k)
    have h2 := _root_.GlobalTheory.EtC.HtL.smul_eq l k k le_rfl
      (_root_.GlobalTheory.EtC.sch.obj X) n i r (_root_.GlobalTheory.EtC.Tr.trHt (l ^ k) f n i (x.1 k))
    exact (congrArg (_root_.GlobalTheory.EtC.Tr.trHt (l ^ k) f n i) h1).trans
      ((map_nsmul _ _ _).trans h2.symm)
end _root_.GlobalTheory.EtC.Tr
end GlobalTheory.EtC.Tr
