-- Prove2me | solution 1 for GlobalTheory.CechBC.widePullback_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:25:50.121347+00:00
-- url     : https://prove2.me/submissions/f5455643-d4d3-4df8-ad63-c59c97f4dc96

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CechBC
universe v u
namespace GlobalTheory.CechBC
theorem _root_.solution {C : Type u} [Category.{v} C] {Y X Y' X' : C}
    {a : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {b : X' ⟶ X} (hP : IsPullback a f' f b) (n : ℕ)
    [HasWidePullback X' (fun _ : Fin (n + 1) => Y') (fun _ => f')]
    [HasWidePullback X (fun _ : Fin (n + 1) => Y) (fun _ => f)] :
    IsPullback
      (WidePullback.lift (WidePullback.base (fun _ : Fin (n + 1) => f') ≫ b)
        (fun i => WidePullback.π (fun _ : Fin (n + 1) => f') i ≫ a)
        (fun i => by rw [Category.assoc, hP.w, ← Category.assoc, WidePullback.π_arrow]))
      (WidePullback.base (fun _ : Fin (n + 1) => f')) (WidePullback.base (fun _ : Fin (n + 1) => f)) b := by
  refine IsPullback.of_isLimit' ⟨WidePullback.lift_base _ _ _ _⟩ (PullbackCone.IsLimit.mk _
    (fun s => WidePullback.lift s.snd
      (fun i => hP.lift (s.fst ≫ WidePullback.π _ i) s.snd
        (by rw [Category.assoc, WidePullback.π_arrow, s.condition]))
      (fun i => hP.lift_snd _ _ _)) ?_ ?_ ?_)
  · intro s
    apply WidePullback.hom_ext
    · intro j
      rw [Category.assoc, WidePullback.lift_π, ← Category.assoc, WidePullback.lift_π, IsPullback.lift_fst]
    · rw [Category.assoc, WidePullback.lift_base, ← Category.assoc, WidePullback.lift_base, s.condition]
  · intro s
    exact WidePullback.lift_base _ _ _ _
  · intro s m h1 h2
    apply WidePullback.hom_ext
    · intro j
      apply hP.hom_ext
      · rw [WidePullback.lift_π, IsPullback.lift_fst, ← h1, Category.assoc, Category.assoc, WidePullback.lift_π]
      · rw [WidePullback.lift_π, IsPullback.lift_snd, Category.assoc, WidePullback.π_arrow, h2]
    · rw [WidePullback.lift_base, h2]
end GlobalTheory.CechBC
