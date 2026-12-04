-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.o_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:15.451484+00:00
-- url     : https://prove2.me/submissions/f097cce2-e8bd-4211-9bfa-ff7434fc4b90

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution (h : OL l O) (Q : ObjectProperty (Thick (smFun X q))) (m : ℕ) (hQ : ∀ T, Q T → Good (l := l) T m)
    (P : ObjectProperty (Thick (Lm h q m))) (hP : ∀ T, P ((GF h Q m hQ).obj T)) (b : IdF (sP Q).A)
    (hb : ∀ T, (IdF.span (sP Q).A ((l : O) ^ m)).S T ≤ b.S T) (T : Q.FullSubcategory)
    (hle : b.S T ≤ (IdF.span (sP Q).A ((l : O) ^ m)).S T) :
    Function.Bijective (((gQ h Q m hQ P hP).o b hb).τ T) := by
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (show GB (l := l) T.obj m from x)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (show GB (l := l) T.obj m from y)
    have e : Ideal.Quotient.mk (b.S T) (show (sP Q).A.obj T from a) = Ideal.Quotient.mk (b.S T) (show (sP Q).A.obj T from c) :=
      congrArg Subtype.val hxy
    exact Ideal.Quotient.eq.2 ((lm_eq_span Q m T).ge (hle (Ideal.Quotient.eq.1 e)))
  · rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk (lm (l := l) T.obj m) a, Subtype.ext rfl⟩
end GlobalTheory.CompanionTheory.DisoHm
