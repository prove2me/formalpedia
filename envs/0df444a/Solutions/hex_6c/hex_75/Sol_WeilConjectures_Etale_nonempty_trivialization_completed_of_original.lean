-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_trivialization_completed_of_original
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:03.859155+00:00
-- url     : https://prove2.me/submissions/5d909925-acdf-4640-9d91-782c869cb81e

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_trivialization_completed_of_original`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- A level zero splitting over $V'$ gives a level zero trivialization over $\hat U$ -/
theorem _root_.solution (A : Type) [CommRing A] [IsLocalRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (tc : TruncationComparison A V eC)
    {Vprime : Scheme.{0}} (π : Vprime ⟶ (originalOpen A V).toScheme) [Etale π] (r : ℕ)
    (h0 : Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen A V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Polynomial.henselianPowerIdeal A (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ π inferInstance) ≅ splitObject (originalLevel A V 0) r)) :
    letI : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
      (formalCompletionMap A eC).toAlgebra
    Nonempty (Trivialization (completedOpen A V eC) (completedObject (S := PowerSeries A) π) r 0) := by
  letI : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
    (formalCompletionMap A eC).toAlgebra
  obtain ⟨h0⟩ := h0
  let g := formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A) ∣_
    originalOpen A V
  let E0 : (originalOpen A V).toScheme.Etale := MorphismProperty.Over.mk ⊤ π inferInstance
  let oi := pullback.fst (originalOpen A V).ι
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (0 + 1)))))
  let li := levelInclusion (completedOpen A V eC) 0
  have sq := completedCover_square (R := Polynomial.henselianOrigin A) (S := PowerSeries A) π
  let i1 : completedObject (S := PowerSeries A) π ≅ (smallEtaleBaseChange g).obj E0 :=
    MorphismProperty.Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  let i2 := (smallEtaleBaseChange li).mapIso i1
  let i3 : (smallEtaleBaseChange li).obj ((smallEtaleBaseChange g).obj E0) ≅
      (smallEtaleBaseChange (li ≫ g)).obj E0 :=
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) li g).app E0).symm
  have hb : li ≫ g = (tc.base 0).hom ≫ oi := (tc.base_original 0).symm
  let i4 : (smallEtaleBaseChange (li ≫ g)).obj E0 ≅
      (smallEtaleBaseChange ((tc.base 0).hom ≫ oi)).obj E0 :=
    eqToIso (congrArg (fun φ ↦ (smallEtaleBaseChange φ).obj E0) hb)
  let i5 : (smallEtaleBaseChange ((tc.base 0).hom ≫ oi)).obj E0 ≅
      (smallEtaleBaseChange (tc.base 0).hom).obj ((smallEtaleBaseChange oi).obj E0) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) (tc.base 0).hom oi).app E0
  let i6 := (smallEtaleBaseChange (tc.base 0).hom).mapIso h0
  let i7 := splitBaseChangeIso (tc.base 0).hom r
  exact ⟨i2 ≪≫ i3 ≪≫ i4 ≪≫ i5 ≪≫ i6 ≪≫ i7⟩

end WeilConjectures.Etale
end

end
