-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq__7b3c948e12a9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:35.742702+00:00
-- url     : https://prove2.me/submissions/79c01cef-31a4-4927-b558-22658b750ff7

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_cf.hex_0a.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
variable {γ q l s 𝒱}
variable {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {n : ℕ} (d : RedIn γ' κ' γ l n)
variable {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* R) (lam : Λ₀ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
theorem solution {D : E.LineData X} (h : sSup 𝒱 = ⊤) (Λ : Lf γ q l s 𝒱 D) (z : HG (TS γ q l s {⊤}) 1 2)
    (hz : Pb.Rep (sFil (TS γ q l s 𝒱) ((1 : ℕ) : ℤ)) (sFil _ (((1 : ℕ) : ℤ) + 1)) (zz Λ) (resG 𝒱 1 2 z))
    (x : CH.H (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn 2)
    (hx : ∀ (C : Type 1) [Category.{0} C] (G : C ⥤ Thick ((B.schFn q).cr (nlBase R I' γ' l) rfl κ'))
      (Λ : B.CLift (q := q) (b := nlBase R I' γ' l) (ht := rfl) (κ := κ') G D),
      ∃ (z : CH.Cn (G ⋙ (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn) 2) (hz : CH.d _ 2 z = 0),
        (∀ s, (show (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).S _ from z s).1 = Λ.coc c (l * n) s) ∧
        (CH.cx _).cls z hz = (CH.Mor.restrict (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn G).pull 2 x)
    (mm : CH.Mor (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn
      (sq (stdI (TS γ q l s {⊤}) (some ((1 : ℕ) : ℤ)) ((l : A) ^ n)) (stdI (TS γ q l s {⊤}) (some (((1 : ℕ) : ℤ) + 1)) ((l : A) ^ n))) lam)
    (hmm : mm = redSub q s {⊤} d c lam hc 1) :
    redG' (TS γ q l s {⊤}) ((l : A) ^ n) 1 2 z = mm.pull 2 x := by
  subst hmm
  obtain ⟨f, hf, hv, e⟩ := hx _ (Gr d) (redL d Λ)
  exact red_eq d c lam hc h Λ z hz x f hf hv e
