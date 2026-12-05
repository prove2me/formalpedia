-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.coc_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:02:07.387259+00:00
-- url     : https://prove2.me/submissions/a46b6247-cc37-4ca7-8fbb-3b5fc956c754

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Theorems.hex_ae.hex_54.Thm_CrystallineSemistableComparison_E_Main_logEx
import Theorems.hex_b9.hex_8c.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_st2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
namespace CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
section
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X} (n : ℕ)
theorem log_eq (Λ : E.Lift G D) (w : Cn (G ⋙ modF (AcrEl (PX q κ) n)) 2) (hw : Λ.IsCoc n w) (s : ComposableArrows C 2)
    (y : (G.obj (s.obj (Fin.last 2))).1.obj.Acr n)
    (hy : y = B.dlog (B.DD false (G.obj (s.obj (Fin.last 2))).1.obj n) (l * n) ((GlobalTheory.CompanionTheory.FirstChernComparison.lam false n Λ).r s).val) :
    y = E.acrVal G n (s.obj (Fin.last 2)) (w s) :=
  (E.Main.logEx l _ n).2.1 _ _ _ (GlobalTheory.CompanionTheory.FirstChernComparison.st2 false n Λ s y hy) (hw s)
end
end CrystallineSemistableComparison.HT
end
end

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X} (n : ℕ)
theorem solution (Λ : E.Lift G D) (w : Cn (G ⋙ modF (AcrEl (PX q κ) n)) 2) (hw : Λ.IsCoc n w)
    (z' : Cn (G ⋙ modF (AcrEl (PX q κ) n)) 2)
    (hz' : ∀ s, z' s = (B.βMor (B.schFn q) κ false n).τ _ ((GlobalTheory.CompanionTheory.FirstChernComparison.lam false n Λ).coc ((base l).cris n) (l * n) s))
    (s : ComposableArrows C 2) : z' s = w s := by
  exact log_eq n Λ w hw s _ (hz' s)
