-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lext_HExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:23.465788+00:00
-- url     : https://prove2.me/submissions/2e537877-e0d4-42c5-9fbe-b57e9c6b5e77

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_91.hex_8c.Thm_Formalism_MainNotions_LiftingTheory_lext_lam
import Theorems.hex_b4.hex_e5.Thm_Formalism_MainNotions_LiftingTheory_lext_isExtOf
import Theorems.hex_58.hex_33.Thm_Formalism_MainNotions_LiftingTheory_lext_crys
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [IsTopologicalRing LL] [FiniteDimensional Qp LL] (W : LocWach PD LL O v n)
    (h1 : IsCrys PD W.one.ρ) : liftb_HExt W := by
  intro T c hT hc
  obtain ⟨e, lam, hTe, hle, hlam⟩ := lext_lam W
  obtain ⟨x₀, hx₀⟩ := hc.2.2
  refine ⟨lext_Tp T W.one lam c hc.1 hlam, lext_ι T W.one lam c hc.1 hlam,
    lext_π T W.one lam c hc.1 hlam W.one_triv, ?_, lext_isExtOf W T c hc.1 e lam hTe hle hlam⟩
  exact lext_crys T.ρ W.one.ρ _ lam c W.one_triv (fun g z => rfl) x₀ hx₀ hT h1
end Formalism.MainNotions.LiftingTheory
