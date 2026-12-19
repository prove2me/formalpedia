-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.UpAll.autQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:41:18.575033+00:00
-- url     : https://prove2.me/submissions/ade5d1e5-3cfd-48ce-b830-b71938bda352

import Definitions.hex_4a.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_NewtonThorneSym
import Definitions.hex_66.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_IsAutQ
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_GaloisRepRankTwoRealOf
import Definitions.hex_e0.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_Sym3AutKOf
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc
namespace UpperTheory.V.Z.Bc
namespace UpAll
theorem _root_.solution (h : UpAll) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} {n : ℕ}
    (hn : 1 ≤ n) {r : G ℚ Ω →* GL (Fin n) (Qbar l)} (ha : IsAutR ι r) : IsAutQ ι r := by
  intro hr K _ _ _ i _ _ hK hirr
  haveI : IsAlgClosure K Ω := ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  exact h ℚ K Ω l ι hK n hn r hr ha hirr
end UpAll
end UpperTheory.V.Z.Bc
