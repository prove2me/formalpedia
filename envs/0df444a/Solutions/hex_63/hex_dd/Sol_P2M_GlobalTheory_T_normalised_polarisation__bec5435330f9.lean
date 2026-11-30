-- Prove2me | solution 1 for P2M_GlobalTheory_T_normalised_polarisation__bec5435330f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:31.021559+00:00
-- url     : https://prove2.me/submissions/164ad92a-f9be-4cee-8b7a-988d29f0189e

import Mathlib
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisationStatement
import Theorems.hex_6c.hex_1b.Thm_GlobalTheory_PrimNormPol_normalised_polarisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (K : Type) [Field K] (P : Out.PolAV (Sp K)) (w w' : P.A ⟶ P.A), IsMonHom w → IsMonHom w' → w * w' = 𝟙 P.A → LBIso (cubeLB P.A ![fst P.A P.A ≫ w, snd P.A P.A] P.L) (cubeLB P.A ![fst P.A P.A, snd P.A P.A ≫ w'] P.L) → ∀ M : LB P.A.left, M = cubeLB P.A ![𝟙 P.A, w] P.L → M.IsLB ∧ Out.Rigidified P.A M ∧ Out.Sym P.A M ∧ Out.RelAmple P.A M ∧ Out.KTriv P.A M ∧ LBIso (abelian₂ P.A M) (abelian₂ P.A P.L) ∧ LBIso M (cubeLB P.A ![𝟙 P.A, w] M) ∧ LBIso (cubeLB P.A ![fst P.A P.A ≫ w, snd P.A P.A] M) (cubeLB P.A ![fst P.A P.A, snd P.A P.A ≫ w'] M) := by
  first | exact @GlobalTheory.PrimNormPol.normalised_polarisation | exact GlobalTheory.PrimNormPol.normalised_polarisation | (intros; apply GlobalTheory.PrimNormPol.normalised_polarisation <;> assumption)
end _root_.GlobalTheory.T
