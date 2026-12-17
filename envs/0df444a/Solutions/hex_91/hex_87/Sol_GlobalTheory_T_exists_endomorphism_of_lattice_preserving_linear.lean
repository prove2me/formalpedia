-- Prove2me | solution 1 for GlobalTheory.T.exists_endomorphism_of_lattice_preserving_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:13.599336+00:00
-- url     : https://prove2.me/submissions/33a78aa3-45a4-42b3-9306-94c6beef4cea

import Mathlib
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndomorphismOfLatticePreservingLinear
import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_88.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndomorphismOfLatticePreservingLinearStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_33.hex_b2.Thm_GlobalTheory_HolUnifEnd_exists_isMonHom_of_map_lattice
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_7e.hex_5a.Thm_GlobalTheory_RealMult_Obj_exists_isMonHom_of_map_lattice
import Theorems.hex_ef.hex_82.Thm_GlobalTheory_UnifEndo_exists_isMonHom_of_map_lattice
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_exists_isMonHom_of_map_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (g : ℕ) (u : HolUnif A L g)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ l ∈ u.Λ, F l ∈ u.Λ) → ∃ f : A ⟶ A, IsMonHom f ∧ ∀ z, u.ex (F z) = u.ex z ≫ f := by
  first | exact @GlobalTheory.UnifEndo.exists_isMonHom_of_map_lattice | exact GlobalTheory.UnifEndo.exists_isMonHom_of_map_lattice | (intros; apply GlobalTheory.UnifEndo.exists_isMonHom_of_map_lattice <;> assumption)
end _root_.GlobalTheory.T
