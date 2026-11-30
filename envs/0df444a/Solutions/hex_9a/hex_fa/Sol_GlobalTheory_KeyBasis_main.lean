-- Prove2me | solution 1 for GlobalTheory.KeyBasis.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:57.791074+00:00
-- url     : https://prove2.me/submissions/287fb432-204e-41e1-82c8-5740e759146b

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Theorems.hex_67.hex_cb.Thm_GlobalTheory_KeyBasis_coords_comp
import Theorems.hex_cf.hex_1b.Thm_GlobalTheory_KeyBasis_coords_single
import Theorems.hex_cc.hex_bc.Thm_GlobalTheory_KeyBasis_exists_good_basis
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyBasis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
namespace GlobalTheory.KeyBasis
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : KeyIn R) (l : ℕ), 1 ≤ l → (∃ b : Fin (l ^ x.P.g) → RR x l, IsBasis x b) ∧ ∀ b : Fin (l ^ x.P.g) → RR x l, IsBasis x b → ∀ (R' : Type) [CommRing R'] (f : R →+* R') (x' : KeyIn R') φ w (b' : Fin (l ^ x.P.g) → RR x' l), KeyVia x' x f φ w → (∀ k, SecVia x' x φ w (b' k) (b k)) → IsBasis x' b' := by
  intro hLaws R _ _ _ x l hl
  obtain ⟨b₀, h₀, H₀⟩ := exists_good_basis hLaws.secBaseChange R x l hl
  refine ⟨⟨b₀, h₀⟩, fun b hb R' _ f x' φ w b' hK hb' => ?_⟩
  obtain ⟨hex, -, hco⟩ := (KeyVia.main R R' x x' f).2 φ w hK
  choose b₀' hb₀' _ using fun k => hex l (b₀ k)
  have h₀' := H₀ R' f x' φ w b₀' hK hb₀'
  choose A hA _ using fun k => h₀ (b k)
  choose B hB _ using fun k => hb (b₀ k)
  have hAB : Matrix.of A * Matrix.of B = 1 := by
    ext k k'
    have e := (hb (b k)).unique (coords_comp x (A := Matrix.of B) hB (hA k)) (coords_single x b k)
    refine Eq.trans ?_ ((congrFun e k').trans ?_)
    · rfl
    · rw [Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
  have hA' : ∀ k, Coords x' b₀' (((Matrix.of A).map f) k) (b' k).f := fun k =>
    hco l _ b₀ b₀' (b k) (b' k) (A k) hb₀' (hb' k) (hA k)
  have hB' : ∀ k, Coords x' b' (((Matrix.of B).map f) k) (b₀' k).f := fun k =>
    hco l _ b b' (b₀ k) (b₀' k) (B k) hb' (hb₀' k) (hB k)
  have hAB' : (Matrix.of A).map f * (Matrix.of B).map f = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero f) (map_one f)]
  intro s
  obtain ⟨c, hc, hu⟩ := h₀' s
  refine ⟨_, coords_comp x' hB' hc, fun d hd => ?_⟩
  rw [← hu _ (coords_comp x' hA' hd), Matrix.vecMul_vecMul, hAB', Matrix.vecMul_one]
end GlobalTheory.KeyBasis
