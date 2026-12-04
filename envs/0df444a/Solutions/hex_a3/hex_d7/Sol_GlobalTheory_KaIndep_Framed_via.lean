-- Prove2me | solution 1 for GlobalTheory.KaIndep.Framed.via
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:40.929491+00:00
-- url     : https://prove2.me/submissions/737e4af1-507a-42b3-8dc2-439a02cb8f7a

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_97.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuplesStatement
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversalStatement
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversallyStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAlgHomOfIsTranscendenceBasis
import Definitions.hex_46.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantIndependentOfSections
import Theorems.hex_b4.hex_f5.Thm_GlobalTheory_KaIndep_eq_of_coords
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_KeyGeneric_keyVia_cancel
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_KeyLine_keyVia_cancel
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaIndep
variable {K : Type} [Field K] {x : KeyIn K} {n : ℕ}
variable {b : Fin (n ^ x.P.g) → RR x n}
namespace GlobalTheory.KaIndep
namespace Framed
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {f : K →+* R} {j : R →+* R'}
    {T : Fin x.P.g × Fin (n ^ x.P.g) → R} {x' : KeyIn R} {s : Fin x'.P.g → RR x' n} {x'' : KeyIn R'}
    {s' : Fin x''.P.g → RR x'' n} (h : Framed b f T x' s) (h' : Framed b (j.comp f) (j ∘ T) x'' s') :
    ∃ φ w, ∃ hg : x''.P.g = x'.P.g, KeyVia x'' x' j φ w ∧ ∀ i, SecVia x'' x' φ w (s' i) (s (i.cast hg)) := by
  obtain ⟨φ1, w1, hg1, b1, H1, hb1, hs1⟩ := h
  obtain ⟨φ2, w2, hg2, b2, H2, hb2, hs2⟩ := h'
  obtain ⟨φ, w, H, -, hsec⟩ := GlobalTheory.KaLift.keyVia_cancel H1 H2
  have hg : x''.P.g = x'.P.g := hg2.trans hg1.symm
  refine ⟨φ, w, hg, H, fun i => ?_⟩
  have hb : ∀ k, SecVia x'' x' φ w (b2 k) (b1 k) := fun k => hsec n (b k) (b1 k) (b2 k) (hb1 k) (hb2 k)
  have M := (GlobalTheory.KeyVia.main R R' x' x'' j).2 φ w H
  obtain ⟨t, ht, -⟩ := M.1 n (s (i.cast hg))
  have hc := M.2.2 n (n ^ x.P.g) b1 b2 (s (i.cast hg)) t (fun k => T ((i.cast hg).cast hg1, k)) hb ht (hs1 _)
  have e : (i.cast hg).cast hg1 = i.cast hg2 := Fin.ext rfl
  rw [e] at hc
  have ht' : t = s' i := eq_of_coords hc (hs2 i)
  rw [← ht']
  exact ht
end Framed
end GlobalTheory.KaIndep
