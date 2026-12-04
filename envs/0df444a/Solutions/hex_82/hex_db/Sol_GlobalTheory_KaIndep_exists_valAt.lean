-- Prove2me | solution 1 for GlobalTheory.KaIndep.exists_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:22:58.863156+00:00
-- url     : https://prove2.me/submissions/2e31e9e6-5a41-4b04-828d-a0ec4b14867c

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
import Theorems.hex_cd.hex_28.Thm_GlobalTheory_KaIndep_degProd_ne_zero
import Theorems.hex_de.hex_1b.Thm_GlobalTheory_KaIndep_exists_framed
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_KeyGeneric_degProd_ne_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_40.hex_dd.Thm_GlobalTheory_T_exists_keyInvariant_algClosed_transversal
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_T_generic_sections_meet_transversally
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable {l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
namespace GlobalTheory.KaIndep
theorem _root_.solution [CharZero K] (hL : Out.Laws) (hA : admitted x.P.g n l l' al) (hb : IsBasis x b) (Ω : Type) [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] (T : Fin x.P.g × Fin (n ^ x.P.g) → Ω) (hT : AlgebraicIndependent K T) :
    ∃ a, ValAt b l l' al Ω T a := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨x', s, hf⟩ := exists_framed b (algebraMap K Ω) T
  obtain ⟨φ, w, hg, b', H, hb', hs⟩ := id hf
  have hA' : admitted x'.P.g n l l' al := by rw [hg]; exact hA
  have hinj : Function.Injective
      (fun p : Fin x'.P.g × Fin (n ^ x.P.g) => ((p.1.cast hg, p.2) : Fin x.P.g × Fin (n ^ x.P.g))) :=
    fun p q hpq => Prod.ext (Fin.ext (congrArg (fun r => (r.1 : ℕ)) hpq)) (congrArg (fun r => r.2) hpq)
  obtain ⟨d, z, ch, hz⟩ := GlobalTheory.T.generic_sections_meet_transversally hL K Ω x x' φ w n b b' (fun p => T (p.1.cast hg, p.2)) s hA.1 H hb hb'
    (hT.comp _ hinj) hs
  obtain ⟨κ, hκ⟩ := GlobalTheory.T.exists_keyInvariant_algClosed_transversal hL Ω x' n l l' al d s z ch hA'
    (Nat.cast_ne_zero.mpr (degProd_ne_zero hA')) hz
  exact ⟨κ, x', s, κ, hf, hκ, rfl⟩
end GlobalTheory.KaIndep
