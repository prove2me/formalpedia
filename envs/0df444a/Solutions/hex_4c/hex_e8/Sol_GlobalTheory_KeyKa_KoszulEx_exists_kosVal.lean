-- Prove2me | solution 1 for GlobalTheory.KeyKa.KoszulEx.exists_kosVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:30.780477+00:00
-- url     : https://prove2.me/submissions/a59f6d92-6273-4454-b672-ce3b91db2448

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsUnitField
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_AlternatingSumChooseMulSubPow
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAVStatement
import Definitions.hex_5f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_JacNeZeroIffSpanEqMaximalIdeal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZeros
import Theorems.hex_84.hex_df.Thm_GlobalTheory_KeyKa_KoszulEx_Ex_descend
import Theorems.hex_8e.hex_ce.Thm_GlobalTheory_KeyKa_KoszulEx_count_eq
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_53.hex_56.Thm_GlobalTheory_KeyKa_KoszulEx_kosD_map
import Theorems.hex_51.hex_8d.Thm_GlobalTheory_KeyKa_KoszulEx_resolves_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_dd.hex_77.Thm_GlobalTheory_KeyKa_KoszulCx_koszul_isCx
import Theorems.hex_1f.hex_1e.Thm_GlobalTheory_TorsExists_exists_torsSq
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_TorsionUnique_torsSq_unique
import Theorems.hex_43.hex_6d.Thm_GlobalTheory_alternating_sum_choose_mul_sub_pow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend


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
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KoszulEx
namespace GlobalTheory.KeyKa.KoszulEx
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : KeyIn R) (n l d : ℕ) (s : Fin x.P.g → RR x n) (b : ∀ j, Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (z : Fin d → Pt x) (ch : Fin d → x.P.L.ι), 1 ≤ n → x.P.g * n < l → (∀ j ≤ x.P.g, IsBasis x (b j)) → EtZ x s z ch → d = x.P.g.factorial * n ^ x.P.g ∧ ∃ t : Rˣ, KosVal x l s z ch b t := by
  intro hL R _ _ _ x n l d s b z ch hn hl hb hz
  obtain ⟨⟨m, hm⟩, hcx⟩ := KoszulCx.koszul_isCx R x n l d s b z ch hl hb
  have hD := hcx m hm hz.1 hz.2.1
  let k := IsLocalRing.ResidueField R
  let f : k →+* AlgebraicClosure k := algebraMap _ _
  have H := resolves_map hL R x n l d s b z ch hn hl hb hz m hm (AlgebraicClosure k) (f.comp (IsLocalRing.residue R))
  obtain ⟨t, ht⟩ := GlobalTheory.TorsExists.exists_torsSq R _ kdeg _ hD (Ex.descend f _ (by
    rw [Matrix.map_map, ← RingHom.coe_comp, kosD_map]
    refine Resolves.ex H ?_
    rw [← kosD_map, ← Matrix.map_mul, hD.2, Matrix.map_zero _ (map_zero _)]))
  obtain ⟨-, u, rfl⟩ := GlobalTheory.TorsionUnique.torsSq_unique R _ kdeg _ t t hD ht ht
  refine ⟨?_, u, m, hm, ht⟩
  obtain ⟨_, -, -, e, -⟩ := ht
  have e' := (count_eq (N := fun j => (l - j * n) ^ x.P.g) e).trans
    (GlobalTheory.alternating_sum_choose_mul_sub_pow x.P.g n l hl.le)
  exact_mod_cast e'
end GlobalTheory.KeyKa.KoszulEx
