-- Prove2me | solution 1 for GlobalTheory.KeyKa.KoszulEx.resolves_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:25.349173+00:00
-- url     : https://prove2.me/submissions/17dd8c7f-4cd6-47d3-be7b-65e82d295adb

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
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_scale
import Theorems.hex_89.hex_01.Thm_GlobalTheory_KeyKa_KoszulEx_resolves_field
import Theorems.hex_78.hex_c2.Thm_GlobalTheory_KeyKa_KoszulEx_secVia_mul
import Theorems.hex_95.hex_6a.Thm_GlobalTheory_KeyKa_KoszulEx_isBasis_cast
import Theorems.hex_05.hex_55.Thm_GlobalTheory_KeyKa_KoszulEx_coords_cast
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_8d.hex_cd.Thm_GlobalTheory_KeyKa_KoszulCx_cast_step
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_KeyKa_etZ_baseChange
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KoszulEx
namespace GlobalTheory.KeyKa.KoszulEx
theorem _root_.solution (hL : Out.Laws) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : KeyIn R)
    (n l d : ℕ) (s : Fin x.P.g → RR x n) (b : ∀ j, Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (z : Fin d → Pt x)
    (ch : Fin d → x.P.L.ι) (hn : 1 ≤ n) (hl : x.P.g * n < l) (hb : ∀ j ≤ x.P.g, IsBasis x (b j)) (hz : EtZ x s z ch)
    (m) (hm : IsMul x l s b m) (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K) :
    Resolves (N := fun j => (l - j * n) ^ x.P.g) (fun i j j' => (m i j j').map f)
      ((Matrix.of fun a k => valT (T := R) (z a).left (x.P.L.U (ch a)) ((b 0 k).f (ch a))).map f) := by
  obtain ⟨x', hx'⟩ := GlobalTheory.KeyPow.keyIn_baseChange hL.polBaseChange R K x f
  obtain ⟨hv₁, hv₂⟩ := GlobalTheory.KeyVia.main R K x x' f
  obtain ⟨φ, w, hw⟩ := hv₁.1 hx'
  obtain ⟨hsec, -, hco⟩ := hv₂ φ w hw
  have hg : x'.P.g = x.P.g := hw.2.1
  choose pb hpb using fun l s => (hsec l s).exists
  have hN : ∀ j, (l - j * n) ^ x'.P.g = (l - j * n) ^ x.P.g := fun j => congrArg ((l - j * n) ^ ·) hg
  let s' : Fin x'.P.g → RR x' n := fun i => pb n (s (i.cast hg))
  let b' : ∀ j, Fin ((l - j * n) ^ x'.P.g) → RR x' (l - j * n) := fun j k => pb _ (b j (k.cast (hN j)))
  obtain ⟨z', ch', u, hz', -, hu⟩ := etZ_baseChange R K x x' f φ w n d hg s s' z ch hw (fun i => hpb _ _) hz
  have hb' : ∀ j ≤ x'.P.g, IsBasis x' (b' j) := fun j hj => by
    have hj' : j ≤ x.P.g := hg ▸ hj
    have h1 : 1 ≤ l - j * n := by
      have := Nat.mul_le_mul_right n hj'
      omega
    exact isBasis_cast (hN j) ((GlobalTheory.KeyBasis.main hL R x (l - j * n) h1).2 (b j) (hb j hj') K f x' φ w
      (fun k => pb _ (b j k)) hw fun k => hpb _ _)
  have hm' : IsMul x' l s' b' (fun i j j' k k' => f (m (i.cast hg) j j' (k.cast (hN j)) (k'.cast (hN j')))) := by
    intro i j hj k
    have hj' : j < x.P.g := hg ▸ hj
    exact coords_cast (hN j) (hco _ _ (b j) (fun k => pb _ (b j k)) _ _ _ (fun k => hpb _ _)
      (secVia_mul (KoszulCx.cast_step hl hj') (hpb _ (s (i.cast hg))) (hpb _ (b (j + 1) (k.cast (hN (j + 1))))))
      (hm (i.cast hg) j hj' (k.cast (hN (j + 1)))))
  have H := resolves_field hL K x' n l d s' b' z' ch' hn (hg.symm ▸ hl) hb' hz' _ hm'
  refine Resolves.cast hg (fun j => l - j * n) _ _ (H.scale (fun a => u a ^ (l - 0 * n)) fun a k => ?_)
  exact (congrArg (_ * ·) (Units.val_pow_eq_pow_val _ _)).trans (hu _ _ _ a (hpb _ _))
end GlobalTheory.KeyKa.KoszulEx
