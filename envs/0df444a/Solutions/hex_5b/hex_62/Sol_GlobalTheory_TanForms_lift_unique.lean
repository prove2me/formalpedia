-- Prove2me | solution 1 for GlobalTheory.TanForms.lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:01.711335+00:00
-- url     : https://prove2.me/submissions/8457db55-e679-4fce-b6cf-bce5885ab879

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_f9.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueRingHomOfSqZeroExtPointAffineStatement
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationSqZeroPointsUnitToPointStatement
import Definitions.hex_0e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOneFormsIsBaseChangeTangentRep
import Theorems.hex_ee.hex_1f.Thm_GlobalTheory_TanForms_pt_lifts
import Theorems.hex_c2.hex_88.Thm_GlobalTheory_TanForms_pt_inj
import Theorems.hex_35.hex_38.Thm_GlobalTheory_TanForms_back_spec
import Theorems.hex_b2.hex_86.Thm_GlobalTheory_TanForms_key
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanForms
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {W : Type} [AddCommGroup W] [Module R W]
variable (tr : TanRep A W) {τ : TrTy A} (hb : TrBij A τ) (hn : TrNat A τ) (U : A.left.affineOpens)
  {M : Type} [AddCommGroup M] [Module (Sec A.hom U.1) M] [Module (Sec A.hom U.1)ᵐᵒᵖ M]
  [IsCentralScalar (Sec A.hom U.1) M] [Module R M] [IsScalarTower R (Sec A.hom U.1) M]
include hb hn
namespace GlobalTheory.TanForms
theorem _root_.solution (ψ ψ' : Ω[Sec A.hom U.1⁄R] →ₗ[Sec A.hom U.1] M)
    (h : (ψ.restrictScalars R) ∘ₗ eU tr τ U = (ψ'.restrictScalars R) ∘ₗ eU tr τ U) : ψ = ψ' := by
  rw [← key tr hb hn U, ← key tr hb hn U] at h
  have s1 := back_spec U hb _ (pt_lifts A U (ψ.compDer (D R (Sec A.hom U.1))))
  have s2 := back_spec U hb _ (pt_lifts A U (ψ'.compDer (D R (Sec A.hom U.1))))
  obtain ⟨_, _, hu⟩ := tr.bij (B := Sec A.hom U.1) (M := M)
    (tr.Φ (back A U τ (pt A U (ψ.compDer (D R (Sec A.hom U.1))))))
  have e := (hu _ ⟨s1.1, rfl⟩).trans (hu _ ⟨s2.1, h.symm⟩).symm
  have e' : pt A U (ψ.compDer (D R (Sec A.hom U.1))) = pt A U (ψ'.compDer (D R (Sec A.hom U.1))) := by
    rw [← s1.2, ← s2.2, e]
  exact Derivation.liftKaehlerDifferential_unique _ _ (pt_inj A U _ _ e')
end GlobalTheory.TanForms
