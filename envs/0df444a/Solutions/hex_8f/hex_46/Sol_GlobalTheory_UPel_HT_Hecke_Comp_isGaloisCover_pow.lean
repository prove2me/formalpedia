-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Hecke.Comp.isGaloisCover_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:22.129662+00:00
-- url     : https://prove2.me/submissions/b1c046bb-f9de-4eda-9ea6-8f4b76b63aaf

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProdInjectiveBirigidifiedGaloisIsogenyStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubFiniteFree
import Definitions.hex_c7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreMulKTorsorHarrisTaylorStatement
import Definitions.hex_dc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSqStatement
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorInverseHeckeTranslatesForgetLevel
import Theorems.hex_56.hex_f5.Thm_P2M_GlobalTheory_UPel_HT_Hecke_Comp_transl_one__3b4e2a0e2bce
import Theorems.hex_8f.hex_04.Thm_P2M_GlobalTheory_UPel_HT_Hecke_Comp_transl_mul__4736a96bf9d9
import Theorems.hex_df.hex_91.Thm_GlobalTheory_UPel_HT_Hecke_Comp_transl_pow
import Theorems.hex_ee.hex_73.Thm_GlobalTheory_UPel_HT_Hecke_Comp_isUnit_natCast
import Theorems.hex_b5.hex_1d.Thm_GlobalTheory_UPel_HT_Hecke_Comp_pow_eq_one_of_mem
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_14.hex_5c.Thm_GlobalTheory_UPel_HT_Hecke_heckeSub_finite_free
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_abelianScheme_id_pow_finite_etale_surjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.Comp
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.Hecke.Comp
theorem _root_.solution (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (hkp : k.Coprime p) (hNp : N.Coprime p)
    (s : S ⟶ Sp R) (o : Obj b (N * k * k) s)
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (y y' : Sp K ⟶ o.A.left),
      y ≫ ((𝟙 o.A) ^ k).left = y' ≫ ((𝟙 o.A) ^ k).left →
        ∃! a : heckeSub o LinearMap.id (N * k), y ≫ (transl a.1).left = y') :
    GlobalTheory.ZM.IsGaloisCover (heckeSub o LinearMap.id (N * k)) (fun h => (transl h.1).left) ((𝟙 o.A) ^ k).left := by
  obtain ⟨-, hfin, het, hsurj⟩ := GlobalTheory.abelianScheme_id_pow_finite_etale_surjective S o.A k o.ab
    (isUnit_natCast b s k hkp)
  refine ⟨(heckeSub_finite_free p D R b LinearMap.id k (N * k) hk (Nat.mul_pos hN hk) hkp
      (Nat.Coprime.mul hNp hkp) S s o).1, ?_, ?_, ?_, hfin, het, hsurj, hfib⟩
  · show (transl (1 : 𝟙_ (Over S) ⟶ o.A)).left = 𝟙 _
    rw [transl_one']; rfl
  · intro a c
    show (transl (a.1 * c.1)).left = _
    rw [transl_mul']; rfl
  · intro a
    show (transl a.1 ≫ ((𝟙 o.A) ^ k)).left = _
    rw [transl_pow _ k (pow_eq_one_of_mem o a.1 a.2)]
end GlobalTheory.UPel.HT.Hecke.Comp
