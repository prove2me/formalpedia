-- Prove2me | solution 1 for GlobalTheory.CompHt.FormalChar.exists_tv_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:05:23.210491+00:00
-- url     : https://prove2.me/submissions/510e453a-5f3c-44b1-af4d-8c3d6e8c9533

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Theorems.hex_64.hex_cc.Thm_GlobalTheory_CompHt_FormalChar_exists_character_of_rel
import Theorems.hex_db.hex_9c.Thm_GlobalTheory_CompHt_FormalChar_exists_connected_part
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_CompHt_FormalChar_exists_tv
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_c6.hex_98.Thm_GlobalTheory_CompHt_FormalChar_nilpotent_quot
import Theorems.hex_ec.hex_90.Thm_GlobalTheory_CompHt_FormalChar_exists_limOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_FlatComplete_isAdicComplete_of_finite_flat
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_99.hex_5d.Thm_GlobalTheory_GmPoints_unitOf_ptMap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_aa.Thm_GlobalTheory_SeriesCharacter_exists_character_of_rel
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_SeriesCharacter_exists_connected_part
import Theorems.hex_ba.hex_e2.Thm_GlobalTheory_SeriesValue_nilpotent_quot
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_87.hex_67.Thm_P2M_GlobalTheory_KernelNoTorsion_torsion__pow_0f791edbd64c
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.FormalChar
open GlobalTheory.KernelNoTorsion GlobalTheory.TorsionCharacter GlobalTheory.TangentPow GlobalTheory.GmPoints
variable {p : ℕ} {O : Type} [CommRing O] {G : Over (Sp O)}
  (Val : ∀ (R : Type) [CommRing R] [Algebra O R], (specO O R ⟶ G) → R → Prop)
variable {Val}
variable [GrpObj G]
  (hmap : ∀ (R R' : Type) [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R'] (θ : R →ₐ[O] R') g k,
    Val R g k → Val R' (ptMap θ ≫ g) (θ k))
  (huniq : ∀ (R : Type) [CommRing R] [Algebra O R] g k k', Val R g k → Val R g k' → k = k')
  (hone : ∀ (R : Type) [CommRing R] [Algebra O R], IsNilpotent (p : R) → Val R 1 1)
  (hmul : ∀ (R : Type) [CommRing R] [Algebra O R] g g' k k', Val R g k → Val R g' k' → Val R (g * g') (k * k'))
  (hex : ∀ (R : Type) [CommRing R] [Algebra O R], IsNilpotent (p : R) → ∀ I : Ideal R, IsNilpotent I →
    ∀ g, ptMap (Ideal.Quotient.mkₐ O I) ≫ g = 1 → ∃ k, Val R g k)
include hmap huniq hone hmul hex
namespace GlobalTheory.CompHt.FormalChar
theorem _root_.solution {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} [Algebra O C]
    (hv : v.Integers O) (hp : p ≠ 0) [hc : IsAdicComplete (Ideal.span {(p : O)}) O] [IsCommMonObj G]
    (hG : ∀ N, 1 ≤ N → IsFinite (torsion G N).hom ∧ Flat (torsion G N).hom) :
    ∃ χ : Tv G p, ∀ (n : ℕ) (R : Type) [CommRing R] [Algebra O R], (p : R) ^ n = 0 →
      ∀ w : specO O (DualNumber R) ⟶ torsion G (p ^ n),
        ptMap (TrivSqZeroExt.fstHom O R R) ≫ w ≫ torsion.ι G (p ^ n) = 1 →
        ∀ k, Val _ (w ≫ torsion.ι G (p ^ n)) k → (unitOf (w ≫ χ.χ n) : DualNumber R) = k := by
  have : IsDomain O := hv.hom_inj.isDomain _
  have := ValuationRing.of_integers v hv
  obtain ⟨κ, hκ⟩ := exists_character_of_rel (N := specO O O ⟶ G) (F := C)
    (fun g c => ∃ k : O, LimOf p Val g k ∧ c = algebraMap O C k)
    ⟨1, fun R _ _ θ hR => by rw [MonObj.comp_one, map_one]; exact hone R hR, (map_one _).symm⟩
    (by
      rintro g g' _ _ ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
      refine ⟨k * k', fun R _ _ θ hR => ?_, (map_mul _ _ _).symm⟩
      rw [MonObj.comp_mul, map_mul]
      exact hmul _ _ _ _ _ (hk R θ hR) (hk' R θ hR))
    (by
      rintro g _ _ ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
      refine congrArg _ (sub_eq_zero.1 (IsHausdorff.haus' (I := Ideal.span {(p : O)}) _ fun n => ?_))
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact Ideal.Quotient.eq.1 (huniq _ _ _ _ (hk _ (Ideal.Quotient.mkₐ O _) (nilpotent_quot n))
        (hk' _ (Ideal.Quotient.mkₐ O _) (nilpotent_quot n))))
  obtain ⟨χ, hχ⟩ := exists_tv hv hp G hG κ
  refine ⟨χ, fun n R _ _ hR w hw k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hG (p ^ n) (Nat.pos_of_ne_zero (pow_ne_zero n hp))
  obtain ⟨A, _, _, X, I, m, _, _, hsep, hX, hI, hl⟩ := exists_connected_part hv hp G (p ^ n) (pow_ne_zero n hp)
  have hAc : IsAdicComplete (Ideal.span {(p : A)}) A := by
    have := FlatComplete.isAdicComplete_of_finite_flat _ _ hc A
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  obtain ⟨a, ha⟩ := exists_limOf hmap huniq hex I hI _ hX
  have e : (unitOf (X ≫ χ.χ n) : A) = a := hsep _ _ fun φ => hv.hom_inj (by
    rw [← unitOf_ptMap, ← Category.assoc, hχ, Category.assoc]
    refine hκ _ _ (p ^ n) (pow_ne_zero n hp) ?_ ⟨_, ha.map φ, rfl⟩
    rw [← MonObj.comp_pow, ← MonObj.comp_pow, torsionι_pow, MonObj.comp_one, MonObj.comp_one])
  obtain ⟨ψ, rfl⟩ := hl R w hw
  rw [Category.assoc, unitOf_ptMap, e]
  rw [Category.assoc] at hk
  refine huniq _ _ _ _ (ha _ ψ ⟨n, ?_⟩) hk
  rw [← map_natCast (algebraMap R (DualNumber R)), ← map_pow, hR, map_zero]
end GlobalTheory.CompHt.FormalChar
