-- Prove2me | solution 1 for GlobalTheory.KeyGalDesc.exists_kaRuleK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:33:15.214155+00:00
-- url     : https://prove2.me/submissions/3623b859-c7f9-4382-898f-0a08a2d29515

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_KeyGalDesc_g_eq
import Theorems.hex_68.hex_65.Thm_GlobalTheory_KeyGalDesc_exists_keyPB_pair
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KeyGalDesc_exists_descent
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_52.hex_70.Thm_GlobalTheory_keyPB_id
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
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
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyGalDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
namespace GlobalTheory.KeyGalDesc
theorem _root_.solution : Out.PolBaseChangeSt → ∀ g c M : ℕ, KaRule g c M → ∃ ka, KaRuleK g c M ka := by
  intro _ g c M ⟨ka, hS, hF, hI, hC⟩
  classical
  let kaK : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ :=
    fun K _ _ x => Classical.choose (exists_descent g ka hF K x)
  have hK : ∀ (K : Type) [Field K] [CharZero K] (x : KeyIn K), x.P.g = g →
      ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (f : K →+* L) (xL : KeyIn L),
        KeyPB xL x f → (ka L xL : L) = f (kaK K x) :=
    fun K _ _ x => Classical.choose_spec (exists_descent g ka hF K x)
  refine ⟨kaK, ?_, ?_, ?_, ?_⟩
  ·
    intro K _ _ P hg rig hr th hth v hv th' hth' v' hv' a Mx hPg ha hM
    have : CharZero (AlgebraicClosure K) :=
      charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
    obtain ⟨Q, hg₁, rig₁, hr₁, th₁, hth₁, v₁, hv₁, th₁', hth₁', v₁', hv₁', Mx₁, h1, h2, ha₁, hM₁, hdet⟩ :=
      exists_keyPB_pair (algebraMap K (AlgebraicClosure K)) P hg rig hr th hth v hv th' hth' v' hv' a Mx ha hM
    have hQ : Q.g = g := (g_eq h1).trans hPg
    have e1 := hK K ⟨P, hg, rig, hr, th, hth, v, hv⟩ hPg _ (algebraMap K _) _ h1
    have e2 := hK K ⟨P, hg, rig, hr, th', hth', v', hv'⟩ hPg _ (algebraMap K _) _ h2
    have e3 := hS (AlgebraicClosure K) Q hg₁ rig₁ hr₁ th₁ hth₁ v₁ hv₁ th₁' hth₁' v₁' hv₁'
      (algebraMap K _ a) Mx₁ hQ ha₁ hM₁
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_mul, map_mul, map_pow, map_pow, ← e1, ← e2, ← hdet]
    exact e3
  ·
    intro K K' _ _ _ _ f x x' hx hx'
    have : CharZero (AlgebraicClosure K') :=
      charZero_of_injective_algebraMap (algebraMap K' (AlgebraicClosure K')).injective
    obtain ⟨xb, hxb⟩ := exists_keyPB_ring x' (algebraMap K' (AlgebraicClosure K'))
    have h1 := hK K' x' ((g_eq hx').trans hx) _ (algebraMap K' _) xb hxb
    have h2 := hK K x hx _ ((algebraMap K' (AlgebraicClosure K')).comp f) xb
      (keyPB_trans _ _ _ x x' xb f _ hx' hxb)
    apply (algebraMap K' (AlgebraicClosure K')).injective
    rw [← h1, h2]
    rfl
  ·
    intro R K _ _ _ _ _ _ _ x xK hx hMu hxK
    have : CharZero R := RingHom.charZero (algebraMap R K)
    obtain ⟨R', _, _, _, j, u, hj, hjl, hu⟩ := hI R x hx hMu

    let fΩ : R' →+* AlgebraicClosure (FractionRing R') :=
      (algebraMap (FractionRing R') (AlgebraicClosure (FractionRing R'))).comp (algebraMap R' (FractionRing R'))
    have hfΩ : Function.Injective fΩ :=
      (algebraMap (FractionRing R') (AlgebraicClosure (FractionRing R'))).injective.comp
        (IsFractionRing.injective R' (FractionRing R'))
    have hinj : Function.Injective (fΩ.comp j) := hfΩ.comp hj
    let h : K →+* AlgebraicClosure (FractionRing R') := IsFractionRing.lift hinj
    have hh : ∀ r : R, h (algebraMap R K r) = fΩ (j r) := fun r => IsFractionRing.lift_algebraMap hinj r
    have : CharZero (AlgebraicClosure (FractionRing R')) := charZero_of_injective_ringHom h.injective
    obtain ⟨xΩ, hxΩ⟩ := exists_keyPB_ring x (fΩ.comp j)
    have hc : h.comp (algebraMap R K) = fΩ.comp j := RingHom.ext hh
    have hxΩ' : KeyPB xΩ xK h :=
      GlobalTheory.KeyCancel.keyPB_cancel _ _ _ x xK xΩ (algebraMap R K) h hxK (by rw [hc]; exact hxΩ)
    have key : h (kaK K xK) = fΩ u :=
      (hK K xK ((g_eq hxK).trans hx) _ h xΩ hxΩ').symm.trans (hu _ fΩ xΩ hxΩ)

    obtain ⟨u₀, hy₀, hju₀⟩ : ∃ u₀ : Rˣ, algebraMap R K u₀ = kaK K xK ∧ j u₀ = u := by
      rcases ValuationRing.isInteger_or_isInteger R (kaK K xK : K) with ⟨r, hr⟩ | ⟨s, hs⟩
      · have hjr : j r = u := hfΩ (by rw [← hh, hr, key])
        have hru : IsUnit r := isUnit_of_map_unit j r (hjr ▸ u.isUnit)
        exact ⟨hru.unit, hr, hjr⟩
      · have hjs : j s = ((u⁻¹ : R'ˣ) : R') := by
          apply hfΩ
          rw [← hh, hs, map_inv₀, key]
          exact (map_units_inv fΩ u).symm
        have hsu : IsUnit s := isUnit_of_map_unit j s (hjs ▸ (u⁻¹).isUnit)
        refine ⟨hsu.unit⁻¹, ?_, ?_⟩
        · rw [map_units_inv, IsUnit.unit_spec, hs, inv_inv]
        · have hw : Units.map (j : R →* R') hsu.unit = u⁻¹ := Units.ext (by simpa using hjs)
          have hw' := congrArg (fun w : R'ˣ => ((w⁻¹ : R'ˣ) : R')) hw
          simpa using hw'
    refine ⟨u₀, hy₀.symm, ?_⟩
    intro k _ _ r xk hr hxk

    let f' : R' →+* AlgebraicClosure (IsLocalRing.ResidueField R') :=
      (algebraMap (IsLocalRing.ResidueField R') (AlgebraicClosure (IsLocalRing.ResidueField R'))).comp
        (IsLocalRing.residue R')
    have hker : RingHom.ker r ≤ RingHom.ker (f'.comp j) := by
      intro z hz
      rw [RingHom.mem_ker] at hz ⊢
      have hzn : ¬ IsUnit z := fun hzu => by
        have := hzu.map r
        rw [hz] at this
        exact not_isUnit_zero this
      have hjz : ¬ IsUnit (j z) := fun hu' => hzn (isUnit_of_map_unit j z hu')
      have : IsLocalRing.residue R' (j z) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hjz)
      simp only [f', RingHom.comp_apply, this, map_zero]
    let e : k →+* AlgebraicClosure (IsLocalRing.ResidueField R') := (r.liftOfSurjective hr) ⟨f'.comp j, hker⟩
    have hcomp : e.comp r = f'.comp j := r.liftOfSurjective_comp hr ⟨f'.comp j, hker⟩
    have : CharZero (AlgebraicClosure (IsLocalRing.ResidueField R')) := charZero_of_injective_ringHom e.injective
    obtain ⟨xΩ', hxΩ''⟩ := exists_keyPB_ring x (f'.comp j)
    have hxk' : KeyPB xΩ' xk e :=
      GlobalTheory.KeyCancel.keyPB_cancel _ _ _ x xk xΩ' r e hxk (by rw [hcomp]; exact hxΩ'')
    have e2 := hK k xk ((g_eq hxk).trans hx) _ e xΩ' hxk'
    have e1 := hu _ f' xΩ' hxΩ''
    apply e.injective
    rw [← e2, e1, ← hju₀]
    exact (RingHom.congr_fun hcomp (u₀ : R)).symm
  ·
    intro a b hab
    obtain ⟨U, hU, hUx⟩ := hC a b hab
    refine ⟨U, hU, fun x h τ hN => ?_⟩
    have := hK ℂ x h ℂ (RingHom.id ℂ) x (keyPB_id ℂ x)
    rw [← hUx x h τ hN, this]
    rfl
end GlobalTheory.KeyGalDesc
