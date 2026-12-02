-- Prove2me | solution 1 for PositivityTheory.HtPt.Cg.taylor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:54:30.178552+00:00
-- url     : https://prove2.me/submissions/a47983ea-b9e5-474f-8f6a-58f86a77039e

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TjEqZeroIff
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_fc.hex_75.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_JetOfMono
import Theorems.hex_a7.hex_9d.Thm_P2M_PositivityTheory_HtPt_Cg_spMap_comp__1207d5ccd8a6
import Theorems.hex_f7.hex_3e.Thm_PositivityTheory_HtPt_Cg_stalk_jet
import Theorems.hex_b6.hex_15.Thm_PositivityTheory_HtPt_Cg_tj_eq
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_CubeFib_exists_pow_eq_fractionRing_of_pderiv_eq_zero
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_88.hex_01.Thm_GlobalTheory_JetExpansion_exists_tj
import Theorems.hex_9c.hex_9e.Thm_GlobalTheory_JetExpansion_tj_eq_zero_iff
import Theorems.hex_6f.hex_6a.Thm_GlobalTheory_JetExpansion_tj_ext
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_StalkJet_stalk_jet
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cg
open IsLocalRing
variable {k : Type} [Field k] {Z : Scheme.{0}} {π : Z ⟶ Sp k} {κ : Type}
namespace PositivityTheory.HtPt.Cg
theorem _root_.solution [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] [IsIntegral Z] [LocallyOfFiniteType π]
    [Fintype κ] [DecidableEq κ] {e : Sp k ⟶ Z} (he : e ≫ π = 𝟙 _) (x : ∀ m, Sp (Jet k κ m) ⟶ Z)
    (hu : ∀ m, UnivJet π e (x m)) (hx : ∀ m, x m ≫ π = spMap (algebraMap k _))
    (hxa : ∀ m, spMap ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k) ≫ x m = e)
    (ht : ∀ m, spMap ((jetTrunc : Jet k κ (m + 1) →ₐ[k] Jet k κ m) : Jet k κ (m + 1) →+* Jet k κ m) ≫ x (m + 1) = x m)
    (U : Z.Opens) (hU : ∀ m, ⊤ ≤ x m ⁻¹ᵁ U) [Nonempty U] (f : Γ(Z, U)) :
    ∃ F : MvPowerSeries κ k, (∀ m, ((x m).appLE U ⊤ (hU m)).hom f = toΓ _ (psJet m F)) ∧ (F = 0 → f = 0) ∧
      ((∀ q, MvPowerSeries.pderiv k q F = 0) → ∃ r : Z.functionField, r ^ p = (Z.germToFunctionField U).hom f) := by
  obtain ⟨b, hbdef⟩ : ∃ b, e (closedPoint k) = b := ⟨_, rfl⟩
  have hb : b ∈ U := by
    rw [← hbdef, ← hxa 0]
    exact hU 0 (x := _) trivial
  let φ : CommRingCat.of k ⟶ Z.presheaf.stalk b := StructureSheaf.toStalk k (π b) ≫ π.stalkMap b
  let _ : Algebra k (Z.presheaf.stalk b) := φ.hom.toAlgebra
  have hφ : Z.fromSpecStalk b ≫ π = spMap (algebraMap k (Z.presheaf.stalk b)) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    erw [Spec.fromSpecStalk_eq']
    exact (Spec.map_comp _ _).symm
  have : Algebra.EssFiniteType k (Z.presheaf.stalk b) := by
    have e0 : ∀ p : PrimeSpectrum k, (StructureSheaf.toStalk k p).hom.EssFiniteType := fun p =>
      Algebra.EssFiniteType.of_isLocalization (R := k) ((Spec.structureSheaf k).presheaf.stalk p) p.asIdeal.primeCompl
    exact RingHom.EssFiniteType.comp (e0 (π b)) (LocallyOfFiniteType.stalkMap π b)
  have : IsNoetherianRing (Z.presheaf.stalk b) := Algebra.EssFiniteType.isNoetherianRing k _
  choose τ h1 h2 h3 using fun m => stalk_jet he (hu m) (hx m) (hxa m) b hbdef hφ
  have hc : ∀ m a, jetTrunc (τ (m + 1) a) = τ m a := by
    intro m a
    have e : spMap (((jetTrunc : Jet k κ (m + 1) →ₐ[k] Jet k κ m).comp (τ (m + 1)) :
        Z.presheaf.stalk b →ₐ[k] Jet k κ m) : Z.presheaf.stalk b →+* Jet k κ m) =
        spMap (τ m : Z.presheaf.stalk b →+* Jet k κ m) := by
      rw [← cancel_mono (Z.fromSpecStalk b), h1, ← ht m, ← h1, ← spMap_comp', Category.assoc]
    exact congrArg (fun q => q.hom a) (Spec.map_injective e)
  choose F hF using fun a : Z.presheaf.stalk b =>
    GlobalTheory.JetExpansion.exists_tj (k := k) (κ := κ) (fun m => τ m a) (fun m => hc m a)
  let σ : ∀ m, Z.presheaf.stalk b →ₐ[k] JetR k κ m := τ
  have hF' : ∀ a m, GlobalTheory.JetExpansion.tj m (F a) = σ m a := hF
  let j : Z.presheaf.stalk b →ₐ[k] MvPowerSeries κ k :=
    { toFun := F
      map_one' := GlobalTheory.JetExpansion.tj_ext fun m => by rw [hF', map_one, map_one]
      map_mul' := fun a b => GlobalTheory.JetExpansion.tj_ext fun m => by rw [map_mul, hF', hF', hF', map_mul]
      map_zero' := GlobalTheory.JetExpansion.tj_ext fun m => by rw [hF', map_zero, map_zero]
      map_add' := fun a b => GlobalTheory.JetExpansion.tj_ext fun m => by rw [map_add, hF', hF', hF', map_add]
      commutes' := fun r => GlobalTheory.JetExpansion.tj_ext fun m => by rw [hF', AlgHom.commutes, AlgHom.commutes] }
  have hj : ∀ m a, GlobalTheory.JetExpansion.tj m (j a) = σ m a := fun m a => hF a m
  have j1 : ∀ (m : ℕ) a, j a ∈ Ideal.span (Set.range (MvPowerSeries.X : κ → MvPowerSeries κ k)) ^ m ↔
      a ∈ maximalIdeal (Z.presheaf.stalk b) ^ m := fun m a => by
    rcases m with _ | m
    · simp
    · rw [← GlobalTheory.JetExpansion.tj_eq_zero_iff, hj]; exact h3 m a
  have j2 : ∀ (m : ℕ) (s : MvPowerSeries κ k), ∃ a, j a - s ∈
      Ideal.span (Set.range (MvPowerSeries.X : κ → MvPowerSeries κ k)) ^ m := fun m s => by
    obtain ⟨a, ha⟩ := h2 m (GlobalTheory.JetExpansion.tj m s)
    refine ⟨a, Ideal.pow_le_pow_right (Nat.le_succ m) ?_⟩
    rw [← GlobalTheory.JetExpansion.tj_eq_zero_iff, map_sub, hj]
    exact sub_eq_zero.2 ha
  have htop : ⊤ ≤ Z.fromSpecStalk b ⁻¹ᵁ U :=
    (Scheme.preimage_eq_top_of_closedPoint_mem _ (by rw [Scheme.fromSpecStalk_closedPoint]; exact hb)).ge
  have hv : valR (A := Z.presheaf.stalk b) (Z.fromSpecStalk b) U f = (Z.presheaf.germ U b hb).hom f := by
    refine (dif_pos htop).trans ?_
    have : (Z.fromSpecStalk b).appLE U ⊤ htop ≫ (Scheme.ΓSpecIso (Z.presheaf.stalk b)).hom =
        Z.presheaf.germ U b hb := by
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hb]
      simp only [Category.assoc]
      have e : (Spec (Z.presheaf.stalk b)).presheaf.map (homOfLE (le_top : Z.fromSpecStalk b ⁻¹ᵁ U ≤ ⊤)).op ≫
          (Spec (Z.presheaf.stalk b)).presheaf.map (homOfLE htop).op = 𝟙 _ := by
        rw [← Functor.map_comp]; exact CategoryTheory.Functor.map_id _ _
      rw [reassoc_of% e, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun q => q.hom f) this
  refine ⟨j ((Z.presheaf.germ U b hb).hom f), fun m => ?_, fun h0 => ?_, fun hd => ?_⟩
  · have e1 : valR (x m) U f = psJet m (j ((Z.presheaf.germ U b hb).hom f)) := by
      rw [← tj_eq, hj, ← hv, ← h1]
      exact (GlobalTheory.ZH.CrdCalc.valR_spMap (τ m : Z.presheaf.stalk b →+* Jet k κ m) _ U htop).2 f
    rw [← e1, valR, dif_pos (hU m)]
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of (Jet k κ m))) _).symm
  · apply germ_injective_of_isIntegral Z b hb
    rw [map_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
      Ideal.mem_iInf]
    intro m
    rw [← j1, h0]
    exact zero_mem _
  · obtain ⟨r, hr⟩ := GlobalTheory.CubeFib.exists_pow_eq_fractionRing_of_pderiv_eq_zero k p _ κ j j1 j2 _ hd
    refine ⟨FractionRing.algEquiv (Z.presheaf.stalk b) Z.functionField r, ?_⟩
    rw [← map_pow, hr, AlgEquiv.commutes]
    exact Scheme.algebraMap_germ_eq_germToFunctionField Z hb f
end PositivityTheory.HtPt.Cg
