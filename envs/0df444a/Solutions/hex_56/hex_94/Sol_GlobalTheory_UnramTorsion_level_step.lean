-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.level_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:38:08.260182+00:00
-- url     : https://prove2.me/submissions/b8c89720-3ccf-4511-a28c-46a2199face3

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_UnramTorsion_exists_good_ext
import Theorems.hex_4d.hex_49.Thm_GlobalTheory_UnramTorsion_val_integral
import Theorems.hex_39.hex_09.Thm_GlobalTheory_UnramTorsion_w_nsmul
import Theorems.hex_f6.hex_b2.Thm_GlobalTheory_UnramTorsion_w_tau
import Theorems.hex_ec.hex_50.Thm_GlobalTheory_UnramTorsion_w_even
import Theorems.hex_8c.hex_40.Thm_GlobalTheory_UnramTorsion_charVal_fixed
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_UnramTorsion_exists_extend
import Theorems.hex_ab.hex_f7.Thm_GlobalTheory_UnramTorsion_eq_unit_mul_zpow_of_fixed
import Theorems.hex_34.hex_70.Thm_GlobalTheory_BXOf_sig_nat
import Theorems.hex_97.hex_dc.Thm_GlobalTheory_TorusExt_exists_qkPt
import Theorems.hex_3b.hex_2c.Thm_GlobalTheory_TorusExt_iota_val
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.UnramTorsion
theorem _root_.solution (hM : MulNSt) [IsNoetherianRing R] [IsAlgClosed F] [CharZero F] (hB : D.TauBimult) (hE : D.PsiEven)
    (P : PrimeSpectrum R) (J₀ : D.P.A.left → D.P.L.ι) (h₀ : ∀ x, x ∈ D.P.L.U (J₀ x)) (k : ℕ) (hk : k ≠ 0)
    (T : Subring F) [IsDiscreteValuationRing T] (φ : R →+* T)
    (hφ : ∀ r, (φ r : F) = algebraMap (FractionRing R) F (algebraMap R _ r))
    (hP : ∀ r, r ∈ P.asIdeal ↔ ¬ IsUnit (φ r)) (ϖ : T) (hϖ : Irreducible ϖ) (m : D.X → ℤ)
    (hm : ∀ χ, ∃ u : Tˣ, algebraMap (FractionRing R) F (psiLoc D χ (J₀ ((D.c χ).left P))) = ((u : T) : F) * (ϖ : F) ^ m χ)
    (hfix : ∀ σ : F ≃+* F, (∀ x ∈ T, σ x = x) → ∀ p q : QkPt D F k, QkExt σ.toRingHom p q → QkPt.Equiv D F p q) :
    (∀ y χ, (k : ℤ) ∣ m (y + χ) - m y - m χ) ∧ ∀ χ, m (-χ) = m χ := by
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing T.subtype
  let inc : T →+* W := T.subtype.codRestrict W.toSubring hW
  have hloc : IsLocalHom inc := hloc
  let φ' : R →+* W := inc.comp φ
  let ρ : TF (R := R) F ⟶ Over.mk (spMap φ') := Over.homMk (spMap W.subtype) (by
    show spMap W.subtype ≫ spMap φ' = jFK (R := R) F ≫ jK R
    rw [jFK, jK, spMap, spMap, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hφ)
  have := D.P.isAb.proper
  have : D.P.A.left.IsSeparated := ⟨by rw [← terminal.comp_from D.P.A.hom]; infer_instance⟩
  obtain ⟨J, hJ, eJ⟩ := exists_good_ext D.P.isLB W.subtype Subtype.val_injective J₀ h₀
  let z : (TF (R := R) F).left := closedPoint F
  have hJ : Good D.P.L z J := hJ
  obtain ⟨w, hw⟩ : ∃ w : ((TF (R := R) F).left.presheaf.stalk z)ˣ →* W.ValueGroupˣ,
      ∀ u, (w u : W.ValueGroup) = W.valuation (sig F u : F) :=
    ⟨(Units.map W.valuation.toMonoidWithZeroHom.toMonoidHom).comp (sig F), fun _ => rfl⟩
  have hint : ∀ (Y : Scheme.{0}) (K : Type) [Fintype K] (ψ : K → (Y ⟶ D.P.A.left)) (ε : K → ℤ)
      (t : LB.Gen (LB.LinComb D.P.L ψ ε)) (r : (Over.mk (spMap φ')).left ⟶ Y), w (val t (ρ.left ≫ r) z J) = 1 := by
    intro Y K _ ψ ε t r
    obtain ⟨u, hu⟩ := val_integral W.subtype h₀ eJ t r
    exact Units.ext ((hw _).trans ((congrArg W.valuation hu).trans (W.valuation_unit u)))
  have ϖ0 : W.valuation (ϖ : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun e => hϖ.ne_zero (Subtype.ext e)
  have ϖ1 : W.valuation (ϖ : F) ≠ 1 := fun e =>
    hϖ.not_isUnit (hloc.map_nonunit ϖ ((W.valuation_eq_one_iff (inc ϖ)).2 e))
  let t : W.ValueGroupˣ := Units.mk0 _ ϖ0
  have inj : ∀ a b : ℤ, t ^ a = t ^ b → a = b := fun a b e => by
    have e' := congrArg Units.val e
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at e'
    exact zpow_right_injective₀ (zero_lt_iff.2 ϖ0) ϖ1 e'
  have hv : ∀ s (u : Tˣ) (v : ℤ), (sig F s : F) = ((u : T) : F) * (ϖ : F) ^ v → w s = t ^ v := fun s u v e => by
    apply Units.ext
    rw [hw, e, map_mul, map_zpow₀, Units.val_zpow_eq_zpow_val]
    exact (congrArg (· * _) (W.valuation_unit (Units.map inc.toMonoidHom u))).trans (_root_.one_mul _)
  have hc : spMap φ' (closedPoint W) = P := PrimeSpectrum.ext (Ideal.ext fun r => by
    rw [hP]
    exact ⟨fun h e => h (e.map inc), fun h e => h (hloc.map_nonunit _ e)⟩)
  have hψ : ∀ χ, w (val (D.psi χ) ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) z J) = t ^ m χ := fun χ => by
    obtain ⟨u, hu⟩ := hm χ
    refine hv _ u _ (Eq.trans ?_ hu)
    have h : ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) ≫ D.xK χ = ρ.left ≫ (cP D _ χ).left := by
      rw [← Over.comp_left, comp_cP]
      exact (congrArg (· ≫ D.xK χ) (Category.id_comp _)).trans (Category.assoc _ _ _).symm
    have hj : J (((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) ≫ D.xK χ) = J₀ ((D.c χ).left P) :=
      (congrArg J h).trans ((eJ _).trans (congrArg (fun q => J₀ ((D.c χ).left q)) hc))
    have e := val_of (D.psi χ) _ z J (fun _ => J₀ ((D.c χ).left P)) fun _ => hj
    have m₀ : (𝟙 (Spec (CommRingCat.of (FractionRing R))) : _ ⟶ _) (closedPoint (FractionRing R)) ∈
        LB.wchart D.P.L (fun _ : PUnit => D.xK χ) fun _ => J₀ ((D.c χ).left P) := Set.mem_iInter.2 fun _ => by
      have a := hJ (((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) ≫ D.xK χ)
      rw [hj] at a
      have b : closedPoint (FractionRing R) = ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) z :=
        Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _
      exact (congrArg (fun q => D.xK χ q ∈ D.P.L.U (J₀ ((D.c χ).left P))) b).mpr a
    have n := sig_nat (algebraMap (FractionRing R) F) (𝟙 _) m₀ ((D.psi χ).s fun _ => J₀ ((D.c χ).left P))
    have c : (𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F = jFK (R := R) F ≫ 𝟙 _ :=
      (Category.id_comp _).trans (Category.comp_id _).symm
    exact (congrArg (fun u => (sig F u : F)) (e.trans (congrArg (fun q => gm q z _ _) c))).trans
      (congrArg Units.val n).symm
  refine ⟨fun y χ => ?_, fun χ => inj _ _ ((hψ _).symm.trans ((w_even ρ hJ w hint hE χ).trans (hψ _)))⟩
  obtain ⟨p, rfl⟩ := exists_qkPt (F := F) hM (Or.inl inferInstance) hB hk y
  obtain ⟨b, hb⟩ := exists_extend W φ' ρ rfl p.g.b
  obtain ⟨v, u, hu⟩ := eq_unit_mul_zpow_of_fixed T hϖ (sig F (charVal p.g χ z J) : F) (Units.ne_zero _) fun σ hσ => by
    have hσ' : σ.toRingHom.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F :=
      IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r => by
        show σ (algebraMap (FractionRing R) F (algebraMap R _ r)) = algebraMap (FractionRing R) F (algebraMap R _ r)
        rw [← hφ]; exact hσ _ (φ r).2)
    obtain ⟨a, ha, hg⟩ := (equiv_iff hB _ _).1 (hfix σ hσ p _ ((qkExt_iff hB _ hσ' _ _).2 rfl))
    have a0 : a = 0 := by
      have : k • a = 0 := left_eq_add.1 ha
      exact (smul_eq_zero.1 (show (k : ℤ) • a = 0 by rw [natCast_zsmul, this])).resolve_left (Int.natCast_ne_zero.2 hk)
    rw [a0, map_zero, add_zero] at hg
    exact charVal_fixed σ.toRingHom hσ' p.g hg χ hJ
  have e₁ := w_nsmul ρ hJ w hint p.g b hb χ k
  rw [qk_nsmul hB, iota_val hB _ _ hJ, w_tau ρ hJ w hint, hψ, hψ, hψ, hv _ u v hu, ← zpow_natCast, ← zpow_mul,
    ← zpow_sub, ← zpow_sub] at e₁
  exact ⟨v, (inj _ _ e₁).trans (mul_comm _ _)⟩
end GlobalTheory.UnramTorsion
