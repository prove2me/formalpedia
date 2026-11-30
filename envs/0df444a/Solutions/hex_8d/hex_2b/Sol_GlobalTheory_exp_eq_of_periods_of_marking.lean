-- Prove2me | solution 1 for GlobalTheory.exp_eq_of_periods_of_marking
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:14:15.899802+00:00
-- url     : https://prove2.me/submissions/c07890d3-317c-4068-b45b-02c20af0fc91

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_ExpUnique_hom_zero
import Theorems.hex_50.hex_45.Thm_GlobalTheory_ExpUnique_hom_eq_iff
import Theorems.hex_e6.hex_27.Thm_GlobalTheory_ExpUnique_exists_realLinear_lift
import Theorems.hex_01.hex_3d.Thm_GlobalTheory_ExpUnique_eventually_eq_of_mem_closure
import Theorems.hex_d8.hex_fe.Thm_GlobalTheory_ExpUnique_map_I_smul
import Theorems.hex_a9.hex_7c.Thm_GlobalTheory_ExpUnique_eq_self_of_isometry
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_2a.hex_3a.Thm_GlobalTheory_realLinear_eq_of_sub_mem_discrete
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open Filter Topology Set
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open ExpUnique
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)), 1 ≤ D.p + D.q → σ (baseKA l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → ∀ (D' : Datum H) (t : D.La →ₗ[𝓞 E] D'.La) (P : D'.La →+ (Fin g → ℂ)) (y : Sp ℂ ⟶ Xo.X) (e e' : (Fin g → ℂ) → (Over.mk y ⟶ Xo.univ.t.G)), (D'.p = D.p ∧ D'.q = D.q ∧ ∃ (f : ℕ → D.La →ₗ[𝓞 E] D'.La) (ν : ℕ → ℤ), (∀ n m : ℕ, 0 < n → 0 < m → ∀ a, ∃ e, f (n * m) a = f n a + n • e) ∧ (∀ n : ℕ, 0 < n → (∀ a, (∃ e, f n a = n • e) ↔ ∃ e, a = n • e) ∧ ∀ a', ∃ a e, a' = f n a + n • e) ∧ (∀ n : ℕ, 0 < n → ∀ a a', (n : ℤ) ∣ D'.EF (f n a) (f n a') - ν n * D.EF a a') ∧ σ (baseKA l).ζ = Complex.exp (-(2 * Real.pi * Complex.I) * (ν l.A : ℂ) / l.A) ∧ t = f l.M') → (y ≫ Xo.s = spMap σ ∧ IsPeriod D' ty P ∧ ((∀ z w, e (z + w) = e z * e w) ∧ Function.Surjective e ∧ IsHolTo Set.univ (fun z => (e z).left) ∧ (∀ w, ∃! v : epsPt y ⟶ Xo.univ.t.G, IsDerivAt0 (fun z => (e z).left) w v.left) ∧ (∀ v : epsPt y ⟶ Xo.univ.t.G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e 0).left → ∃! w, IsDerivAt0 (fun z => (e z).left) w v.left)) ∧ (∀ z, e z = 1 ↔ z ∈ (P).range) ∧ (∀ (a : 𝓞 E) z, e (fun k => ty k (a : E) * z k) = e z ≫ Xo.univ.t.act.act a) ∧ (∀ (k : ℕ) (a a₂ : D'.La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D'.EF a a₂ : ℂ) / k) → Out.WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (e ((k : ℂ)⁻¹ • P a)) (e ((k : ℂ)⁻¹ • P a₂)) (unitOn c)) ∧ (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), toUnit _ ≫ Xo.univ.eta a = e ((l.M : ℂ)⁻¹ • P (t a))) ∧ ∀ a, toUnit _ ≫ Xo.univ.etaA a = e ((l.A : ℂ)⁻¹ • P (t a))) → (y ≫ Xo.s = spMap σ ∧ IsPeriod D' ty P ∧ ((∀ z w, e' (z + w) = e' z * e' w) ∧ Function.Surjective e' ∧ IsHolTo Set.univ (fun z => (e' z).left) ∧ (∀ w, ∃! v : epsPt y ⟶ Xo.univ.t.G, IsDerivAt0 (fun z => (e' z).left) w v.left) ∧ (∀ v : epsPt y ⟶ Xo.univ.t.G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e' 0).left → ∃! w, IsDerivAt0 (fun z => (e' z).left) w v.left)) ∧ (∀ z, e' z = 1 ↔ z ∈ (P).range) ∧ (∀ (a : 𝓞 E) z, e' (fun k => ty k (a : E) * z k) = e' z ≫ Xo.univ.t.act.act a) ∧ (∀ (k : ℕ) (a a₂ : D'.La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D'.EF a a₂ : ℂ) / k) → Out.WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (e' ((k : ℂ)⁻¹ • P a)) (e' ((k : ℂ)⁻¹ • P a₂)) (unitOn c)) ∧ (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), toUnit _ ≫ Xo.univ.eta a = e' ((l.M : ℂ)⁻¹ • P (t a))) ∧ ∀ a, toUnit _ ≫ Xo.univ.etaA a = e' ((l.A : ℂ)⁻¹ • P (t a))) → e = e' := by
  rintro E _ _ _ H D l Xo σ g ty - - - D' t P y e e' ⟨-, -, f, ν, -, hf, -, -, rfl⟩
    ⟨-, hP, ⟨add, onto, hol, dv, du⟩, ker, lin, weil, eta, -⟩ ⟨-, -, ⟨add', -, hol', -, -⟩, ker', lin', weil', eta', -⟩
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have hd : DiscreteTopology P.range := hP.2.2.1
  have : DiscreteTopology P.range.toIntSubmodule := hd
  have : IsZLattice ℝ P.range.toIntSubmodule := ⟨hP.2.2.2.1⟩
  obtain ⟨h, hh⟩ := exists_realLinear_lift P.range.toIntSubmodule add add' onto ker <| by
    filter_upwards [eventually_eq_of_mem_closure hol hol' (by rw [hom_zero add, hom_zero add'])] with p hp hc
    refine Over.OverMorphism.ext (hp (closure_mono (fun r hr => ?_) hc))
    exact congrArg (·.left) (show e' r.1 = e r.2 from hr)
  obtain ⟨v, hv, -⟩ := dv 0
  have hI := map_I_smul hol hol' hv (fun w hw => (du v hv.1).unique hw hv) h fun z => congrArg (·.left) (hh z)
  have hn : ∀ (k : ℕ) z, h ((k : ℂ)⁻¹ • z) = (k : ℂ)⁻¹ • h z := fun k z => by
    have : ∀ u : Fin g → ℂ, (k : ℂ)⁻¹ • u = (k : ℝ)⁻¹ • u := fun u => by
      rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [this, this, map_smul]
  choose φ hφ using fun a => (ker (h (P a))).1 ((hh _).trans ((ker' _).2 ⟨a, rfl⟩))
  have he' : ∀ (k : ℕ) a, e' ((k : ℂ)⁻¹ • P a) = e ((k : ℂ)⁻¹ • P (φ a)) := fun k a => by rw [← hh, hn, hφ]
  have key := eq_self_of_isometry D' l hP h hI φ hφ (fun a b => ?_) (fun c a => hP.2.1 ?_) fun b hb => ?_
  · exact funext fun z => by rw [← hh, key]
  ·
    rw [← sub_eq_zero]
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := ((D'.EF (φ a) (φ b) - D'.EF a b).natAbs + 1 : ℕ)) ?_
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
    generalize hk : (D'.EF (φ a) (φ b) - D'.EF a b).natAbs + 1 = k
    have hk0 : 0 < k := hk ▸ Nat.succ_pos _
    have w1 := weil k (φ a) (φ b) (Units.mk0 _ (Complex.exp_ne_zero _)) hk0 rfl
    have w2 := weil' k a b (Units.mk0 _ (Complex.exp_ne_zero _)) hk0 rfl
    rw [he', he'] at w2
    have w3 := congrArg Units.val (weilIs_unique_fieldPoint _ _ _ Xo.univ.t.PP.isLB ℂ y _ _ _ _ _ w1 w2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 w3
    refine ⟨-n, Int.cast_injective (α := ℂ) ?_⟩
    have hk1 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
    have h2 := Complex.two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * Complex.I = c at hn h2
    field_simp at hn
    push_cast
    linear_combination -hn
  ·
    let m : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
      LinearMap.pi fun k => (LinearMap.mulLeft ℝ (ty k (c : E))).comp (LinearMap.proj k)
    have hm : ∀ z, m z = fun k => ty k (c : E) * z k := fun _ => rfl
    have hc : h.toLinearMap ∘ₗ m = m ∘ₗ h.toLinearMap :=
      realLinear_eq_of_sub_mem_discrete (Γ := P.range) DiscreteTopology.isDiscrete fun z =>
        (hom_eq_iff add (Λ := P.range) ker _ _).1 (by
          show e (h (m z)) = e (m (h z))
          rw [hh, hm, hm, lin, lin', hh])
    have hPm : ∀ x, P (c • x) = m (P x) := fun x => funext (hP.1 c x)
    rw [hφ, hPm, hPm, hφ]
    exact LinearMap.congr_fun hc _
  ·
    have hM1 : (l.M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have hadd : ∀ a b, φ (a + b) = φ a + φ b := fun a b => hP.2.1 (by simp only [hφ, map_add])
    have hns : ∀ (n : ℕ) a, φ (n • a) = n • φ a := fun n a => hP.2.1 (by simp only [hφ, map_nsmul])
    refine Submodule.smul_induction_on hb (fun j hj x _ => ?_) ?_
    · obtain ⟨a, w, rfl⟩ := (hf l.M' (Nat.lcm_pos hM l.A_pos)).2 x
      obtain ⟨r, hr⟩ : l.M ∣ l.M' := Nat.dvd_lcm_left _ _
      have ha := Submodule.smul_mem_smul hj (Submodule.mem_top (x := a))
      obtain ⟨z, hz⟩ := (hom_eq_iff add (Λ := P.range) ker _ _).1
        ((he' _ _).symm.trans ((eta' _ ha).symm.trans (eta _ ha)))
      have h1 : φ (f l.M' (j • a)) = f l.M' (j • a) + l.M • z := hP.2.1 (by
        rw [map_add, map_nsmul, hz, ← Nat.cast_smul_eq_nsmul ℂ, ← smul_sub, smul_inv_smul₀ hM1, add_sub_cancel])
      have h2 : j • l.M' • w = l.M • r • j • w := by rw [hr, mul_smul, smul_comm j, smul_comm j]
      refine ⟨z + φ (r • j • w) - r • j • w, ?_⟩
      rw [smul_add, ← map_smul, h2, hadd, h1, hns, smul_sub, smul_add]
      abel
    · rintro x x' ⟨z, hz⟩ ⟨z', hz'⟩
      exact ⟨z + z', by rw [hadd, hz, hz', smul_add, add_add_add_comm]⟩
end GlobalTheory
