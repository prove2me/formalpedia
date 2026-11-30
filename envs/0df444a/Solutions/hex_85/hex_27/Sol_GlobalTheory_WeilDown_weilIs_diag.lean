-- Prove2me | solution 1 for GlobalTheory.WeilDown.weilIs_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:56:01.78441+00:00
-- url     : https://prove2.me/submissions/28e50366-6d6b-4167-b617-495d14eb3b9d

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_d7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingDiagonalBundleOfEighthPowerForm
import Theorems.hex_b0.hex_09.Thm_GlobalTheory_WeilDown_sum_symm
import Theorems.hex_69.hex_c6.Thm_GlobalTheory_WeilDown_qf_nonneg
import Theorems.hex_24.hex_55.Thm_GlobalTheory_WeilDown_eq_of_zpow_qf
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_WeilDown_omegaStd_smul
import Theorems.hex_1d.hex_82.Thm_GlobalTheory_WeilDown_qp
import Theorems.hex_d7.hex_45.Thm_GlobalTheory_WeilDown_q_comm
import Theorems.hex_be.hex_23.Thm_GlobalTheory_WeilDown_q_mul
import Theorems.hex_10.hex_c1.Thm_GlobalTheory_WeilDown_q_zpow
import Theorems.hex_33.hex_b8.Thm_GlobalTheory_WeilDown_exists_theta
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_79.hex_0b.Thm_GlobalTheory_weilIs_along_hom
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.WeilDown
open GlobalTheory.CechPic
namespace GlobalTheory.WeilDown
theorem _root_.solution : Out.GlobalFnsSt → ∀ (h k : ℕ) (W : Matrix (Fin 8) (Fin 8) ℤ) (S : Scheme.{0}) (G A : Over S) [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A] (pr : Fin 8 → (G ⟶ A)) (L : LB G.left) (P : LB (G2 A).left) (K : Type) [Field K] (p : Sp K ⟶ S) (lev : (Fin h ⊕ Fin h → ℤ) → (Over.mk p ⟶ A)) (c : Γ((Over.mk p).left, ⊤)ˣ), IsE8 W → IsAbelianScheme G → IsAbelianScheme A → (∀ u, IsMonHom (pr u)) → (∀ (T : Over S) (y : Fin 8 → (T ⟶ A)), ∃! x : T ⟶ G, ∀ u, x ≫ pr u = y u) → L.IsLB → P.IsLB → LBIso P (P.pull (lift (snd A A) (fst A A)).left) → (∀ (T : Over S) (x x' y : T ⟶ A), (∃ t : (LB.LinComb P (K := Fin 3) ![(lift (x * x') y).left, (lift x y).left, (lift x' y).left] ![1, -1, -1]).Gen, t.IsGen) ∧ ∃ t : (LB.LinComb P (K := Fin 3) ![(lift y (x * x')).left, (lift y x).left, (lift y x').left] ![1, -1, -1]).Gen, t.IsGen) → LBIso L (LB.LinComb P (K := Fin 8 × Fin 8) (fun uv => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)) → (∀ x y, lev (x + y) = lev x * lev y) → (∀ x, lev x ^ k = 1) → (∀ (X Y : Fin 8 → (Fin h ⊕ Fin h → ℤ)) (y y' : Over.mk p ⟶ G), (∀ u, y ≫ pr u = lev (X u)) → (∀ u, y' ≫ pr u = lev (Y u)) → Out.WeilIs G L k y y' (c ^ ∑ u, ∑ v, (W + W.transpose) u v * omegaStd (X u) (Y v))) → ∀ x y, Out.WeilIs A (P.pull (lift (𝟙 A) (𝟙 A)).left) k (lev x) (lev y) (c ^ (2 * omegaStd x y)) := by
  intro hG h k W S G A _ _ _ _ pr L P K _ p lev c hW hGab hA hpr hprod hL hP hsym hbi hLP hadd htor hweil x y
  have hD := pull_isLB hP (lift (𝟙 A) (𝟙 A)).left
  have ql : ∀ {T : Over S} (a a' b : T ⟶ A), q (cls P hP) (a * a') b = q (cls P hP) a b + q (cls P hP) a' b :=
    fun {T} a a' b => q_mul hP a a' b (hbi T a a' b).1
  have qs : ∀ {T : Over S} (a b : T ⟶ A), q (cls P hP) a b = q (cls P hP) b a :=
    q_comm ((cls_eq_iff hP (pull_isLB hP _)).2 hsym)
  have cD : cls _ hD = q (cls P hP) (𝟙 A) (𝟙 A) := rfl
  have q0 : ∀ a b : Over.mk p ⟶ A, q (cls P hP) a b = 0 := fun a b =>
    (cls_eq_zero_iff (pull_isLB hP (lift a b).left)).2 (DVR.exists_gen_of_local (V := K) P hP _ _)
  have lift_ : ∀ z, ∃ θ : Out.ThetaGrp A (P.pull (lift (𝟙 A) (𝟙 A)).left) k (Over.mk p), θ.pt = lev z := fun z =>
    exists_theta hD cD ql qs k _ (htor z) (q0 _ _)
  have loc : ∀ z (s : (Over.mk p).left), ∃ V : (Over.mk p).left.Opens, s ∈ V ∧
      ∃ θ : Out.ThetaGrp A (P.pull (lift (𝟙 A) (𝟙 A)).left) k (Out.overRes V), θ.pt = Out.overResι V ≫ lev z :=
    fun z s => by
      obtain ⟨θ, e⟩ := lift_ z
      obtain ⟨θ', e'⟩ := CommutatorPairing.exists_pull hD θ (Out.overResι ⊤)
      exact ⟨⊤, trivial, θ', by rw [e', e]⟩
  obtain ⟨c₀, hc₀⟩ := CommutatorPairing.exists_weilIs hG hA hD (loc x) (loc y)
  suffices c₀ = c ^ (2 * omegaStd x y) from this ▸ hc₀
  refine eq_of_zpow_qf hW _ _ fun v => ?_
  have levz : ∀ z (n : ℤ), lev (n • z) = lev z ^ n := fun z n => by
    let F : Multiplicative (Fin h ⊕ Fin h → ℤ) →* (Over.mk p ⟶ A) :=
      MonoidHom.mk' (fun w => lev w.toAdd) fun a b => hadd _ _
    exact map_zpow F (Multiplicative.ofAdd z) n
  obtain ⟨ψ, hψ, -⟩ := hprod A fun u => 𝟙 A ^ v u
  have ext : ∀ {T : Over S} (a b : T ⟶ G), (∀ u, a ≫ pr u = b ≫ pr u) → a = b := fun {T} a b e =>
    (hprod T fun u => b ≫ pr u).unique e fun _ => rfl
  have hc : ∀ {T : Over S} (a : T ⟶ A) u, (a ≫ ψ) ≫ pr u = a ^ v u := fun a u => by
    rw [Category.assoc, hψ, GrpObj.comp_zpow, Category.comp_id]
  have hmon : IsMonHom ψ := by
    constructor
    · refine ext _ _ fun u => ?_
      have e₁ : (η[A] : 𝟙_ _ ⟶ A) = 1 := by rw [Hom.one_def]; simp
      rw [hc, IsMonHom.one_hom, e₁, one_zpow]
    · refine ext _ _ fun u => ?_
      have e₁ : μ[A] = fst A A * snd A A := by rw [Hom.mul_def]; simp
      have e₂ : (ψ ⊗ₘ ψ) ≫ μ[G] = (fst A A ≫ ψ) * (snd A A ≫ ψ) := by rw [Hom.mul_def]; congr 1
      rw [hc, e₁, e₂, MonObj.mul_comp, hc, hc, mul_zpow]
  have hd : ((qf W v).toNat : ℤ) = qf W v := Int.toNat_of_nonneg (qf_nonneg hW v)
  have hn : (lbPow (P.pull (lift (𝟙 A) (𝟙 A)).left) (qf W v).toNat).IsLB := LB.isLB_linComb hD _ _
  have hiso : LBIso (lbPow (P.pull (lift (𝟙 A) (𝟙 A)).left) (qf W v).toNat) (L.pull ψ.left) := by
    rw [← cls_eq_iff hn (pull_isLB hL _), cls_lbPow hD, cD, cls_pull hL,
      (cls_eq_iff hL (LB.isLB_linComb hP _ _)).2 hLP, cls_linComb hP, map_sum, ← natCast_zsmul, hd, qf,
      ← Fintype.sum_prod_type', Finset.sum_smul]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [map_zsmul]
    refine Eq.trans ?_ (congrArg _ (qp (cls P hP) ψ (pr uv.1) (pr uv.2))).symm
    rw [hψ, hψ, q_zpow ql, qs _ (_ ^ _), q_zpow ql, smul_smul, smul_smul, _root_.mul_assoc]
  have key := (weilIs_along_hom hG S A G ψ _ L _ k _ (lev x) (lev y) c₀ _ hA hGab hD hL hmon hiso
    (hweil (fun u => v u • x) (fun u => v u • y) _ _ (fun u => by rw [hc, levz]) (fun u => by rw [hc, levz]))).2 hc₀
  rw [← hd, zpow_natCast, ← key, hd, ← zpow_mul]
  congr 1
  have e : ∀ a b : ℤ, a * (b * omegaStd x y) = a * b * omegaStd x y := fun a b => (_root_.mul_assoc _ _ _).symm
  simp only [omegaStd_smul, e, ← Finset.sum_mul]
  rw [sum_symm]
  ring
end GlobalTheory.WeilDown
