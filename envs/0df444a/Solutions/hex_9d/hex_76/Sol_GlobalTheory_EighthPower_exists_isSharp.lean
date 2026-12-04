-- Prove2me | solution 1 for GlobalTheory.EighthPower.exists_isSharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:35.259765+00:00
-- url     : https://prove2.me/submissions/9dd96837-a860-44af-9e39-4fe73e2c44df

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDef
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Theorems.hex_83.hex_1a.Thm_GlobalTheory_EighthPower_eq_of_sq_eq
import Theorems.hex_0c.hex_d2.Thm_GlobalTheory_EighthPower_omegaStd_add_left
import Theorems.hex_c7.hex_18.Thm_GlobalTheory_EighthPower_omegaStd_add_right
import Theorems.hex_63.hex_ef.Thm_GlobalTheory_EighthPower_existsUnique_label
import Theorems.hex_a5.hex_33.Thm_GlobalTheory_EighthPower_isMonHom_of_matrix
import Theorems.hex_94.hex_42.Thm_GlobalTheory_EighthPower_exists_power
import Theorems.hex_62.hex_6f.Thm_GlobalTheory_EighthPower_eq_of_geometric
import Theorems.hex_d6.hex_cd.Thm_GlobalTheory_EighthPower_map_unitS
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_EighthPower_exists_spMap
import Theorems.hex_68.hex_dd.Thm_GlobalTheory_EighthPower_isSymBilin
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d6.hex_e9.Thm_GlobalTheory_Diag_coord_mul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_34.hex_62.Thm_GlobalTheory_MatrixBundle_coord_mul
import Theorems.hex_36.hex_7c.Thm_GlobalTheory_MatrixBundle_kTriv_matLB
import Theorems.hex_e8.hex_37.Thm_GlobalTheory_MatrixBundle_rigidified_matLB
import Theorems.hex_59.hex_0e.Thm_GlobalTheory_MatrixBundle_sq_eq_of_weilIs
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_MatrixBundle_sym_matLB
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_27.hex_8e.Thm_GlobalTheory_PosDefAmple_relAmple_linComb_of_posDef
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EighthPower
open MatrixBundle CechPic
variable {h g : ℕ} {W : Matrix (Fin 8) (Fin 8) ℤ} {J : Type} {k : ℕ} {o : Type} [CommRing o] {b : TBase o k}
  {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.EighthPower
theorem _root_.solution (hG : Out.GlobalFnsSt) (a : J → Matrix (Fin 8) (Fin 8) ℤ)
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))} (hW : IsE8 W) (hbas : IsSharpBasis W bas)
    (c : SiegPre h k (b.ζ : o) s)
    (hex : ∀ (P : Out.PolAV S) (x y : Out.baseOver S ⟶ P.A), x ^ k = 1 → y ^ k = 1 → ∃ c, Out.WeilIs P.A P.L k x y c)
    (hζ : b.ζ ^ k = 1) (hk : Odd k) (hc : c.Principal) (hd : SmoothOfRelativeDimension h c.A.hom) :
    ∃ t : TObj g k J b s, IsSharp W a bas t c := by
  have hg : g = 8 * h := by
    have := bas.finrank_eq
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_sum, smul_eq_mul] at this
    omega
  haveI : NeZero k := ⟨hk.pos.ne'⟩
  obtain ⟨G, _, pr, hA, hdim, hpr, hu⟩ := exists_power c.A c.ab hd 8
  have := hA.comm
  have hb := isSymBilin hG c hc.1
  have hL : (matLB c.P pr W).IsLB := LB.isLB_linComb c.isLB _ _
  let F : ∀ (T : Over S) (u : Fin 8), (T ⟶ G) →* (T ⟶ c.A) := fun T u =>
    MonoidHom.mk' (fun z => z ≫ pr u) fun x y => congrFun (coord_mul hpr x y) u
  have hl : ∀ (T : Over S) a a', toUnit T ≫ c.lev (a + a') = (toUnit T ≫ c.lev a) * (toUnit T ≫ c.lev a') :=
    fun T a a' => by rw [c.lev_add, MonObj.comp_mul]
  choose pt hpt using fun i => (hu (Out.baseOver S) fun u => toUnit _ ≫ c.lev (bas (Pi.single i 1) u)).exists
  have hpt' : ∀ (T : Over S) (x : T ⟶ Out.baseOver S) i u,
      (x ≫ pt i) ≫ pr u = toUnit T ≫ c.lev (bas (Pi.single i 1) u) := fun T x i u => by
    rw [Category.assoc, hpt, comp_toUnit_assoc]
  have tors : ∀ i, pt i ^ k = 1 := fun i => (hu _ 1).unique (fun u => by
    refine (map_pow (F _ u) _ _).trans ((congrArg (· ^ k) (hpt i u)).trans ?_)
    rw [← MonObj.comp_pow, c.lev_tors, MonObj.comp_one]; rfl) fun u => map_one (F _ u)
  choose act hact using fun j => (hu G fun u => ∏ v, pr v ^ a j u v).exists
  let P : Out.PolAV S :=
    { A := G, isAb := hA, g := g, smoothDim := hg ▸ hdim, L := matLB c.P pr W, isLB := hL
      rigid := rigidified_matLB c.isLB hb hpr, sym := sym_matLB c.isLB hb hpr
      ample := _root_.GlobalTheory.PosDefAmple.relAmple_linComb_of_posDef hG h k 8 o _ S s c G pr W hpr hu hc.1 hW.1
      ktriv := kTriv_matLB c.isLB hb hpr hu hW.2 hc.2 }
  refine ⟨{ A := G, ab := hA, dim := P.smoothDim, L := matLB c.P pr W, isLB := hL, rigid := P.rigid, sym := P.sym
            ample := P.ample, ktriv := P.ktriv, pt := pt, torsion := tors, bij := ?_, pairing := ?_, act := act
            hom := ?_ }, pr, hpr, hu, PolBaseChange.lbIso_refl hL, fun j u => ?_, fun i u => ?_⟩
  · intro K _ _ x y hy
    obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
    obtain ⟨g₁, g₂, -⟩ := c.geom K x β (Units.map β.toMonoidHom b.ζ) hβ rfl
    choose α hα using fun u => g₂ (y ≫ pr u) ((map_pow (F _ u) _ _).symm.trans (by rw [hy, map_one]))
    refine (existsUnique_congr fun n => ?_).1
      (existsUnique_label bas (fun a => toUnit (Over.mk x) ≫ c.lev a) (hl _) g₁ α)
    have e : ∀ u, Out.linComb (fun i => (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S) ≫ pt i)
        (fun i => (n i).val) ≫ pr u = ∏ i, (toUnit (Over.mk x) ≫ c.lev (bas (Pi.single i 1) u)) ^ (n i).val := fun u => by
      rw [Out.linComb, List.prod_ofFn]
      refine (map_prod (F _ u) _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
      exact (map_pow (F _ u) _ _).trans (congrArg (· ^ (n i).val) (hpt' _ _ i u))
    constructor
    · exact fun H => (hu _ fun u => y ≫ pr u).unique (fun u => (e u).trans ((H u).trans (hα u))) fun u => rfl
    · exact fun H u => (e u).symm.trans ((congrArg (· ≫ pr u) H).trans (hα u).symm)
  · intro i j
    obtain ⟨c₀, h₀⟩ := hex P (pt i) (pt j) (tors i) (tors j)
    have p₀ : c₀ ^ k = 1 := PairingLocus.pow_eq_one hG P k (tors i) h₀
    have p₁ : unitS s b.ζ ^ k = 1 := by
      rw [unitS, unitOn, ← map_pow, ← map_pow, hζ, map_one, map_one]
    have p₂ : (unitS s b.ζ ^ Out.stdSymp g i j) ^ k = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, p₁, one_zpow]
    have hn : IsUnit (k : Γ(S, ⊤)) := by
      have := (b.unit.map (Scheme.ΓSpecIso (CommRingCat.of o)).inv.hom).map s.appTop.hom
      rwa [map_natCast, map_natCast] at this
    have e' := eq_of_geometric (X := S) hn p₀ p₂ fun K _ _ x => by
      obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
      obtain ⟨-, -, g₃⟩ := c.geom K x β (Units.map β.toMonoidHom b.ζ) hβ rfl
      let X : Over.mk x ⟶ Out.baseOver S := Over.homMk x (by simp)
      have q := sq_eq_of_weilIs c.isLB hb hpr hG hA (fun a => toUnit (Over.mk x) ≫ c.lev a) (hl _) omegaStd
        omegaStd_add_left omegaStd_add_right (unitOn (Units.map β.toMonoidHom b.ζ))
        (fun a a' => (congrArg (Out.WeilIs _ _ _ _ _) (map_zpow _ _ _)).mp (g₃ a a')) (hpt' _ X i) (hpt' _ X j)
        (CommPairing.weilIs_pull hG hA hL X h₀)
      rw [hbas i j] at q
      refine eq_of_sq_eq hk (by rw [← map_pow, p₀, map_one]) (by rw [← map_pow, p₂, map_one]) (q.trans ?_)
      rw [map_zpow, map_unitS hβ, mul_comm, zpow_mul]
      rfl
    exact e' ▸ h₀
  · exact fun j => isMonHom_of_matrix hpr hu (hact j)
  · exact (hact j u).trans List.prod_ofFn.symm
  · refine (congrArg CommaMorphism.left (hpt i u)).trans ?_
    exact Category.id_comp _
end GlobalTheory.EighthPower
