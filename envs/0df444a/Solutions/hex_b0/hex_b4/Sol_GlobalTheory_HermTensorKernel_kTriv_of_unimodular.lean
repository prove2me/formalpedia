-- Prove2me | solution 1 for GlobalTheory.HermTensorKernel.kTriv_of_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:28.160674+00:00
-- url     : https://prove2.me/submissions/d95d4387-7bc7-4d6e-a02e-b3b5b15bb032

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Theorems.hex_66.hex_c2.Thm_GlobalTheory_HermTensorKernel_translDiff_iff
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_HermTensorKernel_lam_mul_of_right
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_CechPic_lam_mul_left
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_a3.hex_62.Thm_GlobalTheory_Serre_IsTensor_tmul_sum
import Theorems.hex_2d.hex_67.Thm_P2M_GlobalTheory_Serre_IsTensor_tmul_smul__e066a276dd6b
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.HermTensorKernel
open GlobalTheory.CechPic
namespace GlobalTheory.HermTensorKernel
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (L : LB G.left) (O : Type) [CommRing O] (bar : O →+* O) (M : Type) [AddCommGroup M] [Module O M] (h : M → M → O) [Module.Finite O M] [Module.Projective O M] (A : Over S) [GrpObj A] [IsCommMonObj A] (a : OAct O G) (b : OAct O A) (t : IsTensor A b G a M) (N : LB A.left), L.IsLB → N.IsLB → (∃ tθ : LB.Gen (Theta A N), tθ.IsGen) → (∀ m n, LBIso (cubeLB A ![fst G G ≫ t.tmul m, snd G G ≫ t.tmul n] N) (cubeLB G ![fst G G ≫ a.act (h m n), snd G G] L)) → ((∀ c, bar (bar c) = c) ∧ (∀ m m' n, h (m + m') n = h m n + h m' n) ∧ (∀ (c : O) m n, h (c • m) n = c * h m n) ∧ ∀ m n, h n m = bar (h m n)) → (∀ l : M →ₗ[O] O, ∃! n, ∀ m, l m = h m n) → Out.KTriv G L → Out.KTriv A N := by
  intro S G _ _ L O _ bar M _ _ h _ _ A _ _ a b t N hL hN hΘ hiso ⟨_, hadd, hsmul, _⟩ huni hK R _ s x hx
  have am := a.hom
  let l : M → (M →ₗ[O] O) := fun n => ⟨⟨fun m => h m n, fun m m' => hadd m m' n⟩, fun c m => hsmul c m n⟩
  let q : M → (A ⟶ G) := fun n => t.mapLeft (IsTensor.self a) (l n)
  have qm : ∀ n, IsMonHom (q n) := fun n => IsTensor.isMonHom_mapLeft _ _ _
  have hq : ∀ m n, t.tmul m ≫ q n = a.act (h m n) := fun m n => by
    simp only [q, IsTensor.tmul_mapLeft, IsTensor.self_tmul]
    rfl
  have basic : ∀ {T : Over S} (g y : T ⟶ G) (m n : M),
      lam (cls N hN) (g ≫ t.tmul m) (y ≫ t.tmul n) = lam (cls L hL) (g ≫ a.act (h m n)) y := by
    intro T g y m n
    have h₀ := (cls_eq_iff (LB.isLB_linComb hN _ _) (LB.isLB_linComb hL _ _)).2 (hiso m n)
    have h' := congrArg (pull (lift g y).left)
      ((cls_cube_two hN _ _ _).symm.trans (h₀.trans (cls_cube_two hL _ _ _)))
    simpa only [pull_lam, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc] using h'
  have right : ∀ {T : Over S} (u v w : T ⟶ A),
      lam (cls N hN) u (v * w) = lam (cls N hN) u v + lam (cls N hN) u w := fun u v w => by
    rw [lam_comm, lam_mul_left hN hΘ, lam_comm _ v, lam_comm _ w]
  have key : ∀ {T : Over S} (n : M) (u : T ⟶ A) (y : T ⟶ G),
      lam (cls N hN) u (y ≫ t.tmul n) = lam (cls L hL) (u ≫ q n) y := by
    intro T n u
    refine t.induction_on (P := fun u => ∀ y : T ⟶ G,
      lam (cls N hN) u (y ≫ t.tmul n) = lam (cls L hL) (u ≫ q n) y) u (fun y => ?_) (fun m g y => ?_)
      fun u v hu hv y => ?_
    · rw [MonObj.one_comp, lam_one_left, lam_one_left]
    · rw [Category.assoc, hq, basic]
    · rw [lam_mul_left hN hΘ, hu, hv, MonObj.mul_comp, lam_mul_of_right]
      rw [← hu, ← hu, ← hu, MonObj.mul_comp, right]
  have H := (translDiff_iff hN x).1 hx
  have z : ∀ n, x ≫ q n = 1 := fun n => by
    refine hK R s _ ((translDiff_iff hL (x ≫ q n)).2 ?_)
    have H' := H.pull (Over.mk s ◁ t.tmul n).left
    rwa [pull_lam, ← Over.comp_left, whiskerLeft_fst, whiskerLeft_fst_assoc, whiskerLeft_snd, key,
      Category.assoc] at H'
  let P := Summand.choose O M
  let p : Fin P.n → (A ⟶ G) := fun i => t.mapLeft (IsTensor.self a) (LinearMap.proj i ∘ₗ P.incl)
  have pm : ∀ i, IsMonHom (p i) := fun i => IsTensor.isMonHom_mapLeft _ _ _
  have zp : ∀ i, x ≫ p i = 1 := fun i => by
    obtain ⟨n, hn, -⟩ := huni (LinearMap.proj i ∘ₗ P.incl)
    have e : LinearMap.proj i ∘ₗ P.incl = l n := LinearMap.ext hn
    simpa only [p, e] using z n
  have dec : ∀ u : Over.mk s ⟶ A, u = ∏ i, (u ≫ p i) ≫ t.tmul (P.proj (Pi.single i 1)) := by
    intro u
    refine t.induction_on (P := fun u => u = ∏ i, (u ≫ p i) ≫ t.tmul (P.proj (Pi.single i 1))) u ?_
      (fun m g => ?_) fun u v hu hv => ?_
    · simp only [MonObj.one_comp, Finset.prod_const_one]
    · have hx : m = ∑ i, P.incl m i • P.proj (Pi.single i 1) := by
        have e : P.proj (P.incl m) = m := congr($(P.proj_incl) m)
        simp only [← map_smul, ← map_sum]
        rw [← pi_eq_sum_univ', e]
      have hp : ∀ i, t.tmul m ≫ p i = a.act (P.incl m i) := fun i => by simp [p]
      simp only [Category.assoc, reassoc_of% hp, ← t.tmul_smul']
      refine Eq.trans ?_ (map_prod (preHom g) _ _)
      rw [← t.tmul_sum, ← hx]
      rfl
    · simp only [MonObj.mul_comp, Finset.prod_mul_distrib, ← hu, ← hv]
  rw [dec x]
  simp only [zp, MonObj.one_comp, Finset.prod_const_one]
  rfl
end GlobalTheory.HermTensorKernel
