-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.sq_eq_of_weilIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:04:21.134897+00:00
-- url     : https://prove2.me/submissions/4ca2d928-141c-4495-b78a-b5e5b854c010

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_61.hex_9f.Thm_GlobalTheory_MatrixBundle_pull_pairCls
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_39.hex_78.Thm_GlobalTheory_PairingComb_weilIs_linComb
import Theorems.hex_65.hex_d2.Thm_GlobalTheory_WeilIsogeny_weilIs_pow
import Theorems.hex_84.hex_20.Thm_GlobalTheory_WeilIsogeny_weilIs_pull_hom
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G) {k : ℤ} {T : Over S} {Λ : Type}
    [AddCommGroup Λ] (l : Λ → (T ⟶ A)) (hl : ∀ a b, l (a + b) = l a * l b) (ω : Λ → Λ → ℤ)
    (hω₁ : ∀ a a' b, ω (a + a') b = ω a b + ω a' b) (hω₂ : ∀ a b b', ω a (b + b') = ω a b + ω a b')
    (ξ : Γ(T.left, ⊤)ˣ)
    (hw : ∀ a b, Out.WeilIs A (P.pull (lift (𝟙 A) (𝟙 A)).left) k (l a) (l b) (ξ ^ (2 * ω a b)))
    {x y : T ⟶ G} {α β : Fin n → Λ} (hx : ∀ u, x ≫ pr u = l (α u)) (hy : ∀ u, y ≫ pr u = l (β u))
    {c : Γ(T.left, ⊤)ˣ} (hc : Out.WeilIs G (matLB P pr W) k x y c) :
    c ^ 2 = ξ ^ (2 * ∑ u, ∑ v, (W + W.transpose) u v * ω (α u) (β v)) := by
  have h := LB.isLB_linComb hP (fun uv : Fin n × Fin n => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)
  have hD := pull_isLB hP (lift (𝟙 A) (𝟙 A)).left
  have := hA.comm
  let φ : (Fin n × Fin n) × Fin 3 → (G ⟶ A) := fun i => ![pr i.1.1 * pr i.1.2, pr i.1.1, pr i.1.2] i.2
  let e : (Fin n × Fin n) × Fin 3 → ℤ := fun i => ![W i.1.1 i.1.2, -W i.1.1 i.1.2, -W i.1.1 i.1.2] i.2
  let m : (Fin n → Λ) → (Fin n × Fin n) × Fin 3 → Λ := fun α i => ![α i.1.1 + α i.1.2, α i.1.1, α i.1.2] i.2
  have hφ : ∀ i, IsMonHom (φ i) := by
    rintro ⟨⟨u, v⟩, j⟩
    have := hpr u
    have := hpr v
    fin_cases j
    · show IsMonHom (lift (pr u) (pr v) ≫ μ)
      infer_instance
    · exact hpr u
    · exact hpr v
  have hm : ∀ (x : T ⟶ G) (α : Fin n → Λ), (∀ u, x ≫ pr u = l (α u)) → ∀ i, x ≫ φ i = l (m α i) := by
    rintro x α hx ⟨⟨u, v⟩, j⟩
    fin_cases j
    · exact (MonObj.comp_mul _ _ _).trans ((congrArg₂ (· * ·) (hx u) (hx v)).trans (hl _ _).symm)
    · exact hx u
    · exact hx v
  have hM := PairingComb.weilIs_linComb hG hA hD φ hφ e (n := k) (x := x) (y := y)
    (fun i => ξ ^ (2 * ω (m α i) (m β i))) fun i => by rw [hm x α hx, hm y β hy]; exact hw _ _
  have hM' := LB.isLB_linComb hD (fun i => (φ i).left) e
  have h2 : (lbPow (matLB P pr W) 2).IsLB := LB.isLB_linComb h _ _
  have d : ∀ f : G ⟶ A, pull f.left (cls _ hD) = pairCls (cls P hP) f f := fun f =>
    (pull_pairCls (cls P hP) f (𝟙 A) (𝟙 A)).trans (by rw [Category.comp_id])
  have iso : LBIso (lbPow (matLB P pr W) 2)
      ((LB.LinComb (P.pull (lift (𝟙 A) (𝟙 A)).left) (fun i => (φ i).left) e).pull (𝟙 G :).left) := by
    refine (cls_eq_iff h2 (pull_isLB hM' _)).1 ?_
    rw [cls_lbPow h, cls_pull hM', cls_linComb hD, cls_linComb hP]
    refine Eq.trans ?_ (pull_id _).symm
    rw [Fintype.sum_prod_type (f := fun i => e i • pull (φ i).left (cls _ hD)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [Fin.sum_univ_three, d, d, d]
    show 2 • W uv.1 uv.2 • pairCls (cls P hP) (pr uv.1) (pr uv.2) =
      W uv.1 uv.2 • pairCls (cls P hP) (pr uv.1 * pr uv.2) (pr uv.1 * pr uv.2) +
        (-W uv.1 uv.2) • pairCls (cls P hP) (pr uv.1) (pr uv.1) + (-W uv.1 uv.2) • pairCls (cls P hP) (pr uv.2) (pr uv.2)
    rw [hb.mul, hb.symm _ (pr uv.1) (_ * _), hb.symm _ (pr uv.2) (_ * _), hb.mul, hb.mul, hb.symm _ (pr uv.2) (pr uv.1)]
    module
  have w := WeilIsogeny.weilIs_pull_hom hG hA h hM' (𝟙 G) iso (n := k) (x := x) (y := y)
    (by rw [Category.comp_id, Category.comp_id]; exact hM)
  refine (CommutatorPairing.weilIs_unique hG hA h (WeilIsogeny.weilIs_pow hG hA h 2 hc) w).trans ?_
  simp only [← zpow_mul]
  have z : ∀ f : (Fin n × Fin n) × Fin 3 → ℤ, ∏ i, ξ ^ f i = ξ ^ ∑ i, f i := fun f =>
    (map_sum (zpowersHom _ ξ).toAdditiveRight f _).symm
  rw [z]
  congr 1
  have s : ∑ u, ∑ v, W.transpose u v * ω (α u) (β v) = ∑ u, ∑ v, W u v * ω (α v) (β u) := Finset.sum_comm
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [s, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_three]
  show 2 * ω (α u + α v) (β u + β v) * W u v + 2 * ω (α u) (β u) * -W u v + 2 * ω (α v) (β v) * -W u v = _
  rw [hω₁, hω₂, hω₂]
  ring
end GlobalTheory.MatrixBundle
