-- Prove2me | solution 1 for GlobalTheory.VeryAmplePow.ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:30.713109+00:00
-- url     : https://prove2.me/submissions/fb11e6d2-0857-426e-8d5c-05236ed95676

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_3c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsUnitIffMem
import Theorems.hex_c9.hex_78.Thm_GlobalTheory_VeryAmplePow_affine_surj
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_VeryAmplePow_exists_ratio
import Theorems.hex_fa.hex_84.Thm_GlobalTheory_VeryAmplePow_valuative
import Theorems.hex_37.hex_a3.Thm_GlobalTheory_VeryAmplePow_isUnit_sval
import Theorems.hex_99.hex_11.Thm_GlobalTheory_VeryAmplePow_formEq_pow
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.VeryAmplePow
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
namespace GlobalTheory.VeryAmplePow
theorem _root_.solution : (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 1 ≤ n → ∀ U : S.Opens, IsAffineOpen U → ∃ (m : ℕ) (b : Fin (m + 1) → LB.Sec (LPow P.A P.L n (overRes (T := baseOver S) U))), ∀ (T' : Over S) [IsAffine T'.left] (h : T' ⟶ overRes (T := baseOver S) U) (b' : Fin (m + 1) → LB.Sec (LPow P.A P.L n T')), (∀ i, IsPullSec P.A P.L n (h ▷ P.A) (whiskerRight_snd h P.A) (b i) (b' i)) → Submodule.span Γ(T'.left, ⊤) (Set.range fun i => (SecM.ofSec P.A (b' i) : SecM P.A P.L n T')) = ⊤) → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (n : ℕ), 2 ≤ n → ∀ x : Over.mk t ⟶ P.A, ∃ (s : LB.Sec (LPow P.A P.L n (Over.mk t))) (τ : LB.Gen (LB.LinComb P.L (Y := (Over.mk t).left) (K := Fin 1) (fun _ => x.left) (fun _ => (n : ℤ)))) (v : Γ((Over.mk t).left, ⊤)), τ.IsGen ∧ IsValueAt P.A P.L n s x τ v ∧ IsUnit v) → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 3 ≤ n → ∀ (T : Over S) [IsLocallyNoetherian T.left] (x y : T ⟶ P.A) (τx : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => x.left) (fun _ => (n : ℤ)))) (τy : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => y.left) (fun _ => (n : ℤ)))), τx.IsGen → τy.IsGen → (∀ (T' : Over S) [IsAffine T'.left] (h : T' ⟶ T) (s : LB.Sec (LPow P.A P.L n T')) (vx vy : Γ(T'.left, ⊤)), IsValueAt P.A P.L n s (h ≫ x) (LB.pullGen P.L _ _ τx h.left) vx → IsValueAt P.A P.L n s (h ≫ y) (LB.pullGen P.L _ _ τy h.left) vy → vx = vy) → x = y) → AmpleSt := by
  intro hS hG hM S _ P n hn
  suffices H : VeryAmpleAt P.A P.L n from
    ⟨fun U hU => by obtain ⟨m, s, h, -⟩ := H U hU; exact ⟨m, s, h⟩, H⟩
  intro U hU
  obtain ⟨m, b, hb⟩ := hS S P n (by omega) U hU
  have hL := P.isLB
  have : IsProper P.A.hom := P.isAb.proper
  have : IsAffine U.toScheme := hU
  let T : Over S := overRes (T := baseOver S) U
  let Y : Scheme.{0} := (P.A.hom ⁻¹ᵁ U).toScheme
  let w : Y ⟶ P.A.left := (P.A.hom ⁻¹ᵁ U).ι
  let f : Y ⟶ U.toScheme := P.A.hom ∣_ U
  have hf : f ≫ T.hom = w ≫ P.A.hom := by
    change f ≫ U.ι ≫ 𝟙 S = _
    rw [Category.comp_id]
    exact morphismRestrict_ι _ _
  obtain ⟨e, e₁, e₂⟩ : ∃ e : Y ⟶ (T ⊗ P.A).left, e ≫ (fst T P.A).left = f ∧ e ≫ (snd T P.A).left = w :=
    ⟨pullback.lift f w hf, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hs : ∀ i, ∃ s : LB.Sec (LB.LinComb P.L (K := Fin n) (fun _ => w) (fun _ => 1)),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) J, Good P.L z J → sval s r z J =
        sval (φ := fun _ : Fin 1 => (snd T P.A).left) (ε := fun _ => (n : ℤ)) (b i) (r ≫ e) z J := fun i => by
    obtain ⟨s, hs⟩ := exists_sec hL (formEq_pow _ w e₂ n)
      (H1.SectionArithmetic.pullSec (φ := fun _ : Fin 1 => (snd T P.A).left) (ε := fun _ => (n : ℤ)) (b i) e)
    exact ⟨s, fun Z r z J hJ => (hs Z r z J hJ).trans (H1.SectionArithmetic.sval_pullSec _ e r z hJ)⟩
  choose s hs using hs
  have key' : ∀ (T' : Over S) [IsAffine T'.left] (h : T' ⟶ T) (σ : LB.Sec (LPow P.A P.L n T')),
      ∃ c : Fin (m + 1) → Γ(T'.left, ⊤), ∀ (x : T' ⟶ P.A) (g : T'.left ⟶ Y), g ≫ f = h.left → g ≫ w = x.left →
      ∀ (τ : LB.Gen (LB.LinComb P.L (Y := T'.left) (K := Fin 1) (fun _ => x.left) (fun _ => (n : ℤ))))
        (v : Γ(T'.left, ⊤)), IsValueAt P.A P.L n σ x τ v → ∀ z J, Good P.L z J →
        gs (𝟙 _) z ⊤ v * (val τ (𝟙 _) z J).val = ∑ i, gs (𝟙 _) z ⊤ (c i) * sval (s i) g z J := by
    intro T' _ h σ
    obtain ⟨c, hc⟩ := key P.A b T' h (hb T' h) σ
    refine ⟨c, fun x g a₁ a₂ τ v hv z J hJ => ?_⟩
    rw [hc x (g ≫ e) (by rw [Category.assoc, e₁, a₁]) (by rw [Category.assoc, e₂, a₂]) τ v hv z J hJ]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i _ g z J hJ]
  have hcov : ⨆ i, nonzeroLocus (s i) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    let K := AlgebraicClosure (Y.residueField y)
    let g : Spec (.of K) ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫ Y.fromSpecResidueField y
    let z : Spec (.of K) := IsLocalRing.closedPoint K
    have hz : g z = y := Scheme.fromSpecResidueField_apply y _
    let x : Over.mk (g ≫ w ≫ P.A.hom) ⟶ P.A := Over.homMk (g ≫ w) (Category.assoc _ _ _)
    obtain ⟨σ, τ, v, -, hv, hu⟩ := hG S P K (g ≫ w ≫ P.A.hom) n (by omega) x
    have : IsAffine (Over.mk (g ≫ w ≫ P.A.hom)).left := inferInstanceAs (IsAffine (Spec (.of K)))
    obtain ⟨c, hc⟩ := key' (Over.mk (g ≫ w ≫ P.A.hom)) (Over.homMk (g ≫ f) (by
      change (g ≫ f) ≫ T.hom = g ≫ w ≫ P.A.hom
      rw [Category.assoc, hf])) σ
    choose J hJ using fun χ : Spec (.of K) ⟶ P.A.left => exists_chart hL (χ z)
    have k := hc x g rfl rfl τ v hv z J hJ
    have u : IsUnit (gs (𝟙 (Over.mk (g ≫ w ≫ P.A.hom)).left) z ⊤ v) := by
      rw [gs_eq _ _ ⊤ trivial]
      exact (hu.map _).map _
    obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (k ▸ u.mul (Units.isUnit _))
    exact Opens.mem_iSup.2 ⟨i, hz ▸ (isUnit_sval (s i) g z hJ).1 (isUnit_of_mul_isUnit_right hi)⟩
  refine ⟨m, s, hcov, fun i => ?_⟩
  choose ρ hρ using fun j => exists_ratio (s i) (s j)
  have := affine_surj f (nonzeroLocus (s i)) ρ le_top (valuative s hcov i ρ hρ) ?_
  · refine ⟨this.1, ρ, fun j k => fn_ext fun y hy => ?_, this.2⟩
    exact (gs_res _ y _ hy _).trans ((hρ j _ (𝟙 Y) y k hy.1 hy.2).trans ((gs_mul _ y _ hy _ _).trans
      (congrArg₂ (· * ·) (gs_res _ y _ hy _) (gs_res _ y _ hy _))).symm)
  intro Z _ x y hx hy hxy hr
  let Z' : Over S := Over.mk (x ≫ w ≫ P.A.hom)
  let x' : Z' ⟶ P.A := Over.homMk (x ≫ w) (Category.assoc _ _ _)
  let y' : Z' ⟶ P.A := Over.homMk (y ≫ w) (by
    change (y ≫ w) ≫ P.A.hom = x ≫ w ≫ P.A.hom
    rw [Category.assoc, ← hf, reassoc_of% hxy])
  let q : Z' ⟶ T := Over.homMk (x ≫ f) (by
    change (x ≫ f) ≫ T.hom = x ≫ w ≫ P.A.hom
    rw [Category.assoc, hf])
  obtain ⟨τx, gx, hτx⟩ := exists_frame hL w n (s i) x hx x'.left rfl
  obtain ⟨τy, gy, hτy⟩ := exists_frame hL w n (s i) y hy y'.left rfl
  have : IsLocallyNoetherian Z'.left := inferInstanceAs (IsLocallyNoetherian Z)
  have E := hM S P n (by omega) Z' x' y' τx τy gx gy fun T' _ h σ vx vy hvx hvy => by
    obtain ⟨c, hc⟩ := key' T' (h ≫ q) σ
    refine fn_ext fun z _ => ?_
    choose J hJ using fun χ : T'.left ⟶ P.A.left => exists_chart hL (χ z)
    have aux : ∀ (x : Z ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ nonzeroLocus (s i)) (v u : T'.left.presheaf.stalk z),
        u = sval (s i) (h.left ≫ x) z J → v * u = ∑ j, gs (𝟙 _) z ⊤ (c j) * sval (s j) (h.left ≫ x) z J →
        v = ∑ j, gs (𝟙 _) z ⊤ (c j) * gs h.left z ⊤ ((x.appLE _ ⊤ hx).hom (ρ j)) := by
      rintro x hx v _ rfl hv
      have hm : (h.left ≫ x) z ∈ nonzeroLocus (s i) := hx trivial
      refine ((isUnit_sval (s i) (h.left ≫ x) z hJ).2 hm).mul_left_inj.1 (hv.trans ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.mul_assoc]
      refine congrArg _ ((hρ j _ (h.left ≫ x) z _ hm (Good.mem hJ _ _)).trans (congrArg (· * _) ?_))
      exact (gs_appLE h.left x z _ ⊤ hx trivial _).symm
    have a₁ := aux x hx _ _ ((congrArg Units.val (val_pull hJ τx h.left (𝟙 _))).trans
      ((hτx _ _ z J hJ).trans (by rw [Category.id_comp])))
      (hc (h ≫ x') (h.left ≫ x) (Category.assoc _ _ _) (Category.assoc _ _ _) _ vx hvx z J hJ)
    have a₂ := aux y hy _ _ ((congrArg Units.val (val_pull hJ τy h.left (𝟙 _))).trans
      ((hτy _ _ z J hJ).trans (by rw [Category.id_comp])))
      (hc (h ≫ y') (h.left ≫ y) ((Category.assoc _ _ _).trans (congrArg (h.left ≫ ·) hxy.symm))
        (Category.assoc _ _ _) _ vy hvy z J hJ)
    rw [a₁, a₂]
    exact Finset.sum_congr rfl fun j _ => by rw [hr j]
  exact (cancel_mono w).1 (congrArg (fun a => a.left) E)
end GlobalTheory.VeryAmplePow
