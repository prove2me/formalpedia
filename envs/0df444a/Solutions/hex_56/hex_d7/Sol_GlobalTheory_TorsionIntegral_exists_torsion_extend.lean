-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.exists_torsion_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:38.676586+00:00
-- url     : https://prove2.me/submissions/7647a697-5943-47a6-b991-70f5e25fdb08

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Theorems.hex_a3.hex_e0.Thm_GlobalTheory_TorsionIntegral_Restricts_isPullF
import Theorems.hex_20.hex_7d.Thm_GlobalTheory_TorsionIntegral_Restricts_isZero
import Theorems.hex_cd.hex_dd.Thm_GlobalTheory_TorsionIntegral_Restricts_isAdd
import Theorems.hex_18.hex_eb.Thm_GlobalTheory_TorsionIntegral_exists_restricts
import Theorems.hex_6e.hex_ca.Thm_GlobalTheory_TorsionIntegral_th_mem_range
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_31.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionIntegral
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {T : Over (Spec (CommRingCat.of R))} (φ : TF (R := R) F ⟶ T) (z : (TF (R := R) F).left)
variable (hd : ∀ (U : T.left.Opens) (y : T.left), y ∈ U → φ.left z ∈ U)
  (hi : ∀ (U : T.left.Opens), φ.left z ∈ U → Function.Injective (gm φ.left z U))
  (he : ∀ ψ ψ' : T.left ⟶ D.P.A.left, φ.left ≫ ψ = φ.left ≫ ψ' → ψ = ψ')
include hd hi he
variable {J₀ : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ₀ : Good D.P.L z J₀)
  (h₀ : ∀ (q : T.left ⟶ D.P.A.left) (y : T.left), q y ∈ D.P.L.U (J₀ (φ.left ≫ q)))
include hJ₀ h₀
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution {N : ℕ} (g : GtPtF D F) (hg : GtTors D N g) (b' : T ⟶ D.P.A) (hb : φ ≫ b' = g.b)
    (S : Set D.X) (hS : Submodule.span ℤ S = ⊤)
    (hv : ∀ χ ∈ S, val (g.s χ) (𝟙 _) z J₀ ^ N ∈ (gm φ.left z ⊤).range → val (g.s χ) (𝟙 _) z J₀ ∈ (gm φ.left z ⊤).range) :
    ∃ g' : GtPt D T, GtPt.IsPullF F φ.left g' g ∧ ∃ h, GtPt.IsNsmul N g' h ∧ h.IsZero := by
  obtain ⟨h, ⟨gs, hz, hs, rfl⟩, hl⟩ := hg
  let π := QuotientGroup.mk' (gm φ.left z ⊤).range
  have hπ : ∀ v, π v = 1 ↔ v ∈ (gm φ.left z ⊤).range := fun v => QuotientGroup.eq_one_iff v
  have chain : ∀ i : Fin (N + 1), φ ≫ b' ^ i.val = (gs i).b ∧
      ∀ χ, π (val ((gs i).s χ) (𝟙 _) z J₀) = π (val (g.s χ) (𝟙 _) z J₀) ^ i.val := by
    intro i
    induction i using Fin.induction with
    | zero =>
      obtain ⟨e, ev⟩ := (isZero_iff _).1 hz
      refine ⟨by rw [e]; exact (congrArg _ (pow_zero _)).trans (MonObj.comp_one φ), fun χ => ?_⟩
      rw [ev χ z J₀ hJ₀, map_one]
      exact (pow_zero _).symm
    | succ i ih =>
      obtain ⟨e, ev⟩ := (isAdd_iff _ _ _).1 (hs i)
      refine ⟨by rw [e, Fin.val_succ, pow_succ, MonObj.comp_mul, hb, ← ih.1, Fin.val_castSucc], fun χ => ?_⟩
      have k := congrArg π (ev χ z J₀ hJ₀)
      have k₁ := (hπ _).2 (th_mem_range φ z hJ₀ h₀ (cP D T χ) (b' ^ i.castSucc.val) b')
      rw [comp_cP, ih.1, hb] at k₁
      rw [map_mul, map_mul, k₁, _root_.mul_one, ih.2] at k
      rw [k, Fin.val_succ, pow_succ, Fin.val_castSucc]
  let f : D.X →+ Additive (_ ⧸ (gm φ.left z ⊤).range) :=
    AddMonoidHom.mk' (fun χ => Additive.ofMul (π (val (g.s χ) (𝟙 _) z J₀))) fun χ χ' => by
      have e := ((val_mul hJ₀ _ _ _).trans (congrArg₂ (· * ·) rfl (val_cubAt hJ₀ _ _ _))).symm.trans
        ((val_corr hJ₀ (g.mult χ χ') (𝟙 _)).trans (val_mul hJ₀ _ _ _))
      have k := congrArg π e
      have k₁ := (hπ _).2 (th_mem_range φ z hJ₀ h₀ (cP D T χ) (cP D T χ') b')
      rw [comp_cP, comp_cP, hb] at k₁
      rw [map_mul, map_mul] at k
      exact congrArg Additive.ofMul (((congrArg _ k₁).trans (_root_.mul_one _)).symm.trans k)
  have hf : f.toIntLinearMap = 0 := LinearMap.ext_on hS fun χ hχ => by
    have k := (chain (Fin.last N)).2 χ
    rw [((isZero_iff _).1 hl).2 χ z J₀ hJ₀, map_one, ← map_pow] at k
    exact congrArg Additive.ofMul ((hπ _).2 (hv χ hχ ((hπ _).1 k.symm)))
  have h1 : ∀ χ, π (val (g.s χ) (𝟙 _) z J₀) = 1 := fun χ => LinearMap.congr_fun hf χ
  obtain ⟨g', hg'⟩ := exists_restricts φ z hd hi he hJ₀ h₀ g b' hb fun χ => (hπ _).1 (h1 χ)
  choose gs' hgs' using fun i => exists_restricts φ z hd hi he hJ₀ h₀ (gs i) _ (chain i).1 fun χ =>
    (hπ _).1 (by rw [(chain i).2, h1, one_pow])
  exact ⟨g', hg'.isPullF, gs' (Fin.last N), ⟨gs', (hgs' 0).isZero φ z hd hi he hz,
    fun i => (hgs' _).isAdd φ z hd hi he hg' (hgs' _) (hs i), rfl⟩, (hgs' _).isZero φ z hd hi he hl⟩
end GlobalTheory.TorsionIntegral
