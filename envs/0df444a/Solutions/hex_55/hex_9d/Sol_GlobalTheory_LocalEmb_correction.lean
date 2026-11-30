-- Prove2me | solution 1 for GlobalTheory.LocalEmb.correction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:07:14.645897+00:00
-- url     : https://prove2.me/submissions/4c458dc1-4841-4146-9834-ed479d965524

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmple
import Definitions.hex_0d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElement
import Definitions.hex_be.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveAlgebraisationFormalEmbedding
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveOfFormalEmbedding
import Theorems.hex_5f.hex_2e.Thm_GlobalTheory_LocalEmb_small_step
import Theorems.hex_7c.hex_0c.Thm_GlobalTheory_LocalEmb_mem_vanIdeal_of_isIso
import Theorems.hex_e9.hex_38.Thm_GlobalTheory_LocalEmb_fac_fac
import Theorems.hex_b1.hex_9a.Thm_GlobalTheory_LocalEmb_fac_quo
import Theorems.hex_de.hex_20.Thm_GlobalTheory_LocalEmb_mk_mem_ker
import Theorems.hex_89.hex_01.Thm_GlobalTheory_LocalEmb_nilpotent_ker_factor
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_11.hex_38.Thm_GlobalTheory_MorAlg_IsPull_cancel
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_MorAlg_exists_isPull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LocalEmb
open MvPolynomial GlobalTheory.Unif.PolyStep GlobalTheory.Unif.FormalEmb GlobalTheory.MorAlg
namespace GlobalTheory.LocalEmb
theorem _root_.solution {V σ : Type} [CommRing V] [IsNoetherianRing V] {M J₁ : Ideal V} (hM : M.IsMaximal)
    (hJ₁ : J₁ ≤ M) (N : ℕ) {X₀ X₁ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (V ⧸ M)))
    (f₁ : X₁ ⟶ Spec (CommRingCat.of (V ⧸ J₁))) {H₀ : LB X₀} {H₁ : LB X₁} {s₀ : σ → LB.Sec H₀} {s₁ : σ → LB.Sec H₁}
    (hH₀ : H₀.IsLB) (hH₁ : H₁.IsLB) {t : ℕ}
    (ht : ∀ τ : LB.Sec (pw H₀ t), ∃ F : MvPolynomial σ (V ⧸ M), F.IsHomogeneous t ∧
      ∀ k : H₀.ι, τ.f k = eval₂Hom (cst f₀ (H₀.U k)) (fun j => (s₀ j).f k) F)
    {F : MvPolynomial σ V} (hF : F.IsHomogeneous t) (hF0 : F ∈ vanIdeal (f₁ ≫ quo J₁) s₁) (J : Ideal V) :
    ∀ (h₁ : J ≤ J₁), M ^ N ≤ J → M * J₁ ≤ J → ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (V ⧸ J)))
      (j₀ : X₀ ⟶ X) (β : X₁ ⟶ X), Flat f → IsPullback j₀ f₀ f (fac (h₁.trans hJ₁)) → IsPullback β f₁ f (fac h₁) →
      ∀ (H : LB X) (s : σ → LB.Sec H), H.IsLB → IsPull j₀ s s₀ → IsPull β s s₁ →
      ∃ G ∈ J₁ • homogeneousSubmodule σ V t, F - G ∈ vanIdeal (f ≫ quo J) s := by
  induction J using IsNoetherian.induction with
  | hgt J ih => ?_
  intro h₁ hN hm X f j₀ β hf P₀ P₁ H s hH h₀ h'
  have c₁ : β ≫ f ≫ quo J = f₁ ≫ quo J₁ := by rw [← Category.assoc, P₁.w, Category.assoc, fac_quo]
  by_cases hle : J₁ ≤ J
  · have : IsIso (fac h₁) := ⟨fac hle, by rw [fac_fac]; simp [fac], by rw [fac_fac]; simp [fac]⟩
    have : IsIso β := P₁.isIso_fst_of_isIso
    refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero]
    exact mem_vanIdeal_of_isIso _ hH₁ h' hF (c₁ ▸ hF0)
  obtain ⟨a, ha₁, ha⟩ := SetLike.not_le_iff_exists.1 hle
  have haJ : a ∈ J ⊔ Ideal.span {a} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  have l₁ : J ≤ J ⊔ Ideal.span {a} := le_sup_left
  have l₂ : J ⊔ Ideal.span {a} ≤ J₁ := sup_le h₁ ((Ideal.span_singleton_le_iff_mem _).2 ha₁)
  have P := IsPullback.of_hasPullback f (fac l₁)
  have hL := LB.isLB_pull hH (pullback.fst f (fac l₁))
  obtain ⟨s', hs'⟩ := exists_isPull (pullback.fst f (fac l₁)) hH s
  have key : ∀ {J' : Ideal V} (l : J ⊔ Ideal.span {a} ≤ J') {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of (V ⧸ J')))
      (b : Y ⟶ X), IsPullback b g f (fac (l₁.trans l)) → ∀ {K : LB Y} (u : σ → LB.Sec K), K.IsLB → IsPull b s u →
      ∃ b' : Y ⟶ pullback f (fac l₁), IsPullback b' g (pullback.snd f (fac l₁)) (fac l) ∧ IsPull b' s' u := by
    intro J' l Y g b Q K u hK hu
    have e : b ≫ f = (g ≫ fac l) ≫ fac l₁ := by rw [Q.w, Category.assoc, fac_fac]
    refine ⟨pullback.lift b (g ≫ fac l) e, IsPullback.of_right ?_ (pullback.lift_snd _ _ _) P,
      IsPull.cancel hH hL hK hs' ?_⟩
    · rwa [pullback.lift_fst, fac_fac]
    · rwa [pullback.lift_fst]
  obtain ⟨j₀', P₀', h₀'⟩ := key (l₂.trans hJ₁) f₀ j₀ P₀ s₀ hH₀ h₀
  obtain ⟨β', P₁', h₁'⟩ := key l₂ f₁ β P₁ s₁ hH₁ h'
  obtain ⟨G', hG', hFG'⟩ := ih (J ⊔ Ideal.span {a}) (lt_of_le_of_ne l₁ fun e => ha (e ▸ haJ)) l₂ (hN.trans l₁)
    (hm.trans l₁) _ (pullback.snd f (fac l₁)) j₀' β' inferInstance P₀' P₁' _ s' hL h₀' h₁'
  have hFG : (F - G').IsHomogeneous t := hF.sub (Submodule.smul_le_right hG')
  obtain ⟨G, hG, h⟩ := small_step (Ideal.Quotient.mk J) (Ideal.Quotient.factor (h₁.trans hJ₁))
    (Ideal.Quotient.factor l₁) a Ideal.Quotient.mk_surjective (Ideal.Quotient.factor_surjective _)
    (Ideal.Quotient.factor_surjective _) (nilpotent_ker_factor _ hN)
    (by
      apply le_antisymm
      · intro x hx
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨c, y, hy, rfl⟩ := Ideal.mem_span_singleton_sup.1 (sup_comm J _ ▸ (mk_mem_ker _ x).1 hx)
        rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hy, add_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · rwa [Ideal.span_singleton_le_iff_mem, mk_mem_ker])
    ((mk_mem_ker _ a).2 (hJ₁ ha₁))
    (fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mk_mem_ker, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨fun h => by_contra fun hx => ha ?_, fun h => hm (mul_comm a x ▸ Ideal.mul_mem_mul h ha₁)⟩
      obtain ⟨y, m, hm', e⟩ := hM.exists_inv hx
      have : a = y * (a * x) + m * a := by linear_combination (-a) * e
      rw [this]
      exact add_mem (Ideal.mul_mem_left J _ h) (hm (Ideal.mul_mem_mul hm' ha₁)))
    hf P₀ P hH hH₀ hL h₀ hs' ht hFG (by rwa [← Category.assoc, P.w, Category.assoc, fac_quo])
  refine ⟨G' + C a * G, add_mem hG' ?_, by rwa [← sub_sub]⟩
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem_smul ha₁ hG
end GlobalTheory.LocalEmb
