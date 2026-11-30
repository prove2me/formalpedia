-- Prove2me | solution 1 for GlobalTheory.ZM.siegPB_iff_tSieg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:14:37.366487+00:00
-- url     : https://prove2.me/submissions/3c123a96-f136-495b-a49f-ba445a3d364b

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_ZM_SiegPull_lbIso_pull_comp
import Theorems.hex_04.hex_2c.Thm_GlobalTheory_ZM_SiegPull_exists_isSquare
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_ZM_SiegPull_isSquare_tensor
import Theorems.hex_23.hex_83.Thm_GlobalTheory_ZM_SiegPull_isSquare_comp
import Theorems.hex_f0.hex_32.Thm_GlobalTheory_ZM_SiegPull_isSquare_unique
import Theorems.hex_96.hex_3f.Thm_GlobalTheory_ZM_SiegPull_lbIso_lam_pull
import Theorems.hex_5e.hex_4b.Thm_GlobalTheory_ZM_SiegPull_lev_comm_of_basis
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory.ZM.SiegPull
namespace GlobalTheory.ZM
theorem _root_.solution : ∀ (g k : ℕ) (J La : Type) [AddCommGroup La] (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] La) (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (ζ : B) (S S' : Scheme.{0}) (s : S ⟶ Sp o) (s₁ : S ⟶ Sp B) (s' : S' ⟶ Sp o) (s₁' : S' ⟶ Sp B) (t : TObj g k J b s) (c : SiegPre g k ζ s₁) (t' : TObj g k J b s') (c' : SiegPre g k ζ s₁') (f : S' ⟶ S), TSieg bas bas' t c → TMap t' t f → (SiegPB c' c f ↔ TSieg bas bas' t' c') := by
  intro g k J La _ bas bas' o B _ _ b ζ S S' s s₁ s' s₁' t c t' c' f hc ht
  let _ := t.ab.comm
  let _ := t'.ab.comm
  obtain ⟨ψ, hψm, hψL, hψp⟩ := hc
  obtain ⟨χ, hχ, hχL, hχp, -⟩ := ht
  obtain ⟨χ₂, hχ₂⟩ := exists_isSquare (G := t.A) (G' := t'.A) (f := f) hχ.1.w
  have hLam : LBIso (abelian₂ t'.A t'.L) ((abelian₂ t.A t.L).pull χ₂) := lbIso_lam_pull hχ hχL hχ₂
  have hLt : (abelian₂ t.A t.L).IsLB := DVR.linComb_isLB _ t.isLB _ _
  have hLt' : (abelian₂ t'.A t'.L).IsLB := DVR.linComb_isLB _ t'.isLB _ _
  have hhi : ψ.hom.left ≫ ψ.inv.left = 𝟙 _ := by
    rw [← Over.comp_left, ψ.hom_inv_id, Over.id_left]
  have hih : ψ.inv.left ≫ ψ.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ψ.inv_hom_id, Over.id_left]
  constructor
  · rintro ⟨φ, φ₂, hφ, hsq, hP, hlev⟩
    have hψg : IsGrpPullback c.A t.A (𝟙 S) ψ.hom.left := isGrpPullback_of_iso ψ
    have h1 : IsGrpPullback c'.A t.A f (φ ≫ ψ.hom.left) :=
      (IsGrpPullback.comp hφ hψg).congr (Category.comp_id f) rfl
    obtain ⟨e, hem, heχ⟩ := grpPullback_iso h1 hχ
    have sq1 := isSquare_comp (isSquare_tensor e.hom) hχ₂
    have sq2 := isSquare_comp hsq (isSquare_tensor ψ.hom)
    have heq : (e.hom ⊗ₘ e.hom).left ≫ χ₂ = φ₂ ≫ (ψ.hom ⊗ₘ ψ.hom).left := isSquare_unique sq1 sq2 heχ
    refine ⟨e, hem, ?_, fun i => ?_⟩
    · have x1 := lbIso_pull_comp hψL φ₂
      have x2 := lbIso_pull_comp hLam (e.hom ⊗ₘ e.hom).left
      rw [heq] at x2
      exact LBIso.trans c'.isLB (pull_isLB c.isLB φ₂) (pull_isLB hLt' _) hP
        (LBIso.trans (pull_isLB c.isLB φ₂) (pull_isLB hLt _) (pull_isLB hLt' _) x1 x2.symm)
    · apply hχ.1.hom_ext
      · rw [Over.comp_left, Category.assoc, heχ, ← Category.assoc, hlev, Category.assoc, ← Over.comp_left,
          hψp i, hχp i]
      · rw [Over.w, Over.w]
        rfl
  · rintro ⟨ψ', hψ'm, hψ'L, hψ'p⟩
    have hψg : IsGrpPullback c.A t.A (𝟙 S) ψ.hom.left := isGrpPullback_of_iso ψ
    have hn : IsGrpPullback c'.A t.A (f ≫ 𝟙 S) ((ψ'.hom.left ≫ χ ≫ ψ.inv.left) ≫ ψ.hom.left) :=
      (IsGrpPullback.comp (isGrpPullback_of_iso ψ') hχ).congr (by rw [Category.id_comp, Category.comp_id])
        (by rw [Category.assoc, Category.assoc, hih, Category.comp_id])
    have hφ : IsGrpPullback c'.A c.A f (ψ'.hom.left ≫ χ ≫ ψ.inv.left) := by
      refine IsGrpPullback.cancel hψg hn ?_
      rw [Category.assoc, Category.assoc, Over.w ψ.inv, hχ.1.w, ← Category.assoc, Over.w ψ'.hom]
    obtain ⟨φ₂, hsq⟩ := exists_isSquare hφ.1.w
    have sq1 := isSquare_comp (isSquare_tensor ψ'.hom) hχ₂
    have sq2 := isSquare_comp hsq (isSquare_tensor ψ.hom)
    have heq : (ψ'.hom ⊗ₘ ψ'.hom).left ≫ χ₂ = φ₂ ≫ (ψ.hom ⊗ₘ ψ.hom).left :=
      isSquare_unique sq1 sq2 (by rw [Category.assoc, Category.assoc, hih, Category.comp_id])
    refine ⟨_, φ₂, hφ, hsq, ?_, ?_⟩
    · have x1 := lbIso_pull_comp hψL φ₂
      have x2 := lbIso_pull_comp hLam (ψ'.hom ⊗ₘ ψ'.hom).left
      rw [heq] at x2
      exact LBIso.trans c'.isLB (pull_isLB hLt' _) (pull_isLB c.isLB φ₂) hψ'L
        (LBIso.trans (pull_isLB hLt' _) (pull_isLB hLt _) (pull_isLB c.isLB φ₂) x2 x1.symm)
    · intro a
      refine lev_comm_of_basis hφ (bas.trans bas'.symm) c.lev c'.lev c.lev_add c'.lev_add (fun i => ?_) a
      change (c'.lev (bas'.symm (bas (Pi.single i 1)))).left ≫ ψ'.hom.left ≫ χ ≫ ψ.inv.left =
        f ≫ (c.lev (bas'.symm (bas (Pi.single i 1)))).left
      rw [← Category.assoc, ← Over.comp_left, hψ'p i, ← Category.assoc, hχp i, Category.assoc, ← hψp i,
        Over.comp_left, Category.assoc, hhi, Category.comp_id]
end GlobalTheory.ZM
