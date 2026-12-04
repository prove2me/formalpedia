-- Prove2me | solution 1 for GlobalTheory.GenericIso.moved_sec_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:54.401051+00:00
-- url     : https://prove2.me/submissions/9748d929-5646-4e6d-a3d1-07714b80c0de

import Mathlib
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyPullbackGeneric
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExpandsGOfGenericRel
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericRel
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_2c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoData
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ea.hex_3b.Thm_GlobalTheory_FieldBaseChange_isoRelM_iff
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericIso
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaBaseChange GlobalTheory.ThetaDescent GlobalTheory.RigidSections
variable {S W : Scheme.{0}} {t : W ⟶ S} {A A' : Over S} [GrpObj A] [GrpObj A'] {Φ : A'.left ⟶ A.left}
  {L : LB A.left} {L' : LB A'.left}
  {ω : (Over.mk t ⊗ A).left ⟶ (Over.mk t ⊗ A').left} {Y Y' N N' V V' : Scheme.{0}} {M : LB N} {M' : LB N'}
namespace GlobalTheory.GenericIso
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB)
    {c₀ : Y ⟶ A.left} {q : Y ⟶ N} {w : LB.Iso (L.pull c₀) (M.pull q)}
    {c₁ : Y' ⟶ A'.left} {n₁ : A'.left ⟶ Y'} (hn₁ : c₁ ≫ n₁ = 𝟙 _) {q' : Y' ⟶ N'} {w' : LB.Iso (L'.pull c₁) (M'.pull q')}
    {P : Y' ⟶ Y} {wM : LB.Iso (M'.pull q') (M.pull (P ≫ q))} (hP : P ≫ c₀ = c₁ ≫ Φ)
    {v₂ : LB.Iso (L'.pull c₁) (L.pull (c₁ ≫ Φ))}
    (hsq : ∀ (Z : Scheme.{0}) (f : Z ⟶ Y') (z : Z) (j : M.ι) (j' : M'.ι) (i : L.ι) (i' : L'.ι),
        q (P (f z)) ∈ M.U j → q' (f z) ∈ M'.U j' → (c₁ ≫ Φ) (f z) ∈ L.U i → c₁ (f z) ∈ L'.U i' →
        isoVal w (f ≫ P) z j i * isoVal v₂ f z i i' = isoVal wM f z j j' * isoVal w' f z j' i')
    {v : LB.Iso L' (L.pull Φ)}
    (hv : ∀ (Z : Scheme.{0}) (f : Z ⟶ A'.left) (z : Z) (j : L.ι) (i : L'.ι),
      Φ (f z) ∈ L.U j → f z ∈ L'.U i → Geo.Tor.gw v f z j i = isoVal v₂ (f ≫ n₁) z j i)
    {m : V ⟶ Y} {h : V ⟶ (Over.mk t ⊗ A).left} {m' : V' ⟶ Y'} {h' : V' ⟶ (Over.mk t ⊗ A').left} {Ξ : V' ⟶ V}
    (x₁ : (Ξ ≫ h) ≫ ω = h') (x₂ : Ξ ≫ m = m' ≫ P) {k : ℕ}
    {s' : LB.Sec (LPow A' L' k (Over.mk t))} {s : LB.Sec (LPow A L k (Over.mk t))} (hs : Moved v ω s' s)
    {σ : LB.Sec (LB.LinComb M (K := Fin 1) (fun _ => m ≫ q) (fun _ => (k : ℤ)))}
    {σ' : LB.Sec (LB.LinComb M' (K := Fin 1) (fun _ => m' ≫ q') (fun _ => (k : ℤ)))}
    (H : GeneratorPullback.IsoRelM L M c₀ q w m k (snd (Over.mk t) A).left h s (m ≫ q) (𝟙 _) σ)
    (H' : GeneratorPullback.IsoRelM L' M' c₁ q' w' m' k (snd (Over.mk t) A').left h' s' (m' ≫ q') (𝟙 _) σ')
    (Z : Scheme.{0}) (r : Z ⟶ V') (z : Z) (j : M.ι) (j' : M'.ι)
    (hp : (r ≫ Ξ ≫ m ≫ q) z ∈ M.U j) (hp' : (r ≫ m' ≫ q') z ∈ M'.U j') :
    gs (r ≫ Ξ) z (LB.wchart M (fun _ : Fin 1 => m ≫ q) (fun _ => j)) (σ.f (fun _ => j)) =
      (isoVal wM (r ≫ m') z j j' ^ (k : ℤ)).val *
        gs r z (LB.wchart M' (fun _ : Fin 1 => m' ≫ q') (fun _ => j')) (σ'.f (fun _ => j')) := by
  obtain ⟨i, hi⟩ := exists_chart hL (Φ (c₁ (m' (r z))))
  obtain ⟨i', hi'⟩ := exists_chart hL' (c₁ (m' (r z)))
  have y₁ : (Ξ ≫ m) ≫ q = (m' ≫ P) ≫ q := by rw [x₂]
  have y₂ : (Ξ ≫ m) ≫ c₀ = m' ≫ c₁ ≫ Φ := by rw [x₂, Category.assoc, hP]
  have y₃ : (Ξ ≫ h) ≫ (snd (Over.mk t) A).left = m' ≫ c₁ ≫ Φ := by rw [Category.assoc, H.1, ← Category.assoc, y₂]
  have y₄ : ((Ξ ≫ h) ≫ ω) ≫ (snd (Over.mk t) A').left = m' ≫ c₁ := by rw [x₁, H'.1]
  have a := (isoRelM_iff w m k h H.1 _ H.2.1 s σ).1 H Z (r ≫ Ξ) z j i hp
    ((congrArg (fun f : V' ⟶ A.left => f (r z) ∈ L.U i) y₂).mpr hi)
  have a' := (isoRelM_iff w' m' k h' H'.1 _ H'.2.1 s' σ').1 H' Z r z j' i' hp' hi'
  have b := hs Z ((r ≫ Ξ) ≫ h) z i i'
    ((congrArg (fun f : V' ⟶ A.left => f (r z) ∈ L.U i) y₃).mpr hi)
    ((congrArg (fun f : V' ⟶ A'.left => f (r z) ∈ L'.U i') y₄).mpr hi')
  have e₁ : ((r ≫ Ξ) ≫ h) ≫ ω = r ≫ h' := by rw [← x₁]; simp only [Category.assoc]
  have e₂ : (r ≫ h') ≫ (snd (Over.mk t) A').left = (r ≫ m') ≫ c₁ := by
    rw [Category.assoc, H'.1, Category.assoc]
  rw [e₁, e₂, hv Z ((r ≫ m') ≫ c₁) z i i' hi hi', Category.assoc _ c₁, hn₁, Category.comp_id] at b
  have c := hsq Z (r ≫ m') z j j' i i' ((congrArg (fun f : V' ⟶ N => f (r z) ∈ M.U j) y₁).mp hp) hp' hi hi'
  have e₃ : (r ≫ Ξ) ≫ m = (r ≫ m') ≫ P := by rw [Category.assoc, x₂, Category.assoc r]
  rw [Category.comp_id] at a a'
  rw [e₃] at a
  refine a.trans ((congrArg _ b).trans (Eq.trans ?_ (congrArg _ a').symm))
  rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul, ← mul_zpow, ← mul_zpow, c]
end GlobalTheory.GenericIso
