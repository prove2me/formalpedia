-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.exists_unit_isValueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:15:57.161084+00:00
-- url     : https://prove2.me/submissions/83c518de-67a1-42b5-a208-2d78e11fa2cb

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Theorems.hex_7c.hex_ba.Thm_GlobalTheory_ThetaCoord_lift_mulT
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_ThetaCoord_lift_fst_left
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_ThetaCoord_tval_mul
import Theorems.hex_73.hex_41.Thm_GlobalTheory_ThetaCoord_exists_symLift_mulPull
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaCoord_sv_act
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_ThetaCoord_sv_of_isValueAt
import Theorems.hex_28.hex_61.Thm_GlobalTheory_ThetaCoord_isValueAt_of_sv
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T T' : Over S} {k : ℤ}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {a b : ℤ} {m r n q q' : ℕ}
    (hn : n = r * m) (hq : q ∣ q') (ho : Odd q') {th th' : LB.Sec (LPow A L 1 T)} {ρ : Γ(T.left, ⊤)}
    (hρ : SecM.ofSec A th = ρ • SecM.ofSec A th')
    {α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, (snd T A ^ m).left] ![b, -1])} (hα : α.IsGen)
    {α' : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, (snd T A ^ n).left] ![a, -1])} (hα' : α'.IsGen)
    {s : LB.Sec (LPow A L b T)} {s' : LB.Sec (LPow A L a T)}
    (hs : IsTwistPull A L (mulT A T m) (snd T A ^ m) (lift_snd _ _) b 1 α th s)
    (hs' : IsTwistPull A L (mulT A T n) (snd T A ^ n) (lift_snd _ _) a 1 α' th' s')
    {τ₀ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => (1 : T ⟶ A).left) (fun _ => a))} (hτ₀ : τ₀.IsGen)
    {Z h : T ⟶ A} (hh : Z ^ r = h) {UZ : ThetaGrp A L a T} (hZ : SymLift A L a q' Z UZ)
    {τ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => h.left) (fun _ => b))} (hτ : τ.IsGen) :
    ∃ u : Γ(T.left, ⊤)ˣ, ∀ (Y : T ⟶ A) (U : ThetaGrp A L b T) (t : LB.Sec (LPow A L b T)) (W : ThetaGrp A L a T)
      (t' : LB.Sec (LPow A L a T)) (w : Γ(T.left, ⊤)) (c : Γ(T.left, ⊤)ˣ), Y ^ q' = 1 →
      SymLift A L b q (Y ^ r) U → IsActOf A L b U s t → SymLift A L a q' (Y * Z) W → IsActOf A L a W s' t' →
      IsValueAt A L a t' 1 τ₀ w → WeilIs A L a Z Y c →
      IsValueAt A L b t h τ (ρ * u * (c ^ ((q' + 1) / 2) : Γ(T.left, ⊤)ˣ) * w) := by
  have := hA.comm
  subst hn hh
  obtain rfl := hZ.pt_eq
  have e₁ : mulT A T r ≫ snd T A = snd T A ^ r := lift_snd _ _
  have e₂ : mulT A T r ≫ snd T A ^ m = snd T A ^ (r * m) := by rw [MonObj.comp_pow, e₁, pow_mul]
  obtain ⟨β, hβ, vβ⟩ := exists_gen hL (φ' := ![(snd T A).left, (snd T A ^ r).left]) (ε' := ![a, -b])
    (fun U _ f => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← Over.comp_left, e₁, e₂]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module)
    (LB.mulGen L _ _ _ _ α' (LB.invGen L _ _ (LB.pullGen L _ _ α (mulT A T r).left)))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hα' (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hα _)))
  have vβ' : ∀ (z : T.left) (J), Good L z J → ∀ p : T ⟶ A, bval β (lift (𝟙 T) p).left z J =
      bval (b := 1) α' (lift (𝟙 T) p).left z J * (bval (b := 1) α (lift (𝟙 T) (p ^ r)).left z J)⁻¹ :=
    fun z J hJ p => by
      rw [← lift_mulT]
      exact (vβ _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg (_ * ·)
        ((val_inv _ _).trans (congrArg (·⁻¹) (val_pull hJ _ _ _)))))
  have e₃ : lift (𝟙 T) (1 : T ⟶ A) ≫ translPt A UZ.pt = UZ.pt := by
    rw [translPt, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp]
    exact _root_.mul_one UZ.pt
  obtain ⟨u, hu⟩ := SymLiftOdd.exists_const hL (𝟙 T.left) (𝟙 T.left) (Category.comp_id _)
    (fun v => ⟨v, rfl⟩)
    (fun U _ f => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_one, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, ← Over.comp_left, e₃, lift_snd, MonObj.comp_pow]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_one]
      module)
    (DVR.mulGen_isGen L _ _ _ _ τ₀ _ hτ₀ (DVR.invGen_isGen _ _ _ _ (DVR.mulGen_isGen L _ _ _ _ _ τ
      (DVR.mulGen_isGen L _ _ _ _ _ _
        (DVR.pullGen_isGen L ![(snd T A).left, (translPt A UZ.pt).left] ![a, -a] UZ.φ UZ.isGen
          (lift (𝟙 T) (1 : T ⟶ A)).left)
        (DVR.pullGen_isGen L _ _ β hβ (lift (𝟙 T) UZ.pt).left)) hτ)))
  refine ⟨u, fun Y U t W t' w c hY hU ht hW ht' hw hc => isValueAt_of_sv hL hτ fun z J hJ => ?_⟩
  obtain ⟨UY, hUY, vY⟩ := exists_symLift_mulPull hA hL hq hβ hY hU
  have a₁ := hu _ (𝟙 _) z J hJ
  have a₀ : val (LB.pullGen L ![(snd T A).left, (translPt A UZ.pt).left] ![a, -a] UZ.φ
      (lift (𝟙 T) (1 : T ⟶ A)).left) (𝟙 T.left) z J = tval UZ (lift (𝟙 T) (1 : T ⟶ A)).left z J :=
    (val_pull hJ _ _ _).trans (by rw [Category.id_comp]; rfl)
  rw [val_mul hJ, val_inv, val_mul hJ, val_mul hJ, val_pull hJ β, a₀, Category.id_comp, Category.id_comp] at a₁
  have a₂ := tval_mul hG hA hL ho hY hZ hUY hW hc (𝟙 T) hJ 1
  have a₃ := vY _ (𝟙 T) z J hJ UZ.pt
  have a₄ := vβ' z J hJ (Y * UZ.pt)
  have b₁ := sv_act hU.pt_eq ht (𝟙 T) hJ (UZ.pt ^ r)
  have b₂ := sv_mulPull hs (𝟙 T) hJ ((Y * UZ.pt) ^ r)
  have b₃ := sv_act hW.pt_eq ht' (𝟙 T) hJ 1
  have b₄ := sv_mulPull hs' (𝟙 T) hJ (Y * UZ.pt)
  have b₅ := sv_of_isValueAt hw (𝟙 T) hJ
  have b₆ : sv A th (lift (𝟙 T) ((Y * UZ.pt) ^ (r * m))).left z J =
      gs (𝟙 T.left) z ⊤ ρ * sv A th' (lift (𝟙 T) ((Y * UZ.pt) ^ (r * m))).left z J := by
    have := ThetaAct.sv_smul ρ (SecM.ofSec A th') (lift (𝟙 T) ((Y * UZ.pt) ^ (r * m))).left z hJ
    rw [← hρ, lift_fst_left] at this
    exact this
  rw [Category.id_comp, ← mul_pow, b₂, ← pow_mul, b₆] at b₁
  rw [Category.id_comp, _root_.mul_one, b₄] at b₃
  rw [Category.id_comp, b₃] at b₅
  rw [Category.id_comp, _root_.mul_one, a₃, Category.id_comp, a₄] at a₂
  have key : tval U (lift (𝟙 T) (UZ.pt ^ r)).left z J * bval (b := 1) α (lift (𝟙 T) ((Y * UZ.pt) ^ r)).left z J *
      val τ₀ (𝟙 T.left) z J = gm (𝟙 T.left) z ⊤ u * gm (𝟙 T.left) z ⊤ c ^ ((q' + 1) / 2) * val τ (𝟙 T.left) z J *
        (tval W (lift (𝟙 T) (1 : T ⟶ A)).left z J * bval (b := 1) α' (lift (𝟙 T) (Y * UZ.pt)).left z J) := by
    rw [← a₁]
    apply Additive.ofMul.injective
    replace a₂ := congrArg Additive.ofMul a₂
    simp only [ofMul_mul, ofMul_inv, tval, Over.id_left] at a₂ ⊢
    linear_combination (norm := abel) a₂
  replace key := congrArg Units.val key
  simp only [Units.val_mul] at key
  refine (Units.mul_left_inj (val τ₀ (𝟙 T.left) z J)).1 ?_
  rw [b₁, gs_mul _ _ ⊤ trivial, gs_mul _ _ ⊤ trivial, gs_mul _ _ ⊤ trivial, gs_unit _ _ ⊤ trivial,
    gs_unit _ _ ⊤ trivial, map_pow]
  simp only [Over.id_left] at b₅
  linear_combination (gs (𝟙 T.left) z ⊤ ρ * sv A th' (lift (𝟙 T) ((Y * UZ.pt) ^ (r * m))).left z J) * key +
    (gs (𝟙 T.left) z ⊤ ρ * (gm (𝟙 T.left) z ⊤ u).val * (gm (𝟙 T.left) z ⊤ c ^ ((q' + 1) / 2)).val *
      (val τ (𝟙 T.left) z J).val) * b₅
end GlobalTheory.ThetaCoord
