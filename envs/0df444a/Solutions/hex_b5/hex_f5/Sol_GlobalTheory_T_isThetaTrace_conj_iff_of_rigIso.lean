-- Prove2me | solution 1 for GlobalTheory.T.isThetaTrace_conj_iff_of_rigIso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:13.3717+00:00
-- url     : https://prove2.me/submissions/e8509f47-9486-44ac-88f8-3216dd858fb4

import Mathlib
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_71.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIffStatement
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_43.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaPt
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_HeckeFrCompare_conj_apply
import Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
import Theorems.hex_78.hex_b0.Thm_GlobalTheory_HeckeFrCompare_over_iff
import Theorems.hex_ed.hex_65.Thm_GlobalTheory_ThetaTrace_IsMulPull_unique
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_ThetaTrace_IsRigIso_val_unique
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_ThetaTrace_act_val
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ThetaTrace_exists_isActOf
import Theorems.hex_7e.hex_fd.Thm_GlobalTheory_ThetaTrace_exists_isCarried
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_ThetaTrace_exists_isDescLift
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaTrace_exists_isMulPull
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_ThetaTrace_val_rigT
import Theorems.hex_ce.hex_f2.Thm_GlobalTheory_ThetaTraceBC_gs_appLE
import Theorems.hex_d9.hex_17.Thm_GlobalTheory_ThetaTraceBC_isMulPull_pull
import Theorems.hex_32.hex_da.Thm_GlobalTheory_ThetaTraceBC_isPullback_whisk
import Theorems.hex_2d.hex_84.Thm_GlobalTheory_ThetaTraceBC_origin_whisk
import Theorems.hex_68.hex_ad.Thm_GlobalTheory_ThetaTraceBC_pow_eq_one_of_mem
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_ThetaTraceBC_snd_comm
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_ThetaTraceBC_sum_of_sv_flat
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_ThetaTraceBC_sv_of_pullRel
import Theorems.hex_0e.hex_de.Thm_GlobalTheory_ThetaTraceBC_transl_whisk_left
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_1c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_pull
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_98.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of_pull
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
theorem conj_comp_eq_mulT {K : Type} [CommRing K] {x x' : Sp K ⟶ Xo.X} {f : Fib Xo x ⟶ Fib Xo x'}
    {f' : Fib Xo x' ⟶ Fib Xo x} {n : ℕ} (h : f ≫ f' = 𝟙 _ ^ n) :
    conj x x' f.left ≫ conj x' x f'.left = (mulT Xo.univ.t.G (Over.mk x) n).left := by
  have e : (Over.pullback x).map (𝟙 Xo.univ.t.G ^ n) = 𝟙 (Fib Xo x) ^ n := by
    have := map_pow (Over.pullback x).homMonoidHom (𝟙 Xo.univ.t.G) n
    rw [← (Over.pullback x).map_id]
    exact this
  have e₁ : conj x x (f ≫ f').left = conj x x' f.left ≫ conj x' x f'.left := by
    simp only [conj_apply, Category.assoc, Iso.inv_hom_id_assoc]
    rw [Over.comp_left]
    simp only [Category.assoc]
  rw [← e₁, h, ← e, mulT, ← Category.comp_id (snd (Over.mk x) Xo.univ.t.G), ← MonObj.comp_pow]
  refine gx_ext ?_ ?_
  · rw [lift_l_fst]
    exact (over_iff _).2 (pullback.lift_snd _ _ _)
  · rw [lift_l_snd, conj_apply, Category.assoc, Category.assoc, swap_inv_snd, Over.comp_left, ← swap_hom_fst,
      Category.assoc]
    exact congrArg _ (pullback.lift_fst _ _ _)
end GlobalTheory.ThetaTraceBC
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
section General
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}
theorem isRigIso_pull {k : ℤ} (hσ : (σ'.left : Y' ⟶ Y) = σ.left) (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left) {β : LB.Gen (isoLB A L Ψ k)}
    (hβ : IsRigIso A L Ψ k β) : ∃ β', IsRigIso A L Ψ' k β' ∧ ∀ {Z : Scheme.{0}} (r : Z ⟶ (Over.mk w ⊗ A).left) (z : Z)
      {J}, Good L.L z J → val β' r z J = val β (r ≫ (σ ▷ A).left) z J := by
  have e : ∀ i, isoφ A Ψ' i = (σ ▷ A).left ≫ isoφ A Ψ i := by
    intro i; fin_cases i
    · exact (by rw [← Over.comp_left, whiskerRight_snd] :
        (snd (Over.mk w) A).left = (σ ▷ A).left ≫ (snd (Over.mk x) A).left)
    · exact snd_comm hΨ
  obtain ⟨β', g, H⟩ := exists_gen_pull (L := L.L) _ ![k, -1] β (σ ▷ A).left _ e
  refine ⟨β', ⟨⟨h0, ?_⟩, g hβ.2.1, corr_of_val L.isLB fun z J hJ => ?_⟩, fun r z J hJ => val_of_pull e H r z hJ⟩
  · refine (isPullback_whisk σ').hom_ext ?_ ?_
    · rw [Category.assoc, hΨ, ← Category.assoc, origin_whisk, Category.assoc, hβ.1.2, origin_whisk, hσ]
    · rw [Category.assoc, h0, ptSecT, ptSecT, lift_l_fst, lift_l_fst]; rfl
  · have a := val_corr hJ hβ.2.2 (σ.left : Y' ⟶ Y)
    rw [val_pull hJ, val_mul hJ] at a
    refine (val_pull hJ _ _ _).trans ((val_of_pull e H _ z hJ).trans ?_)
    refine (congrArg (fun q => val β q z J) ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
      (origin_whisk σ)))).trans (a.trans (Eq.trans ?_ (val_mul hJ _ _ _).symm))
    have w₁ : (σ.left : Y' ⟶ Y) ≫ x = 𝟙 Y' ≫ w := (Over.w σ).trans (Category.id_comp _).symm
    have w₂ : (σ.left : Y' ⟶ Y) ≫ x' = 𝟙 Y' ≫ w' := hσ ▸ (Over.w σ').trans (Category.id_comp _).symm
    refine congrArg₂ (· * ·) ((val_rigT (Over.mk x) _ _ z hJ).trans (Eq.trans ?_ (val_rigT (Over.mk w) _ _ z hJ).symm))
      ((val_rigT (Over.mk x') _ _ z hJ).trans (Eq.trans ?_ (val_rigT (Over.mk w') _ _ z hJ).symm))
    · exact congrArg (fun q => val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig q z J ^ k) w₁
    · exact congrArg (fun q => val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig q z J ^ (-1 : ℤ)) w₂
end General
end GlobalTheory.ThetaTraceBC
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
section General
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}
theorem mem_transKer_pull [Epi (σ ▷ A).left] (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left) (c : Over.mk x ⟶ A) :
    σ ≫ c ∈ transKer A Ψ' ↔ c ∈ transKer A Ψ := by
  rw [mem_transKer, mem_transKer, ← cancel_epi (σ ▷ A).left, ← Category.assoc, ← transl_whisk_left, Category.assoc,
    ← hΨ]
  refine ⟨fun h => by rw [← Category.assoc, h], fun h => (isPullback_whisk σ').hom_ext ?_ ?_⟩
  · rw [Category.assoc, h]
  · rw [Category.assoc, h0, translT, lift_l_fst]
end General
end GlobalTheory.ThetaTraceBC
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
theorem reps_iff {G G' : Type} [Group G] [Group G'] (u : G →* G') (hu : Function.Injective u) {C : Subgroup G}
    {C' : Subgroup G'} (h₁ : ∀ c, u c ∈ C' ↔ c ∈ C) (h₂ : ∀ c' ∈ C', ∃ c, u c = c') (p : ℕ) {n : ℕ} (r : Fin n → G) :
    IsRepsModTors C' p (fun i => u (r i)) ↔ IsRepsModTors C p r := by
  have e : ∀ a b : G, (u a * (u b)⁻¹) ^ p = 1 ↔ (a * b⁻¹) ^ p = 1 := fun a b => by
    rw [← map_inv, ← map_mul, ← map_pow, map_eq_one_iff u hu]
  refine and_congr (forall_congr' fun i => h₁ _) ⟨fun h c hc => ?_, fun h c' hc' => ?_⟩
  · simpa only [e] using h (u c) ((h₁ c).2 hc)
  · obtain ⟨c, rfl⟩ := h₂ c' hc'
    simpa only [e] using h c ((h₁ c).1 hc')
end GlobalTheory.ThetaTraceBC
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
section General
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}
theorem isThetaTrace_iff_pull (hG : GlobalFnsSt) (hA : IsAbelianScheme A) [Flat σ.left] [Surjective σ.left]
    (hσ : (σ'.left : Y' ⟶ Y) = σ.left) (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left)
    (hrat : ∀ c' ∈ transKer A Ψ', ∃ c : Over.mk x ⟶ A, σ ≫ c = c') {p : ℕ}
    {s : LB.Sec (LPow A L.L 1 (Over.mk x))} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
    {u : LB.Sec (LPow A L.L 1 (Over.mk w))} {u' : LB.Sec (LPow A L.L 1 (Over.mk w'))}
    (hu : PullRel L.L 1 (σ ▷ A) s u) (hu' : PullRel L.L 1 (σ' ▷ A) s' u')
    (hβ : ∃ β, IsRigIso A L Ψ ((p : ℤ) ^ 2) β) (hs : ∃ s₁, IsMulPull A L p s s₁) :
    IsThetaTrace A L Ψ p s s' ↔ IsThetaTrace A L Ψ' p u u' := by
  have : Flat (σ ▷ A).left := MorphismProperty.of_isPullback (P := @Flat) (isPullback_whisk σ).flip inferInstance
  have : Surjective (σ ▷ A).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_whisk σ).flip inferInstance
  have := Flat.epi_of_flat_of_surjective (σ ▷ A).left
  have := Flat.epi_of_flat_of_surjective σ.left
  have hinj : Function.Injective (precomp (A := A) σ) := fun a b e =>
    Over.OverMorphism.ext ((cancel_epi σ.left).1 (congrArg (·.left) e))
  have hr := fun {n : ℕ} (r : Fin n → (Over.mk x ⟶ A)) =>
    reps_iff (precomp σ) hinj (mem_transKer_pull hΨ h0) hrat p r
  constructor
  · intro h
    obtain ⟨β, s₁, n, c, hβ, hs, hc, hv⟩ := isThetaTrace_iff.1 h
    obtain ⟨β', hβ', vβ⟩ := isRigIso_pull hσ hΨ h0 hβ
    obtain ⟨u₁, hu₁, v₁⟩ := isMulPull_pull σ hu hs
    refine isThetaTrace_iff.2 ⟨β', u₁, n, fun i => σ ≫ c i, hβ', hu₁, (hr c).2 hc, fun Z r z J hJ => ?_⟩
    rw [sv_of_pullRel hu' _ z hJ, Category.assoc, hΨ, ← Category.assoc, hv _ _ z J hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vβ _ z hJ, sv_of_pullRel v₁ _ z hJ, Category.assoc, Category.assoc, transl_whisk_left]
  · intro h
    obtain ⟨β'', u₂, n, c', hβ'', hu₂, hc', hv⟩ := isThetaTrace_iff.1 h
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨s₁, hs⟩ := hs
    obtain ⟨β', hβ', vβ⟩ := isRigIso_pull hσ hΨ h0 hβ
    obtain ⟨u₁, hu₁, v₁⟩ := isMulPull_pull σ hu hs
    obtain rfl := hu₂.unique hG hA hu₁
    choose c hc using fun i => hrat _ (hc'.1 i)
    obtain rfl : c' = fun i => σ ≫ c i := funext fun i => (hc i).symm
    have hc := (hr c).1 hc'
    obtain ⟨t, ht⟩ := exists_isCarried hβ.2.1 s'
    choose U hcU hU using fun i => exists_isDescLift hβ.2.1 (hc.1 i)
    choose F hF using fun i => exists_isActOf (U i) s₁
    obtain rfl : c = fun i => (U i).pt := funext fun i => (hcU i).symm
    refine ⟨β, s₁, t, n, U, F, hβ, hs, ht, hc, hU, hF, sum_of_sv_flat (σ ▷ A).left fun z J hJ => ?_⟩
    have e := hv _ (𝟙 _) z J hJ
    rw [sv_of_pullRel hu' _ z hJ, Category.id_comp, hΨ] at e
    rw [ht.val _ z hJ, e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_val (hF i) _ z hJ, (hU i).val _ z hJ, Units.val_mul, hβ''.val_unique hG hA hβ' _ z hJ, vβ _ z hJ,
      sv_of_pullRel v₁ _ z hJ, Category.id_comp, transl_whisk_left]
    ring
end General
end GlobalTheory.ThetaTraceBC
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {c : Coeff l} {K L : Type} [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] {φ : K →ₐ[c.F] L}
theorem pullRel_of_frMap {y : FrPt Xo c K} {y' : FrPt Xo c L} (h : FrMap φ y y') :
    PullRel Xo.univ.t.PP.L 1 (ptMap h ▷ Xo.univ.t.G) y.s y'.s := by
  obtain ⟨pm, h₁, h₂, h₃⟩ := h.2.2
  obtain rfl : pm = (ptMap h ▷ Xo.univ.t.G).left := gx_ext
    (by rw [h₂, ← Over.comp_left, whiskerRight_fst]; rfl) (by rw [h₁, ← Over.comp_left, whiskerRight_snd])
  intro Z r z j hz
  have le := chart_le_res Xo.univ.t.G Xo.univ.t.PP.L (ptMap h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) 1 j
  exact (congrArg (gs r z _) (h₃ j le).symm).trans (gs_appLE r _ z le hz _)
end GlobalTheory.ThetaTraceBC
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.ThetaTraceBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {c : Coeff l} {K L : Type} [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] {φ : K →ₐ[c.F] L}
theorem isThetaTrace_baseChange_iff : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K L : Type) [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] (φ : K →ₐ[c.F] L) (y z : FrPt Xo c K) (y' z' : FrPt Xo c L) (f : Fib Xo y.x ⟶ Fib Xo z.x) (f' : Fib Xo z.x ⟶ Fib Xo y.x) (g : Fib Xo y'.x ⟶ Fib Xo z'.x) (p : ℕ), 0 < p → FrMap φ y y' → FrMap φ z z' → IsPair (p ^ 2) f f' → IsBC φ.toRingHom f g → AllRat Xo y.x (p ^ 2) → (∃ β, IsRigIso Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x f.left) ((p : ℤ) ^ 2) β) → (IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x f.left) p y.s z.s ↔ IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y'.x z'.x g.left) p y'.s z'.s) := by
  intro E _ _ _ H Dw l Xo c K L _ _ _ _ φ y z y' z' f f' g p _ hy hz hf hbc hrat hβ
  have : Flat (ptMap hy).left := by
    show Flat (spMap φ.toRingHom)
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField K) _
  have : Surjective (ptMap hy).left := ⟨fun q => ⟨(⊥ : PrimeSpectrum L), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have hΨ : conj y'.x z'.x g.left ≫ (ptMap hz ▷ Xo.univ.t.G).left =
      (ptMap hy ▷ Xo.univ.t.G).left ≫ conj y.x z.x f.left := by
    have a : ∀ {v : FrPt Xo c K} {v' : FrPt Xo c L} (h : FrMap φ v v'),
        ((swap v'.x).inv ≫ (ptMap h ▷ Xo.univ.t.G).left ≫ (swap v.x).hom) ≫ pullback.fst _ _ = pullback.fst _ _ :=
      fun h => by
        rw [Category.assoc, Category.assoc, swap_hom_fst, ← Over.comp_left, whiskerRight_snd, swap_inv_snd]
    have b : ∀ {v : FrPt Xo c K} {v' : FrPt Xo c L} (h : FrMap φ v v'),
        ((swap v'.x).inv ≫ (ptMap h ▷ Xo.univ.t.G).left ≫ (swap v.x).hom) ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ spMap φ.toRingHom := fun h => by
      rw [Category.assoc, Category.assoc, swap_hom_snd, ← Over.comp_left, whiskerRight_fst, Over.comp_left,
        swap_inv_fst_assoc]
      rfl
    have e := hbc.2.2 _ _ (a hy) (b hy) (a hz) (b hz)
    rw [conj_apply, conj_apply, ← cancel_mono (swap z.x).hom, ← cancel_epi (swap y'.x).inv]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using e
  refine isThetaTrace_iff_pull (A := Xo.univ.t.G) (L := Xo.univ.t.PP) abelianSchemeLaws_all.1.globalFns (UnivPol.pol Xo).isAb (σ := ptMap hy)
    (σ' := ptMap hz) rfl hΨ ((over_iff _).2 (Over.w g)) (fun c' hc' => ?_) (pullRel_of_frMap hy) (pullRel_of_frMap hz) hβ
    (exists_isMulPull p y.s)
  have hp := pow_eq_one_of_mem hΨ (conj_comp_eq_mulT hf.2.2.1) hc'
  let k : (Over.mk (spMap φ.toRingHom ≫ y.x) : Over Xo.X) ⟶ Over.mk y'.x := Over.homMk (𝟙 _) ((Category.id_comp _).trans hy.1)
  obtain ⟨a, ha⟩ := hrat L φ.toRingHom (k ≫ c') (by rw [← MonObj.comp_pow, hp, MonObj.comp_one])
  exact ⟨a, Over.OverMorphism.ext (ha.symm.trans (Category.id_comp _))⟩
end GlobalTheory.ThetaTraceBC
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K L : Type) [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] (φ : K →ₐ[c.F] L) (y z : FrPt Xo c K) (y' z' : FrPt Xo c L) (f : Fib Xo y.x ⟶ Fib Xo z.x) (f' : Fib Xo z.x ⟶ Fib Xo y.x) (g : Fib Xo y'.x ⟶ Fib Xo z'.x) (p : ℕ), 0 < p → FrMap φ y y' → FrMap φ z z' → IsPair (p ^ 2) f f' → IsBC φ.toRingHom f g → AllRat Xo y.x (p ^ 2) → (∃ β, IsRigIso Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x f.left) ((p : ℤ) ^ 2) β) → (IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x f.left) p y.s z.s ↔ IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y'.x z'.x g.left) p y'.s z'.s) := by
  first | exact @GlobalTheory.ThetaTraceBC.isThetaTrace_baseChange_iff | exact GlobalTheory.ThetaTraceBC.isThetaTrace_baseChange_iff | (intros; apply GlobalTheory.ThetaTraceBC.isThetaTrace_baseChange_iff <;> assumption)
