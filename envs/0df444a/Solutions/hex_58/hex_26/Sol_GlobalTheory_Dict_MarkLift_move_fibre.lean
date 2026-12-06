-- Prove2me | solution 1 for GlobalTheory.Dict.MarkLift.move_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:17.996114+00:00
-- url     : https://prove2.me/submissions/f50b30d0-5871-4a99-a215-d00adee36a33

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_LevelFibre_sab_cast
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_LevelFibre_sec_w
import Theorems.hex_02.hex_ec.Thm_GlobalTheory_OverMove_exists_fib
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_OverMove_exists_objMap
import Theorems.hex_ad.hex_31.Thm_GlobalTheory_OverMove_pow_left_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ad.hex_e7.Thm_GlobalTheory_obj_isAbelianScheme_dim_rigidified_sym
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_b4.hex_ef.Thm_GlobalTheory_sabMap_eq_of_level_eq
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli D l} {Xo₂ : Moduli D l₂}
open OverMove
theorem solution {r : Xo₂.X ⟶ Xo.X} {m : SABMap Xo₂.univ.t Xo.univ.t r} (hm : Lev m) {ρ : Xo₂.X ⟶ Xo₂.X}
    {ν : SABMap Xo₂.univ.t Xo₂.univ.t ρ} {f : D.La →ₗ[𝓞 E] D.La} (hν : IsLevMove ρ ν f LinearMap.id)
    (hf : ∀ a, f a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) {x : Sp ℂ ⟶ Xo₂.X} {z : Sp ℂ ⟶ Xo.X} (hz : x ≫ r = z)
    (hs : ((x ≫ ρ) ≫ r) ≫ Xo.s = z ≫ Xo.s) :
    (x ≫ ρ) ≫ r = z ∧
      ∀ a, ((x ≫ ρ) ≫ (Xo₂.univ.eta a).left) ≫ m.φ = (x ≫ (Xo₂.univ.eta (f a)).left) ≫ m.φ := by
  obtain ⟨o, ⟨p⟩⟩ := obj_pull E H D l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ Xo.s (z ≫ Xo.s) z rfl rfl
    (by rw [LevelFibre.spMap_id', Category.comp_id]) Xo.univ
  obtain ⟨n, hn, F⟩ := exists_fib p hm hz
  obtain ⟨n₂, hn₂⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν n
  have hn₂' : n₂.φ = n.φ ≫ ν.φ := hn₂
  have hfix : ∀ a, (Xo₂.univ.eta (f a) ^ (l₂.M / l.M)).left = (Xo₂.univ.eta a ^ (l₂.M / l.M)).left := fun a => by
    apply m.cart.1.hom_ext
    · refine (hm.1 _).trans (Eq.trans ?_ (hm.1 _).symm)
      rw [← sub_add_cancel (f a) a, Xo.univ.eta_add, Xo.univ.eta_ker _ (hf a), _root_.one_mul]
    · rw [LevelFibre.sec_w, LevelFibre.sec_w]
  have F₂ : Fib o n₂ := ⟨fun a => by
      rw [hn₂', ← Category.assoc, F.1, ← hfix, Category.assoc x, pow_left_comp ν (hν.2.1 a), hfix, Category.assoc],
    fun a => by
      rw [hn₂', ← Category.assoc, F.2, Category.assoc x, pow_left_comp ν (σ := Xo₂.univ.etaA a) (hν.2.2 a), Category.assoc]⟩
  obtain ⟨q, hq⟩ := exists_objMap F₂ hm
  have e : (x ≫ ρ) ≫ r = z := (Xo.rep (Sp ℂ) (z ≫ Xo.s) inferInstance o).unique ⟨hs, ⟨q⟩⟩ ⟨rfl, ⟨p⟩⟩
  refine ⟨e, fun a => ?_⟩
  obtain ⟨q', hq'⟩ := LevelFibre.sab_cast e q.toSABMap
  have e₂ : q'.φ = p.toSABMap.φ := sabMap_eq_of_level_eq firstFiveLaws.1 obj_isAbelianScheme_dim_rigidified_sym E H D l
    _ _ _ _ _ _ _ _ Xo.univ o _ (Or.inl inferInstance) q' p.toSABMap fun a =>
      ⟨_, by rw [hq']; exact (q.eta a).trans (by rw [e]), p.eta a⟩
  rw [hq', hq, hn₂', ← hn] at e₂
  obtain ⟨s, hs⟩ : ∃ s : Sp ℂ ⟶ o.t.G.left, s ≫ n.φ = x ≫ (Xo₂.univ.eta (f a)).left :=
    ⟨_, n.cart.1.lift_fst _ (𝟙 _) (by rw [Category.assoc, LevelFibre.sec_w]; simp)⟩
  rw [Category.assoc x ρ, ← hν.2.1, ← Category.assoc x, ← hs, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc n.φ, e₂]
