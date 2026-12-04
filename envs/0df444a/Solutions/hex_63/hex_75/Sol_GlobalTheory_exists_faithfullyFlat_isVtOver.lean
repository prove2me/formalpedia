-- Prove2me | solution 1 for GlobalTheory.exists_faithfullyFlat_isVtOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:08:25.474521+00:00
-- url     : https://prove2.me/submissions/d1bdac00-2054-422f-8500-42f2b11222c3

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_59.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsPowMulCoprimeLe
import Definitions.hex_c3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHomStatement
import Definitions.hex_c3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatRootsStatement
import Definitions.hex_96.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObjectStatement
import Definitions.hex_e0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatCoverLevelSections
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_0f.hex_01.Thm_GlobalTheory_T_exists_faithfullyFlat_nthRoots_of_torsion
import Theorems.hex_18.hex_85.Thm_GlobalTheory_T_exists_framedPoint_baseChange_algHom
import Theorems.hex_07.hex_5b.Thm_GlobalTheory_T_exists_translation_sections_universal_object
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_a5.hex_32.Thm_GlobalTheory_exists_root_killedBy_pow
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_moduli_univ_eta_killed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (n : ℕ) (x : Fin n → Dw.La), ∃ (S' : Type) (_ : CommRing S') (_ : Algebra c.F S') (φ : S →ₐ[c.F] S') (y' : FrPt Xo c S') (F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo y'.x))), φ.toRingHom.FaithfullyFlat ∧ FrMap φ y y' ∧ ∀ b, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) y'.s (levPt Xo y'.x (x b)) (F b) := by
  intro hL E _ _ _ H Dw l Xo c S _ _ y n x
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have hpow : ∀ {R : Type} [CommRing R] (x0 : Sp R ⟶ Xo.X) (a : Dw.La), levPt Xo x0 a ^ l.M = 1 := by
    intro R _ x0 a
    rw [levPt, ← MonObj.comp_pow, (moduli_univ_eta_killed hL E H Dw l Xo a).2.2, MonObj.comp_one]
  have hkill : ∀ {R : Type} [CommRing R] (x0 : Sp R ⟶ Xo.X) (a : Dw.La),
      KilledBy Xo l.Mb (levPt Xo x0 a) := by
    intro R _ x0 a b hb
    rw [levPt, Category.assoc, (moduli_univ_eta_killed hL E H Dw l Xo a).1 b hb, MonObj.comp_one]
  obtain ⟨B, _, φ, w, hφ, hw⟩ := GlobalTheory.T.exists_faithfullyFlat_nthRoots_of_torsion hL E H Dw l Xo S y.x l.M l.M hM hM (Fin n)
    (fun b => levPt Xo y.x (x b)) (fun b => hpow _ _)
  letI : Algebra c.F B := (φ.comp (algebraMap c.F S)).toAlgebra
  let ψ : S →ₐ[c.F] B := { φ with commutes' := fun _ => rfl }
  obtain ⟨y', hy'⟩ := GlobalTheory.T.exists_framedPoint_baseChange_algHom hL E H Dw l Xo c S B ψ y
  have hx : spMap φ ≫ y.x = y'.x := hy'.1.symm
  have hroot : ∀ (x0 : Sp B ⟶ Xo.X), spMap φ ≫ y.x = x0 → ∀ b, ∃ v : ptO Xo x0 ⟶ Xo.univ.t.G,
      v ^ l.M = levPt Xo x0 (x b) := by
    rintro _ rfl b
    refine ⟨w b, ?_⟩
    let g : ptO Xo (spMap φ ≫ y.x) ⟶ ptO Xo y.x := Over.homMk (spMap φ) rfl
    have hg : levPt Xo (spMap φ ≫ y.x) (x b) = g ≫ levPt Xo y.x (x b) := by
      rw [levPt, levPt, ← Category.assoc, comp_toUnit]
    rw [hg]
    exact Over.OverMorphism.ext (hw b)
  have hF : ∀ b, ∃ F, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) y'.s
      (levPt Xo y'.x (x b)) F := by
    intro b
    obtain ⟨v, hv⟩ := hroot _ hx b
    obtain ⟨t', ht', hk⟩ := (exists_root_killedBy_pow E H Dw l Xo _ _ v l.M hM (hkill _ _) hv).2 rfl
    refine (GlobalTheory.T.exists_translation_sections_universal_object hL E H Dw l Xo l.M l.odd (ptO Xo y'.x) y'.s).1 _ _ t' ht' ?_ hk
    rw [pow_two, pow_mul, ht', hpow]
  choose F hF using hF
  exact ⟨B, inferInstance, inferInstance, ψ, y', F, hφ, hy', hF⟩
end GlobalTheory
