-- Prove2me | solution 1 for GlobalTheory.kTriv_of_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:08:33.980805+00:00
-- url     : https://prove2.me/submissions/0fd39b31-c0ef-4b76-bb13-702019b1549e

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_08.hex_53.Thm_GlobalTheory_DescendedPrincipal_exists_theta_one
import Theorems.hex_e8.hex_b3.Thm_GlobalTheory_DescendedPrincipal_weilIs_one_right
import Theorems.hex_8d.hex_9b.Thm_GlobalTheory_DescendedPrincipal_exists_theta_of_translDiff
import Theorems.hex_37.hex_6e.Thm_GlobalTheory_DescendedPrincipal_pow_eq_one_of_weilIs
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_DescendedPrincipal_weilIs_of_ker
import Theorems.hex_e0.hex_ed.Thm_GlobalTheory_DescendedPrincipal_comp_eq_one_of_orthogonal
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_05.hex_d4.Thm_GlobalTheory_exists_local_rational_torsion
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open DescendedPrincipal
namespace GlobalTheory
theorem _root_.solution : Out.Laws → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (P : Out.PolAV (Sp k)) (n : ℕ) (B : Over (Sp k)) [GrpObj B] (ψ : P.A ⟶ B) (M : LB B.left), 0 < n → IsAbelianScheme B → M.IsLB → IsMonHom ψ → IsFinite ψ.left → Etale ψ.left → Surjective ψ.left → Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ P.A // x ≫ ψ = 1} = n ^ P.g → LBIso (abelian₂ P.A (lbPow P.L n)) (abelian₂ P.A (M.pull ψ.left)) → Out.KTriv B M := by
  intro hL k _ _ _ P n B _ ψ M hn hB hM hψ _ _ _ hc hw R _ t y hy
  have hG := hL.globalFns
  have h₀ : WeilIs B M 1 y 1 1 := weilIs_one_right hG hB hM fun p => by
    obtain ⟨V, hV, c, hc⟩ := hy p
    exact ⟨V, hV, exists_theta_of_translDiff hM y V c hc⟩
  let T : Over (Sp k) := Over.mk (pullback.snd ψ.left y.left ≫ t)
  let π : T ⟶ Over.mk t := Over.homMk (pullback.snd ψ.left y.left) rfl
  let x : T ⟶ P.A := Over.homMk (pullback.fst ψ.left y.left) (by
    show pullback.fst ψ.left y.left ≫ P.A.hom = pullback.snd ψ.left y.left ≫ t
    rw [← Over.w ψ, pullback.condition_assoc]
    exact congrArg (_ ≫ ·) (Over.w y))
  have hxy : x ≫ ψ = π ≫ y := Over.OverMorphism.ext pullback.condition
  have h₁ : WeilIs B M 1 (x ≫ ψ) 1 1 := by
    have := CommPairing.weilIs_pull hG hB hM π h₀
    rwa [MonObj.comp_one, map_one, ← hxy] at this
  have hx : x ^ n = 1 := pow_eq_one_of_weilIs hL.kerPow P hn (weilIs_of_ker hG hM hw h₁ (MonObj.one_comp ψ))
  have : Etale (mulA P.A n).left := (hL.mulN _ P n hn).2.2.2.1 (by
    simpa using (Ne.isUnit (Nat.cast_ne_zero.2 hn.ne' : (n : k) ≠ 0)).map
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  have hz : x ≫ ψ = 1 := by
    refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall _ _ fun p => ?_)
    obtain ⟨W, c, _, ⟨w, hp⟩, x₀, hx₀, e⟩ := exists_local_rational_torsion P.A n x hx p
    have h₂ : WeilIs B M 1 ((toUnit W ≫ x₀) ≫ ψ) 1 1 := by
      have := CommPairing.weilIs_pull hG hB hM c h₁
      rwa [MonObj.comp_one, map_one, ← Category.assoc, e] at this
    have h₃ : x₀ ≫ ψ = 1 := comp_eq_one_of_orthogonal hL hn hB hM hc hw hx₀ fun d hd => by
      have h₄ := weilIs_of_ker hG hM hw h₂ (c := toUnit W ≫ d) (by rw [Category.assoc, hd, MonObj.comp_one])
      have hd' : d ^ n = 1 := pow_eq_one_of_weilIs hL.kerPow P hn (weilIs_of_ker hG hM hw (c := 1) (by
        rw [hd]
        exact weilIs_one_right hG hB hM fun p => ⟨⊤, trivial, (exists_theta_one hM _).imp fun θ e =>
          e.1.trans (MonObj.comp_one _).symm⟩) (MonObj.one_comp ψ))
      obtain ⟨ζ, hζ, -⟩ := (hL.weil _ P n _).1 x₀ d hx₀ hd'
      have h₅ := CommutatorPairing.weilIs_unique hG P.isAb P.isLB
        (CommPairing.weilIs_pull hG P.isAb P.isLB (toUnit W) hζ) h₄
      have : Nonempty (⊤ : W.left.Opens) := ⟨⟨w, trivial⟩⟩
      have hinj : Function.Injective (toUnit W).left.appTop.hom := by
        have : Function.Injective ((toUnit W).left.appTop.hom ∘ (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) :=
          RingHom.injective ((toUnit W).left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
        exact this.of_comp_right (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
      obtain rfl : ζ = 1 := Units.map_injective (f := (toUnit W).left.appTop.hom.toMonoidHom) hinj
        (h₅.trans (map_one _).symm)
      exact hζ
    have h₆ : c ≫ x ≫ ψ = c ≫ 1 := by
      rw [← Category.assoc, e, Category.assoc, h₃, MonObj.comp_one, MonObj.comp_one]
    refine ⟨c.left.opensRange, ⟨w, hp⟩, ?_⟩
    rw [← cancel_epi c.left.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
      Scheme.Hom.isoOpensRange_hom_ι_assoc]
    exact congrArg (fun q => q.left) h₆
  have : Epi (pullback.snd ψ.left y.left) := Flat.epi_of_flat_of_surjective _
  have h₇ : π ≫ y = π ≫ 1 := by rw [← hxy, hz, MonObj.comp_one]
  exact Over.OverMorphism.ext ((cancel_epi (pullback.snd ψ.left y.left)).1 (congrArg (fun q => q.left) h₇))
end GlobalTheory
