-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilObj.tors_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:56.938285+00:00
-- url     : https://prove2.me/submissions/0a703c90-f351-42e7-b122-d26d741b4034

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj
namespace GlobalTheory.CompanionTheory.Ar.WeilObj
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Q : Type)
    [Group Q] (n : ℕ), 0 < n → ∀ ev : D.La → Q, (∀ a c, ev (a + c) = ev a * ev c) → (∀ a, ev (n • a) = 1) →
    (∀ x : Q, x ^ n = 1 → ∃ a, ev a = x) → Finite {x : Q // x ^ n = 1} := by
  intro E _ _ _ H D Q _ n hn ev hadd hker hon
  haveI : Module.Finite (𝓞 E) D.La := D.fin
  haveI : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  let φ : D.La →+ Additive Q :=
    { toFun := fun a => Additive.ofMul (ev a)
      map_zero' := by
        have h := hadd 0 0
        rw [add_zero] at h
        show Additive.ofMul (ev 0) = Additive.ofMul 1
        congr 1
        exact (mul_eq_left.1 h.symm)
      map_add' := fun a c => by rw [hadd]; rfl }
  let N : AddSubgroup D.La := (nsmulAddMonoidHom (α := D.La) n).range
  have hN : N ≤ φ.ker := by
    rintro _ ⟨a, rfl⟩
    show Additive.ofMul (ev (n • a)) = 0
    rw [hker]; rfl
  let ψ : D.La ⧸ N →+ Additive Q := QuotientAddGroup.lift N φ hN
  haveI : AddGroup.FG (D.La ⧸ N) := by
    haveI : Module.Finite ℤ (D.La ⧸ N.toIntSubmodule) := inferInstance
    exact (Module.Finite.iff_addGroup_fg).1 this
  have htor : AddMonoid.IsTorsion (D.La ⧸ N) := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨a, rfl⟩
  haveI : Finite (D.La ⧸ N) := AddCommGroup.finite_of_fg_torsion _ htor
  refine Finite.of_surjective (fun q : D.La ⧸ N => (⟨Additive.toMul (ψ q), ?_⟩ : {x : Q // x ^ n = 1})) ?_
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    show ev a ^ n = 1
    have : ∀ m : ℕ, ev (m • a) = ev a ^ m := by
      intro m
      induction m with
      | zero => rw [zero_smul, pow_zero]; exact Additive.ofMul.injective (φ.map_zero)
      | succ m ih => rw [succ_nsmul, hadd, ih, pow_succ]
    rw [← this, hker]
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := hon x hx
    exact ⟨(a : D.La ⧸ N), rfl⟩
end GlobalTheory.CompanionTheory.Ar.WeilObj
