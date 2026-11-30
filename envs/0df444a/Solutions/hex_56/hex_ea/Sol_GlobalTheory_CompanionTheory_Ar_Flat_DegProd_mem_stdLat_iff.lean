-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegProd.mem_stdLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:45.470213+00:00
-- url     : https://prove2.me/submissions/02168a5c-c64a-4d74-8995-fadadc7e2cd2

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
import Theorems.hex_ec.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_rhoH_trans
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
section Alg
variable {O : Type} [CommRing O] {J : Type} [Fintype J] (b : Basis J ℤ O)
  {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  (ρ : O →+* Module.End K V) (χ : O →+* K)
end Alg
section Place
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] {K : Type} [Field K] {C : ACurve K}
  {p d r : ℕ} (F : Family C p d (𝓞 E)) (i : C.I)
private theorem exists_injective_linearMap_eq_vmap {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (n : ℕ) :
    ∃ L : ((Fin n → A) × (Fin n → A)) →ₗ[A] ((Fin n → Ω) × (Fin n → Ω)),
      Function.Injective L ∧ ∀ u, L u = vmap A.subtype u := by
  refine ⟨⟨⟨vmap A.subtype, ?_⟩, ?_⟩, ?_, fun u => rfl⟩
  · intro u u'
    exact Prod.ext (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp)
      (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp)
  · intro s u
    exact Prod.ext (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp [Algebra.smul_def])
      (funext fun k => by delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap; simp [Algebra.smul_def])
  intro u u' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact Subtype.ext (congrFun h1 k)
  · exact Subtype.ext (congrFun h2 k)
end Place
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] {K : Type} [Field K] {C : ACurve K}
  {p d r : ℕ} (F : Family C p d (𝓞 E)) (i : C.I)
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
theorem _root_.solution
    {x : Fin r → (Fin d → (C.v i).valuationSubring) × (Fin d → (C.v i).valuationSubring)}
    (hx : IsHBasis (F.Bi i) x) (y : (Fin d → K) × (Fin d → K)) :
    y ∈ stdLat (C.v i).valuationSubring.toSubring (transH (F.φ i) (F.ψ i) (F.lam i)) ↔
      ∃ c : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) → K, (∀ q, C.v i (c q) ≤ 1) ∧
        y = ∑ q, c q • rhoH F.B (RingOfIntegers.basis E q.2)
          (transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x q.1))) := by
  classical
  delta GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsHBasis at hx
  obtain ⟨L, -, hL⟩ := exists_injective_linearMap_eq_vmap (C.v i).valuationSubring d
  set T := transH (F.φ i) (F.ψ i) (F.lam i) with hT
  set bA := Basis.mk hx.1 hx.2.ge with hbA
  have hw : ∀ q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E),
      rhoH F.B (RingOfIntegers.basis E q.2) (T (vmap (C.v i).valuationSubring.subtype (x q.1))) =
        T (L (bA q)) := by
    intro q
    rw [hT, rhoH_trans F i, hL, hbA, Basis.mk_apply]
  simp_rw [hw]
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y₀, hy₀, rfl⟩ := hz
      let u : (Fin d → (C.v i).valuationSubring) × (Fin d → (C.v i).valuationSubring) :=
        (fun k => ⟨y₀.1 k, (hy₀ k).1⟩, fun k => ⟨y₀.2 k, (hy₀ k).2⟩)
      have hu : L u = y₀ := by
        rw [hL]
        rfl
      refine ⟨fun q => (bA.repr u q : K), fun q => (Valuation.mem_valuationSubring_iff _ _).1 (bA.repr u q).2, ?_⟩
      conv_lhs => rw [← hu, ← bA.sum_repr u, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, LinearMap.map_smul_of_tower, ← algebraMap_smul K]
      rfl
    | zero => exact ⟨0, fun q => by simp, by simp⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, rfl⟩ := hz
      obtain ⟨c', hc', rfl⟩ := hz'
      refine ⟨c + c', fun q => Valuation.map_add_le _ (hc q) (hc' q), ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    | smul s z _ hz =>
      obtain ⟨c, hc, rfl⟩ := hz
      refine ⟨fun q => (s : K) * c q, fun q => ?_, ?_⟩
      · rw [map_mul]
        exact mul_le_one' ((Valuation.mem_valuationSubring_iff _ _).1 s.2) (hc q)
      · rw [Subring.smul_def, Finset.smul_sum]
        simp [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun q _ => ?_
    have hmem : T (L (bA q)) ∈ stdLat (C.v i).valuationSubring.toSubring T :=
      Submodule.subset_span ⟨L (bA q), fun k => ⟨by rw [hL]; exact (bA q).1 k |>.2,
        by rw [hL]; exact (bA q).2 k |>.2⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c q, (Valuation.mem_valuationSubring_iff _ _).2 (hc q)⟩ :
      (C.v i).valuationSubring.toSubring) hmem
    simpa [Subring.smul_def] using this
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
