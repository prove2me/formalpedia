-- Prove2me | solution 1 for GlobalTheory.ZH.TestSpan.E_eq_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:22.641234+00:00
-- url     : https://prove2.me/submissions/5ed9fbb2-b963-4105-8427-da1226d305d5

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
import Theorems.hex_a0.hex_4e.Thm_GlobalTheory_ZH_TestSpan_norm_mul_le_of_irreducible
import Theorems.hex_fe.hex_5a.Thm_GlobalTheory_ZH_TestSpan_proj_mul_comm
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_ZH_TestSpan_bdd_stable
import Theorems.hex_52.hex_63.Thm_GlobalTheory_ZH_TestSpan_proj_stable
import Theorems.hex_67.hex_49.Thm_GlobalTheory_ZH_TestSpan_exists_le_norm
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_ZH_FreeNear_proj_orthogonal
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_ZH_TestBasis_perp_perp
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_27.hex_18.Thm_GlobalTheory_ZH_test_weights
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p)
variable {y₀} (τ : S.Test p y₀)
namespace GlobalTheory.ZH.TestSpan
theorem _root_.solution [ArithBase o Ω] (φ : o →+* OO p) (hφ : ∀ a, (φ a : PadicAlgCl p) = y₀ (algebraMap o S.R a))
    (hev : ∀ a h : S.Gam, ∃ e : ℕ, ∀ i, ∑ n, algebraMap o Ω (S.ρ a n i) * S.ev h n =
      algebraMap o Ω (S.ζ ^ e) * S.ev (h + S.r • a) i)
    (hirr : ∀ (c : S.perp τ.yy.ker →+ ZMod S.N) (W : Submodule (kb p) (S.J → kb p)),
      (∀ v ∈ W, ((S.proj _ c).map fun a => IsLocalRing.residue (OO p) (φ a)).mulVec v = v) →
      (∀ h ∈ S.perp (S.perp τ.yy.ker), ∀ v ∈ W,
        ((S.ρ h).map fun a => IsLocalRing.residue (OO p) (φ a)).mulVec v ∈ W) →
      W = ⊥ ∨ ∀ v, ((S.proj _ c).map fun a => IsLocalRing.residue (OO p) (φ a)).mulVec v = v → v ∈ W) :
    τ.E = bdd y₀ τ.yy.ker τ.δ τ.δ_pos.le := by
  have hint : ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1 := fun a => hφ a ▸ (mem_OO_iff _).1 (φ a).2
  have : IsDomain o := (ArithBase.inj (o := o) (Ω := Ω)).isDomain
  have := FreeNear.finite_char S (S.perp τ.yy.ker)
  have := Fintype.ofFinite (S.perp τ.yy.ker →+ ZMod S.N)
  obtain ⟨hmul, hsum⟩ := FreeNear.proj_orthogonal S _ τ.isoFree
  have hpp := TestBasis.perp_perp S τ.yy.ker
  have hTH : S.perp τ.yy.ker ≤ τ.yy.ker := τ.isoFree.1.trans hpp.le
  refine le_antisymm (Submodule.span_le.2 ?_) fun e he => ?_
  · rintro _ ⟨α, l, i, hα, hl, rfl⟩ a ha
    have h1 := τ.le α hα a ha i
    simp only [dotProduct, _root_.mul_assoc, ← Finset.mul_sum, norm_mul]
    refine (mul_le_mul hl h1 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, _root_.mul_one]
  have hst := bdd_stable y₀ φ hφ hev τ.yy.ker τ.δ τ.δ_pos.le
  let ψ : o →+* PadicAlgCl p := (OO p).subtype.comp φ
  have he' : e = ∑ c : S.perp τ.yy.ker →+ ZMod S.N, (ψ.mapMatrix (S.proj _ c)).mulVec e := by
    rw [← Matrix.sum_mulVec, ← map_sum, hsum, map_one, Matrix.one_mulVec]
  rw [he']
  refine Submodule.sum_mem _ fun c _ => ?_
  obtain ⟨α, hα, rfl⟩ := (test_weights o Ω S p y₀ τ).1 c
  have hPP : S.proj _ (τ.wt α) * S.proj _ (τ.wt α) = S.proj _ (τ.wt α) := by rw [hmul, if_pos rfl]
  have hfix : (ψ.mapMatrix (S.proj _ (τ.wt α))).mulVec ((ψ.mapMatrix (S.proj _ (τ.wt α))).mulVec e) =
      (ψ.mapMatrix (S.proj _ (τ.wt α))).mulVec e := by
    rw [Matrix.mulVec_mulVec, ← map_mul, hPP]
  have hv : (ψ.mapMatrix (S.proj _ (τ.wt α))).mulVec e ∈ bdd y₀ τ.yy.ker τ.δ τ.δ_pos.le :=
    proj_stable φ _ _ _ (fun t ht => hst t (hTH ht)) e he
  generalize (ψ.mapMatrix (S.proj _ (τ.wt α))).mulVec e = v at hfix hv
  obtain ⟨t, ht, i₁, hi₁⟩ := exists_le_norm τ hint hα
  have key := norm_mul_le_of_irreducible (φ.mapMatrix (S.proj _ (τ.wt α))) (by rw [← map_mul, hPP])
    (S.perp (S.perp τ.yy.ker) : Set S.Gam) (fun h => φ.mapMatrix (S.ρ h))
    (fun h hh => by rw [← map_mul, ← map_mul, proj_mul_comm _ _ h hh]) (hirr _)
    (bdd y₀ τ.yy.ker τ.δ τ.δ_pos.le) (fun h hh => hst h (hpp.le hh))
    (fun j => y₀ ⟨S.ev t j, S.ev_mem t j⟩) τ.δ (τ.δ * Real.exp (-(τ.q α / S.N)))
    (mul_pos τ.δ_pos (Real.exp_pos _)) (fun e he => he t (hTH ht))
    (fun i => by simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, hφ] using τ.le α hα t (hTH ht) i) i₁
    (by simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, hφ] using hi₁) v hv hfix
  have hv' : v = ∑ i, fun j => v i * y₀ (algebraMap o S.R (S.proj _ (τ.wt α) j i)) := by
    funext j
    rw [Finset.sum_apply, ← congrFun hfix j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hφ, _root_.mul_comm]
    rfl
  rw [hv']
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨α, v i, i, hα, ?_, rfl⟩
  have h1 := key i
  rw [mul_left_comm, mul_le_iff_le_one_right τ.δ_pos, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)] at h1
  exact h1
end GlobalTheory.ZH.TestSpan
