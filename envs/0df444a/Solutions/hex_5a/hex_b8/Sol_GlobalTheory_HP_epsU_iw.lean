-- Prove2me | solution 1 for GlobalTheory.HP.epsU_iw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:53:45.414431+00:00
-- url     : https://prove2.me/submissions/9e99ffa3-0ef0-48ab-9e56-63b084c2fa6f

import Mathlib
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockRowSubstitutionPreservesComplexSpan
import Theorems.hex_ea.hex_2a.Thm_GlobalTheory_HP_epsU_conj
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_be.hex_18.Thm_Formalism_L2_G_RelativeIndexFlags_gramW_gen
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_da.hex_17.Thm_Formalism_MainNotions_G_ChF_det_mem_sub
import Theorems.hex_b6.hex_0f.Thm_Formalism_MainNotions_G_ChF_epsU_ph
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_49.hex_ed.Thm_Formalism_MainNotions_PairMembershipBlocks_det_mem_sub
import Theorems.hex_1a.hex_84.Thm_PI_OddDualWeyl_Intw_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PValIntN
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {p : ℕ} {G : GAtP p}
set_option maxHeartbeats 2000000
namespace GlobalTheory.HP
theorem _root_.solution (S : StepLevel F E σ J T f bad) (A : LocAt F E n G) (hW : LocInt A) (hp : p.Prime) (hT : ¬ p ∣ T)
    (halg : ∀ v (a : (A.pl v).1.adicCompletion F), A.spl v ((1 : E) ⊗ₜ[F] a) = (a, a))
    (hb : ∀ v (t : Fin n → (A.pl v).1.adicCompletion F),
      (∃ x ∈ Formalism.L2.Herm.locL (A.pl v).1 S.Lb, ∀ a, (A.spl v (x a)).1 = t a) ↔
      ∀ a, (((bc (A.phE v) A.B)⁻¹ : GL (Fin n) ((A.pl v).1.adicCompletion F)) :
        Matrix (Fin n) (Fin n) ((A.pl v).1.adicCompletion F)).mulVec t a ∈ (A.pl v).1.adicCompletionIntegers F)
    (hJ : IsUnit J.det) (hB : cT (σ : E →+* E) A.B.1 * J * A.B.1 = 1)
    (Lc : Submodule (𝓞 E) (Fin n → E)) (y : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hy : ∀ x, x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F Lc ↔
      ((y.1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F S.Lb)
    (hle : ∀ x ∈ Lc, x ∈ dualSet (σ : E →+* E) J Lc)
    (B' : GL (Fin n) E) (hB' : IsLocBasis p (dualSet (σ : E →+* E) J Lc) B')
    (γ : GL (Fin n) E) (hγ : γ ∈ UJ (σ : E →+* E) J) (κ : S.U) (b k : ℕ)
    (h : y.1 ^ (b + k) = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y.1 ^ b * κ.1) (v : Fin G.P.nV) :
    (A.iw v (epsU A.B B' γ k : Eˣ) ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range ∧
      A.iw v (σ (epsU A.B B' γ k : Eˣ)) ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range) ∧
    (A.iw v ((epsU A.B B' γ k : Eˣ) : E)⁻¹ ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range ∧
      A.iw v (σ ((epsU A.B B' γ k : Eˣ) : E)⁻¹) ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range) := by
  have key : ∀ x : E, A.phE v x ∈ (A.pl v).1.adicCompletionIntegers F → A.iw v x ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range := by
    intro x hx
    refine (hW v _).2 ?_
    have e : A.eQ v (A.iw v x) = A.phE v x := (A.eQ v).apply_symm_apply _
    rw [e]
    exact hx
  obtain ⟨h1, h2⟩ := epsU_ph S A hp hT halg hb Lc y hy hle B' hB' γ κ b k h v
  have e1 : A.iw v (epsU A.B B' γ k : Eˣ) ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range := key _ h1
  have e2 : A.iw v ((epsU A.B B' γ k : Eˣ) : E)⁻¹ ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range := by
    refine key _ ?_
    rw [← map_inv, Units.coe_map] at h2
    rw [← Units.val_inv_eq_inv_val]
    exact h2
  have hg := gramW_gen S A hW hp hT halg hJ Lc y hy hle B' hB' v
  have g1 : A.iw v (cT (σ : E →+* E) B'.1 * J * B'.1).det ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range := by
    rw [RingHom.map_det]
    exact det_mem_sub _ _ fun a b => (hg a b).1
  have g2 : A.iw v ((cT (σ : E →+* E) B'.1 * J * B'.1).det)⁻¹ ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range := by
    have e : ((cT (σ : E →+* E) B'.1 * J * B'.1).det)⁻¹ = ((cT (σ : E →+* E) B'.1 * J * B'.1)⁻¹).det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [e, RingHom.map_det]
    exact det_mem_sub _ _ fun a b => (hg a b).2
  have hc := epsU_conj hJ A.B B' γ k hγ hB
  have h0 : ((epsU A.B B' γ k : Eˣ) : E) ≠ 0 := Units.ne_zero _
  have c1 : σ (epsU A.B B' γ k : Eˣ) = ((cT (σ : E →+* E) B'.1 * J * B'.1).det) ^ k * ((epsU A.B B' γ k : Eˣ) : E)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ h0).2 hc
  refine ⟨⟨e1, ?_⟩, e2, ?_⟩
  · rw [c1, map_mul, map_pow]
    exact Subring.mul_mem _ (Subring.pow_mem _ g1 k) e2
  · rw [map_inv₀, c1, mul_inv, inv_inv, ← inv_pow, map_mul, map_pow]
    exact Subring.mul_mem _ (Subring.pow_mem _ g2 k) e1
end GlobalTheory.HP
