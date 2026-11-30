-- Prove2me | solution 1 for GlobalTheory.Dict.FrameSign.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:50.016857+00:00
-- url     : https://prove2.me/submissions/258a0480-5a47-4cfc-a628-1237afaef821

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_79.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibrePrincipalBundleSignEq
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_fd.hex_9c.Thm_GlobalTheory_CubeValues_le_preimage_wchart
import Theorems.hex_b3.hex_2e.Thm_GlobalTheory_CubeValues_val_gen
import Theorems.hex_26.hex_b3.Thm_GlobalTheory_CubeValues_val_linComb
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_CubeValues_val_unit_ne_zero
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_3e.hex_96.Thm_GlobalTheory_SelfCube_val_div
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_e1.hex_f4.Thm_P2M_GlobalTheory_SelfCube_differentiableOn_prod__64b63bfab2b1
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.FrameSign
open GlobalTheory.CubeValues GlobalTheory.SelfCube
namespace GlobalTheory.Dict.FrameSign
theorem _root_.solution {g : ℕ} {Y : Scheme.{0}} {L : LB Y} (hL : L.IsLB) (p : (Fin g → ℂ) → (Sp ℂ ⟶ Y))
    (hp : IsHolTo Set.univ p) {K : Type} [Fintype K] (φ : K → (Y ⟶ Y)) (ε : K → ℤ)
    (lam : K → (Fin g → ℂ) → (Fin g → ℂ)) (hld : ∀ k, Differentiable ℂ (lam k))
    (hlam : ∀ k z, p z ≫ φ k = p (lam k z)) (fr : L.ι → (Fin g → ℂ) → ℂ)
    (fr_hol : ∀ j, DifferentiableOn ℂ (fr j) {z | ⊤ ≤ p z ⁻¹ᵁ L.U j})
    (fr_ne : ∀ j z, ⊤ ≤ p z ⁻¹ᵁ L.U j → fr j z ≠ 0)
    (fr_g : ∀ j j' z, ⊤ ≤ p z ⁻¹ᵁ (L.U j ⊓ L.U j') →
      fr j z = valAt' (p z) (L.U j ⊓ L.U j') (L.g j j').val * fr j' z)
    (hiso : Geo.Tor.LBIso L (LB.LinComb L φ ε)) :
    ∃ ψ : (Fin g → ℂ) → ℂ, Differentiable ℂ ψ ∧ (∀ z, ψ z ≠ 0) ∧ ∀ z z' (a₀ : ℂ) (a : K → ℂ), p z' = p z →
      (∀ i, ⊤ ≤ p z ⁻¹ᵁ L.U i → fr i z = a₀ * fr i z') →
      (∀ k i, ⊤ ≤ p (lam k z) ⁻¹ᵁ L.U i → fr i (lam k z) = a k * fr i (lam k z')) →
      ψ z' * a₀ = (∏ k, a k ^ ε k) * ψ z := by
  have hv : ValueRules := valAt'_rules
  obtain ⟨t, ht⟩ := hiso
  have hp' : ∀ (U : Y.Opens) (f : Γ(Y, U)), IsOpen {z | ⊤ ≤ p z ⁻¹ᵁ U} ∧
      DifferentiableOn ℂ (fun z => valAt' (p z) U f) {z | ⊤ ≤ p z ⁻¹ᵁ U} := fun U f => by
    simpa only [Set.mem_univ, true_and] using hp U f
  let V : L.ι → Set (Fin g → ℂ) := fun i => {z | ⊤ ≤ p z ⁻¹ᵁ L.U i}
  let D : (K → L.ι) × L.ι → Set (Fin g → ℂ) := fun j =>
    {z | ⊤ ≤ p z ⁻¹ᵁ ((LB.LinComb L φ ε).U j.1 ⊓ L.U j.2)}
  have hD : ∀ j z, z ∈ D j ↔ (∀ I, lam I z ∈ V (j.1 I)) ∧ z ∈ V j.2 := fun j z => by
    refine (le_preimage_inf _ _ _).trans (and_congr ?_ Iff.rfl)
    refine (le_preimage_wchart (p z) L _ _).trans ?_
    simp only [hlam]
    rfl
  let T : (K → L.ι) × L.ι → (Fin g → ℂ) → ℂ := fun j z =>
    valAt' (p z) ((LB.LinComb L φ ε).U j.1 ⊓ L.U j.2) (t.s j).val
  let G : (K → L.ι) × L.ι → (Fin g → ℂ) → ℂ := fun j z =>
    T j z * fr j.2 z * ∏ I, fr (j.1 I) (lam I z) ^ (-ε I)
  have hch : ∀ z, ∃ i, ⊤ ≤ p z ⁻¹ᵁ L.U i := fun z => by
    have h : p z (default : PrimeSpectrum ℂ) ∈ ⨆ i, L.U i := by
      rw [hL.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    exact ⟨i, (top_le_preimage_iff_mem _ _).2 hi⟩
  have hcov : ∀ z, ∃ j, z ∈ D j := fun z => by
    choose c hc using hch
    exact ⟨(fun I => c (lam I z), c z), (hD _ _).2 ⟨fun I => hc _, hc _⟩⟩
  obtain ⟨ψ, hψ, hG⟩ := SelfCube.exists_glue D G (fun j => (hp' _ 0).1) hcov
    (fun j => by
      refine ((hp' _ (t.s j).val).2.mul ((fr_hol j.2).mono fun z hz => ((hD j z).1 hz).2)).mul
        (differentiableOn_prod' _ fun I => ?_)
      refine DifferentiableOn.zpow
        ((fr_hol (j.1 I)).comp (hld I).differentiableOn fun z hz => ((hD j z).1 hz).1 I) ?_
      exact Or.inl fun z hz => fr_ne _ _ (((hD j z).1 hz).1 I))
    (fun j j' z hz hz' => by
      have e1 : T j z = _ * T j' z := val_gen (p z) hv t ht j j' hz hz'
      have e2 := val_div hv (p z) (LB.LinComb L φ ε) L j j' hz hz'
      have e3 := val_linComb (p z) hv L _ ε j.1 j'.1
        ((le_preimage_inf _ _ _).1 hz).1 ((le_preimage_inf _ _ _).1 hz').1
      have e4 := e2.trans e3
      simp only [hlam] at e4
      obtain ⟨h1, h2⟩ := (hD j z).1 hz
      obtain ⟨h1', h2'⟩ := (hD j' z).1 hz'
      have c0 := fr_g _ _ z ((le_preimage_inf _ _ _).2 ⟨h2, h2'⟩)
      have c1 : ∏ I, fr (j'.1 I) (lam I z) ^ (-ε I) =
          (∏ I, valAt' (p (lam I z)) (L.U (j.1 I) ⊓ L.U (j'.1 I))
            (L.g (j.1 I) (j'.1 I)).val ^ ε I) * ∏ I, fr (j.1 I) (lam I z) ^ (-ε I) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun I _ => ?_
        have hI := (le_preimage_inf _ _ _).2 ⟨h1 I, h1' I⟩
        rw [fr_g _ _ _ hI, mul_zpow, ← _root_.mul_assoc,
          ← zpow_add₀ (val_unit_ne_zero _ hv hI _)]
        simp
      simp only [G]
      rw [e1, c0, c1, ← e4]
      ring)
  refine ⟨ψ, hψ, fun z => ?_, fun z z' a₀ a hz h0 ha => ?_⟩
  · obtain ⟨j, hj⟩ := hcov z
    obtain ⟨h1, h2⟩ := (hD j z).1 hj
    rw [hG j z hj]
    exact mul_ne_zero (mul_ne_zero (val_unit_ne_zero _ hv hj _) (fr_ne _ _ h2))
      (Finset.prod_ne_zero_iff.2 fun I _ => zpow_ne_zero _ (fr_ne _ _ (h1 I)))
  · obtain ⟨j, hj⟩ := hcov z
    have hj' : z' ∈ D j := by
      simp only [D, Set.mem_setOf_eq, hz]
      exact hj
    obtain ⟨h1, h2⟩ := (hD j z).1 hj
    have eT : T j z' = T j z := by simp only [T, hz]
    have c1 : ∏ I, fr (j.1 I) (lam I z') ^ (-ε I) =
        (∏ I, a I ^ ε I) * ∏ I, fr (j.1 I) (lam I z) ^ (-ε I) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun I _ => ?_
      have e := ha _ _ (h1 I)
      have n0 : a I ≠ 0 := fun h => fr_ne _ _ (h1 I) (by rw [e, h, zero_mul])
      rw [e, mul_zpow, ← _root_.mul_assoc, ← zpow_add₀ n0]
      simp
    rw [hG j z hj, hG j _ hj']
    simp only [G]
    rw [eT, c1, h0 _ h2]
    ring
end GlobalTheory.Dict.FrameSign
