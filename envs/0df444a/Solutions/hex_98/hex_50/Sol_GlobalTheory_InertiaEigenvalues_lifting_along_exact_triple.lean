-- Prove2me | solution 1 for GlobalTheory.InertiaEigenvalues.lifting_along_exact_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:28:02.318683+00:00
-- url     : https://prove2.me/submissions/f7935a73-f78c-441e-856f-6446ee3f488d

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_53.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelLatticeMapKilledByPrimePowStatement
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumericalConditionsTheoremTLargePrimeStatement
import Definitions.hex_1e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmodStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinExactTripleJumpsCharactersLiftStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVectorStatement
import Definitions.hex_35.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentFiniteFreeInvertPrimeStatement
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuationStatement
import Definitions.hex_0e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentPowSmulMonodromyAddPhiMemStatement
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftImageEulerEInvariantsQuotientStatement
import Definitions.hex_88.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMemStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyEqLeadingCoeffBreuilKisinDescentStatement
import Definitions.hex_a0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLatticeStatement
import Definitions.hex_bd.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFreeStatement
import Definitions.hex_6d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremPhiModulesExactTriple
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_3c.hex_9a.Thm_GlobalTheory_BK_Descent_mem_Yl_iff
import Theorems.hex_b0.hex_a6.Thm_GlobalTheory_BK_Descent_mem_Zl_of_mem_Z
import Theorems.hex_bb.hex_59.Thm_GlobalTheory_BK_Hom_app_mem_M
import Theorems.hex_b6.hex_dd.Thm_GlobalTheory_BK_Hom_app_phi
import Theorems.hex_2b.hex_fa.Thm_GlobalTheory_BK_Hom_app_smul_tot
import Theorems.hex_58.hex_f8.Thm_GlobalTheory_BK_Hom_onPol_Mon
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_9c.hex_2f.Thm_GlobalTheory_BK_eq_sum_bas
import Theorems.hex_98.hex_68.Thm_GlobalTheory_BK_mem_divE
import Theorems.hex_7b.hex_ef.Thm_GlobalTheory_ExactTripleBK_chars_subset
import Theorems.hex_89.hex_3b.Thm_GlobalTheory_LegendreBounds_upper
import Theorems.hex_5a.hex_12.Thm_GlobalTheory_T_breuilKisinDescent_finite_free_invertPrime
import Theorems.hex_19.hex_36.Thm_GlobalTheory_T_breuilKisinDescent_monodromy_image_valuation
import Theorems.hex_e7.hex_bf.Thm_GlobalTheory_T_breuilKisinDescent_pow_smul_monodromy_add_phi_mem
import Theorems.hex_fb.hex_32.Thm_GlobalTheory_T_breuilKisin_exactTriple_jumps_characters_lift
import Theorems.hex_c9.hex_d8.Thm_GlobalTheory_T_cokernel_latticeMap_killed_by_prime_pow
import Theorems.hex_5d.hex_1a.Thm_GlobalTheory_T_exists_mem_tameDescent_class_eq_of_pow_mem
import Theorems.hex_14.hex_36.Thm_GlobalTheory_T_exists_monodromy_eq_leadingCoeff_breuilKisinDescent
import Theorems.hex_be.hex_15.Thm_GlobalTheory_T_isAdicComplete_twistedInvariantLattice
import Theorems.hex_6e.hex_c2.Thm_GlobalTheory_T_isHausdorff_invariants_quotient_of_finiteFree
import Theorems.hex_af.hex_0e.Thm_GlobalTheory_T_lift_image_eulerE_invariants_quotient
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_T_maxFrobeniusOrbitLengthDiff_bounds_zmod
import Theorems.hex_68.hex_d8.Thm_GlobalTheory_T_monodromy_mem_range_of_invariant_vector
import Theorems.hex_81.hex_44.Thm_GlobalTheory_T_numerical_conditions_theorem_T_large_prime
import Theorems.hex_86.hex_97.Thm_P2M_GlobalTheory_BK_Descent_Hom_app_mem_Y__a74defe19476
import Theorems.hex_44.hex_f6.Thm_P2M_GlobalTheory_BK_Descent_Y__le_Y_23b05d78c6fa
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.InertiaEigenvalues
namespace GlobalTheory.InertiaEigenvalues
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.Lifting := by
  intro O K _ _ _ _ _ l e a _ _ _ _ _ _ ι₀ ι₁ ι₂ _ _ _ _ _ _ η H D₀ D₁ D₂ F G N Sig U hH y₂ hy₂ m₂ hm₂ h0
  obtain ⟨hex, hnum, htype, hch2⟩ := hH
  have hl : l.Prime := Fact.out
  have hts : e + 1 = l ^ a := TameDescentExponentData.succ_eq (K := K)
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (NeZero.ne a)
  obtain ⟨hr1, hr4, hrper⟩ := GlobalTheory.T.maxFrobeniusOrbitLengthDiff_bounds_zmod l e a hl ha hts Sig N hnum.frob_mem hnum.zero_mem_Sig
    hnum.card_Sig hnum.two_le
  set r := maxPeriod l Sig with hr
  obtain ⟨hL1, hL2, hL3, -, -, hL6⟩ :=
    GlobalTheory.T.numerical_conditions_theorem_T_large_prime l H N η r hnum.two_le hnum.one_le hnum.lt hr4 hnum.large
  have hl2 : l ≠ 2 := by
    have h8 : 8 ≤ N ^ 3 := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ N ^ 3 := Nat.pow_le_pow_left hnum.two_le 3
    have := hnum.large
    generalize H * N ^ 2 = A at this
    generalize N ^ 3 = B at this h8
    omega

  have hB : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.Bounds l e Sig U N η H :=
    ⟨hnum.frob_mem, hnum.zero_mem_Sig, hnum.card_Sig, hnum.two_le, hnum.range_U, hnum.zero_mem_U,
      hnum.card_U, hnum.one_le, hnum.lt, hnum.large⟩
  obtain ⟨-, hkM, -, hkMinv, -, hkY'⟩ :=
    GlobalTheory.T.cokernel_latticeMap_killed_by_prime_pow O K l e a ι₁ ι₂ Sig U N η H hB D₁ D₂ htype hch2 G hex.finiteLength
  set ρ := GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.eW N r with hρ
  have hcast : ∀ v : Vec K a ι₂, (l ^ GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.rho l Sig N : ℕ) • v = (l : K) ^ ρ • v := by
    intro v
    rw [← Nat.cast_smul_eq_nsmul K]
    push_cast
    rfl
  obtain ⟨y₁, hy₁, hGy₁⟩ := hkY' y₂ hy₂
  obtain ⟨m₁, hm₁, hGm₁⟩ := hkMinv m₂ hm₂
  rw [hcast] at hGy₁ hGm₁
  have hG1 : G.app (y₁ + D₁.phi m₁) = (l : K) ^ ρ • (y₂ + D₂.phi m₂) := by
    rw [map_add, G.app_phi, hGy₁, hGm₁, map_smul, smul_add]

  set ω := D₁.Mon (y₁ + D₁.phi m₁) with hω
  have hω1 : (l : K) ^ (η * (r + 1)) • ω ∈ D₁.Z :=
    GlobalTheory.T.breuilKisinDescent_pow_smul_monodromy_add_phi_mem O K l e a ι₁ η H D₁ hnum.one_le hnum.lt (by omega) hL2 r hr1
      (fun τ c hc => hrper c (htype.chars_subset τ hc)) hL6 hl2 y₁ hy₁ m₁ hm₁

  obtain ⟨hjmp, -, hinj, hker⟩ := GlobalTheory.T.breuilKisin_exactTriple_jumps_characters_lift O K l e a ι₀ ι₁ ι₂ η H D₀ D₁ D₂ F G hex
  have hGω : G.onPol ((l : K) ^ (η * (r + 1)) • ω) = 0 := by
    rw [map_smul, hω, G.onPol_Mon, hG1, map_smul, h0, smul_zero, smul_zero]
  obtain ⟨w₀, hw₀, hFw₀⟩ := hker ρ (fun y hy => by
      obtain ⟨x, hx, h⟩ := hkM y hy
      exact ⟨x, hx, h.trans (hcast y)⟩) _ hω1 hGω
  rw [smul_smul, ← pow_add] at hFw₀
  have hy₁Y : y₁ + D₁.phi m₁ ∈ D₁.Yl := by
    refine D₁.desc.mem_Yl_iff.2 ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    refine add_mem (D₁.desc.Y'_le_Y η hy₁) ⟨?_, fun g => ?_⟩
    · exact (mem_divE (l := l) (e := e)).2 (D₁.upper _ (D₁.phi_mem_L hm₁.1))
    · rw [D₁.desc.act_phi, hm₁.2 g]
  obtain ⟨-, wm, hwm, hLcwm⟩ := GlobalTheory.T.monodromy_mem_range_of_invariant_vector O K l e a ι₁ η H D₁ _ hy₁Y
  have hIm := (GlobalTheory.T.breuilKisinDescent_monodromy_image_valuation O K l e a ι₁ η H D₁ U N htype.jumps_subset
    (fun i hi => Finset.mem_Icc.2 (hnum.range_U i hi)) hnum.card_U hnum.lt).1
  obtain ⟨w', hw', hFw'⟩ := GlobalTheory.T.lift_image_eulerE_invariants_quotient O K l e a ι₀ ι₁ η H D₀ D₁ F U hIm ω
    ⟨wm, hwm, hLcwm⟩ _ ⟨w₀, D₀.desc.mem_Zl_of_mem_Z hw₀, hFw₀⟩

  set c₂ := GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.c₂ N η r with hc₂
  have hw₀eq : (l : K) ^ c₂ • D₀.Lc w' = w₀ := by
    apply hinj
    rw [map_smul, hFw', hFw₀, hc₂, GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.c₂, GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.c₁, add_comm]
  have hjmp0 : D₀.jumps ⊆ (U : Set ℤ) := hjmp.trans htype.jumps_subset
  have hIcc : U ⊆ Finset.Icc (-(η : ℤ)) H := fun i hi => Finset.mem_Icc.2 (hnum.range_U i hi)
  obtain ⟨y, hy, hLcy⟩ := GlobalTheory.T.exists_mem_tameDescent_class_eq_of_pow_mem O K l e a ι₀ η H D₀ U N hjmp0 hIcc hnum.card_U
    hnum.lt (by omega) hL2 c₂ w' hw' (hw₀eq ▸ hw₀)

  have hff := (GlobalTheory.T.breuilKisinDescent_finite_free_invertPrime O K l e a ι₀ η H D₀).1
  obtain ⟨y₀, hy₀, hMy₀⟩ := GlobalTheory.T.exists_monodromy_eq_leadingCoeff_breuilKisinDescent O K l e a ι₀ η H D₀ U N hjmp0 hIcc hnum.card_U
    hnum.one_le hnum.lt hL3 hL2 (GlobalTheory.T.isAdicComplete_twistedInvariantLattice O K l e a ι₀ η H D₀)
    (GlobalTheory.T.isHausdorff_invariants_quotient_of_finiteFree O K l e a ι₀ η H D₀ hff) y hy

  have hGF : ∀ v : Vec K a ι₀, G.app (F.app v) = 0 := by
    intro v
    rw [eq_sum_bas v, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [F.app_smul_tot, G.app_smul_tot]
    have h1 : F.app (bas i) ∈ D₁.M := F.app_mem_M (D₀.bas_mem_M i)
    rw [(hex.exact _ h1).2 ⟨bas i, D₀.bas_mem_M i, rfl⟩, smul_zero]
  set n := c₂ + η + GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.eL N η with hn
  have hs {κ : Type} (v : Vec K a κ) : ((l : O) ^ n) • v = (l : K) ^ n • v := by
    rw [← algebraMap_smul K, map_pow, map_natCast]
  have h3 : ((l : O) ^ n • y₁ - F.app y₀) + D₁.phi ((l : O) ^ n • m₁) =
      (l : K) ^ n • (y₁ + D₁.phi m₁) - F.app y₀ := by
    rw [hs, hs, map_smul, smul_add]
    abel
  refine ⟨_, sub_mem (Submodule.smul_mem _ ((l : O) ^ n) hy₁) (F.app_mem_Y' hy₀), _,
    Submodule.smul_mem _ ((l : O) ^ n) hm₁, ?_, ?_⟩
  · rw [h3, map_sub, map_smul, ← hω, ← F.onPol_Mon, hMy₀, hLcy, map_smul, hFw']
    exact sub_self _
  · rw [h3, map_sub, G.app.map_smul_of_tower, hGF, sub_zero, hG1, smul_smul, ← pow_add]
    rfl
end GlobalTheory.InertiaEigenvalues
