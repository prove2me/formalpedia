-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifta_good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:44:18.654627+00:00
-- url     : https://prove2.me/submissions/2b2411b0-5662-4169-9b9b-ebd6490e9d4a

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_88.hex_b3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba
import Theorems.hex_d0.hex_d7.Thm_Formalism_MainNotions_LiftingTheory_lifta_qpow_bij
import Theorems.hex_05.hex_97.Thm_Formalism_MainNotions_LiftingTheory_lifta_X_eq
import Theorems.hex_0f.hex_18.Thm_Formalism_MainNotions_LiftingTheory_lifta_Qq
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gammaD_semilinear
import Theorems.hex_15.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_liftb_one_add_X_unit
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (R : lifta_Ring W) (hs : W.s = 1)
    (T : LocLat G Qp LL O) (M : ℕ) (g : liftb_Good W T M) (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) :
    lifta_Good W T M := by
  have hqΔ := lifta_qΔ W R.πΔ
  refine ⟨?_, hm.2, ?_, g.crys⟩
  · intro x hx
    refine ⟨(lifta_Qq W R hs T M _).1 (g.φN x hx.1), fun δ hδ => ?_⟩
    rw [gammaD_semilinear, (W.AΔ.pow_mem hqΔ M) δ hδ, ← W.φγ_comm, hx.2 δ hδ]
  · intro y hy
    obtain ⟨t, htΔ, hw⟩ := R.γq
    obtain ⟨wπ, hwπ⟩ := R.ππ
    have hp1 : PD.p - 1 = (PD.p - 2) + 1 := by have := PD.hp.two_le; omega
    have hvΔ : 1 + W.π₀ * t ∈ W.AΔ := W.AΔ.add_mem W.AΔ.one_mem (W.AΔ.mul_mem R.πΔ htΔ)
    have hwU : IsUnit (1 + W.π₀ * t) := by
      have : 1 + W.π₀ * t = 1 + W.X * ((wπ : LetA O n) * letπ ^ (PD.p - 2) * t) := by
        rw [lifta_X_eq W hs, hwπ, hp1, pow_succ]; ring
      rw [this]
      exact liftb_one_add_X_unit W _
    obtain ⟨wi, hwi⟩ := (hwU.pow M).exists_left_inv
    have hwiΔ : wi ∈ W.AΔ := by
      apply lifta_divΔ W ((1 + W.π₀ * t) ^ M) wi (W.AΔ.pow_mem hvΔ M) ((hwU.pow M).map _)
      rw [mul_comm, hwi]
      exact W.AΔ.one_mem
    set c0 := ∑ i ∈ Finset.range M, (1 + W.π₀ * t) ^ i with hc0def
    have hc0Δ : c0 ∈ W.AΔ := W.AΔ.sum_mem (fun i _ => W.AΔ.pow_mem hvΔ i)
    have hc0 : (1 + W.π₀ * t) ^ M - 1 = c0 * (W.π₀ * t) := by
      have := geom_sum_mul (1 + W.π₀ * t) M
      rw [← this]
      ring
    have hc : wi = 1 + W.π₀ * (-(wi * t * c0)) := by
      have h1 : wi - 1 = -(wi * ((1 + W.π₀ * t) ^ M - 1)) := by rw [mul_sub, hwi]; ring
      have h2 : wi = 1 + -(wi * ((1 + W.π₀ * t) ^ M - 1)) := by rw [← h1]; ring
      rw [hc0] at h2
      calc wi = 1 + -(wi * (c0 * (W.π₀ * t))) := h2
        _ = 1 + W.π₀ * (-(wi * t * c0)) := by ring
    obtain ⟨n', hn', hγ⟩ := hm.2 (qp W ^ M • y) hy
    have e1 : W.γ T (qp W ^ M • y) = ((1 + W.π₀ * t) ^ M * qp W ^ M) • W.γ T y := by
      rw [liftb_γ_smul, map_pow, hw, mul_pow]
    have e2 : qp W ^ M • W.γ T y = wi • (qp W ^ M • y + W.π₀ • n') := by
      have : W.γ T (qp W ^ M • y) = qp W ^ M • y + W.π₀ • n' := by rw [← hγ]; abel
      rw [← this, e1, smul_smul, ← mul_assoc, hwi, one_mul]
    set c := -(wi * t * c0) with hcdef
    have hcΔ : c ∈ W.AΔ := W.AΔ.neg_mem (W.AΔ.mul_mem (W.AΔ.mul_mem hwiΔ htΔ) hc0Δ)
    have hn'' : c • (qp W ^ M • y) + wi • n' ∈ W.NΔ T :=
      (W.NΔ T).add_mem (invariant_smul_mem_invariants' W T c hcΔ _ hy) (invariant_smul_mem_invariants' W T wi hwiΔ _ hn')
    have hbij := lifta_qpow_bij W R T M
    obtain ⟨y', hy'⟩ := hbij.2 (c • (qp W ^ M • y) + wi • n')
    have hy'' : qp W ^ M • y' = c • (qp W ^ M • y) + wi • n' := hy'
    refine ⟨y', by rw [hy'']; exact hn'', ?_⟩
    apply hbij.1
    change qp W ^ M • (W.γ T y - y) = qp W ^ M • (W.π₀ • y')
    rw [smul_comm (qp W ^ M) W.π₀ y', hy'', smul_sub, e2]
    have e3 : wi • (qp W ^ M • y + W.π₀ • n') =
        (1 + W.π₀ * c) • (qp W ^ M • y) + W.π₀ • (wi • n') := by
      rw [← hc, smul_add, smul_comm wi W.π₀ n']
    rw [e3, add_smul, one_smul, mul_smul, smul_add]
    abel
end Formalism.MainNotions.LiftingTheory
