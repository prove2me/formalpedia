-- Prove2me | solution 1 for P2M_GlobalTheory_LcImage_exists_mem_Y__Lc_cls_eq_c14f70af0948
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:45.966406+00:00
-- url     : https://prove2.me/submissions/893f9ee6-95c4-403e-bd05-8715a304bc38

import Mathlib
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuationStatement
import Definitions.hex_99.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatumStatement
import Definitions.hex_9f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMem
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_LcImage_exists_mul_intCast_eq
import Theorems.hex_a6.hex_5b.Thm_GlobalTheory_BK_Descent_map_Y
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_19.hex_36.Thm_GlobalTheory_T_breuilKisinDescent_monodromy_image_valuation
import Theorems.hex_6c.hex_c0.Thm_GlobalTheory_T_prime_pow_divisibility_of_descentDatum
import Theorems.hex_5a.hex_75.Thm_P2M_GlobalTheory_BK_Descent_mem_Y__0a5a98ce4d79
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LcImage
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
namespace GlobalTheory.LcImage
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H) (U : Finset ℤ) (N : ℕ), D.jumps ⊆ U → U ⊆ Finset.Icc (-(η : ℤ)) H → U.card ≤ N + 1 → η < H → H + η < l → 10 * H + 2 ≤ l → ∀ c : ℕ, ∀ w ∈ D.Zl, (l : K) ^ c • D.Lc w ∈ D.Z → ∃ y ∈ D.Y', D.Lc (D.cls y) = (l : K) ^ (c + η + (N + 1) * η) • D.Lc w := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ η H D U N hJ hU hN hηH hl h10 c w hw hc
  obtain ⟨-, hVal, hInt⟩ := GlobalTheory.T.breuilKisinDescent_monodromy_image_valuation O K l e a ι η H D U N hJ hU hN hηH
  obtain ⟨-, hR0, hv, hcard, hcard'⟩ := hVal hl

  obtain ⟨z, hz, hRz⟩ := hInt h10 (c : ℤ) (D.LcZ ⟨w, hw⟩) ⟨_, rfl⟩ (by
    rw [zpow_natCast, D.coe_LcZ]; exact hc)
  rw [zpow_natCast] at hz
  have hRz' : (((polyR l e U η).eval 0 : ℤ) : K) • D.Lc w = D.Lc z := by
    simpa using congrArg Subtype.val hRz

  obtain ⟨t, ht⟩ := exists_mul_intCast_eq (O := O) (K := K) l hR0 (m := (N + 1) * η)
    (by omega)
  have hx1 : t • ((l : K) ^ c • (z : D.Pol)) ∈ D.Z := D.Z.smul_mem t hz
  have hLx1 : D.Lc (t • ((l : K) ^ c • (z : D.Pol))) = (l : K) ^ (c + (N + 1) * η) • D.Lc w := by
    rw [← algebraMap_smul K t, map_smul, map_smul, ← hRz', smul_smul, smul_smul, pow_add]
    congr 1
    rw [← ht]; ring

  obtain ⟨z'', hz'', hv''⟩ := (GlobalTheory.T.prime_pow_divisibility_of_descentDatum O K l e a ι η H D).1 _ hx1

  have hz3 : z'' ∈ (D.desc.Y η).map (D.cls.restrictScalars O) := by
    rw [Descent.map_Y]; exact hz''
  obtain ⟨y'', hy'', rfl⟩ := hz3
  refine ⟨(X : K⟦X⟧) ^ e • y'', (Descent.mem_Y' _).2 ⟨y'', hy'', rfl⟩, ?_⟩
  have h1 : D.cls ((X : K⟦X⟧) ^ e • y'') = (l : K) ^ η • (t • ((l : K) ^ c • (z : D.Pol))) := by
    rw [hv'']; rfl
  rw [h1, map_smul, hLx1, smul_smul, ← pow_add]
  congr 2
  ring
end GlobalTheory.LcImage
