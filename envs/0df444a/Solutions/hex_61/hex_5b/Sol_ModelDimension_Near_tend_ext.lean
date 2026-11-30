-- Prove2me | solution 1 for ModelDimension.Near.tend_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:59.489339+00:00
-- url     : https://prove2.me/submissions/36e1076f-95bc-4e3e-8ccb-485199a90482

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_a5.hex_c5.Thm_ModelDimension_Near_tend_val
import Theorems.hex_f4.hex_99.Thm_ModelDimension_Near_Tend_div
import Theorems.hex_39.hex_d1.Thm_ModelDimension_Near_eventually_ne
import Theorems.hex_e7.hex_72.Thm_ModelDimension_Near_ext_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
theorem _root_.solution {h : S} (hh : ψ h ≠ 0) {χ₀ : Localization.Away h →+* K} (h0 : χ₀.comp (algebraMap S _) = ψ)
    (a : Localization.Away h) : Tend V ψ (fun ψ' => ext h χ₀ ψ' a) (χ₀ a) := by
  obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj h a
  have key : ∀ φ : Localization.Away h →+* K, φ (algebraMap S _ h) ≠ 0 →
      φ a = φ (algebraMap S _ s) / φ (algebraMap S _ h) ^ n := by
    intro φ hφ
    rw [← hs, map_mul, map_pow, mul_div_assoc, div_self (pow_ne_zero _ hφ), mul_one]
  have hχ : ∀ x, χ₀ (algebraMap S _ x) = ψ x := fun x => by rw [← h0]; rfl
  have ht : Tend V ψ (fun ψ' => ψ' s / ψ' h ^ n) (ψ s / ψ h ^ n) := by
    have h1 : Tend V ψ (fun ψ' => ψ' (h ^ n)) (ψ (h ^ n)) := tend_val (h ^ n)
    simp only [map_pow] at h1
    exact (tend_val s).div h1 (pow_ne_zero _ hh)
  rw [key χ₀ (by rw [hχ]; exact hh), hχ, hχ]
  intro c hc
  filter_upwards [ht c hc, eventually_ne hh] with ψ' h1 h2
  have hE : ∀ x, ext h χ₀ ψ' (algebraMap S _ x) = ψ' x := fun x => by
    rw [← RingHom.comp_apply, ext_comp χ₀ h2]
  rw [key _ (by rw [hE]; exact h2), hE, hE]
  exact h1
end ModelDimension.Near
