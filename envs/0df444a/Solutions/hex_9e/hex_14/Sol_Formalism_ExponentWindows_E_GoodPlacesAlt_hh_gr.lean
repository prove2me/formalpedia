-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.hh_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:30:07.550823+00:00
-- url     : https://prove2.me/submissions/1315c919-c2a7-45e4-8467-6313d295828e

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {u₁ : O} (hu : ∃ a : PowerSeries O, B.γ X = X * (C u₁ + X * a)) (h9 : L.P9)
    (c : ZMod n) (r : ℕ) {x : V} (hx : x ∈ L.N c) :
    L.γ c ((X : PowerSeries O) ^ r • x) - C (u₁ ^ r) • (X : PowerSeries O) ^ r • x ∈
      sm (X ^ (r + 1)) (L.N c) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨x', hx', hxx⟩ := mem_sm.1 (h9 c x hx)
  have hγx : L.γ c x = x + (X : PowerSeries O) • x' := by rw [hxx]; abel
  obtain ⟨b, hb⟩ : ∃ b, (C u₁ + X * a) ^ r = C (u₁ ^ r) + X * b := by
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (C u₁ + X * a) (C u₁) r
    refine ⟨a * d, ?_⟩
    rw [map_pow]
    linear_combination hd
  have : L.γ c ((X : PowerSeries O) ^ r • x) - C (u₁ ^ r) • (X : PowerSeries O) ^ r • x =
      (X : PowerSeries O) ^ (r + 1) • (b • x + C (u₁ ^ r) • x' + (X * b) • x') := by
    rw [L.γ_semi, map_pow, ha, mul_pow, hb, hγx]
    have e1 : (X : PowerSeries O) ^ r * (C (u₁ ^ r) + X * b) = C (u₁ ^ r) * X ^ r + X ^ (r + 1) * b := by
      ring
    have e2 : (X : PowerSeries O) ^ r * (C (u₁ ^ r) + X * b) * X =
        X ^ (r + 1) * C (u₁ ^ r) + X ^ (r + 1) * (X * b) := by ring
    rw [smul_add, smul_smul _ X, e2, e1, add_smul, add_smul, smul_add, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul]
    abel
  rw [this]
  exact smul_mem_sm _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
    (Submodule.smul_mem _ _ hx')) (Submodule.smul_mem _ _ hx'))
end Formalism.ExponentWindows.E.GoodPlacesAlt
