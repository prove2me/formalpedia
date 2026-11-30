-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_global_family_zero_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:16:23.79189+00:00
-- url     : https://prove2.me/submissions/be0497c1-127c-43fe-a806-f877ca78c0f1

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_c9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WedgeDetNz
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Theorems.hex_3a.hex_6e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_zChoice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (S : Scal B) (T : ℕ) (Gc : ℝ)
    (hwt : SizeBoundsAlt.wtIter wadd wL (X.wF0 wL wF) (a0 D j T) = ka)
    (hS4 : ShortG X (X.wF0 wL wF) (X.Thc S.s0 (X.wF0 wL wF)) (Gc * (X.wF0 wL wF).size))
    (hM : X.Thc S.s0 (X.wF0 wL wF) ≤ B.Mlat j (X.wF0 wL wF)) :
    ∃ (rz : ℕ) (alz : Fin rz → Fin (WeightFamilies.dimY D j) → ℕ) (th0 : Fin rz → B.Cusp j (X.wF0 wL wF))
      (zc : Fin rz → ((Fin (WeightFamilies.dimY D j + 1) × Fin G0.N) →₀ ℕ) →₀ B.Cusp j ka),
      ({ G0 with rz := rz, alz := alz, th0 := th0, zc := zc } : GlobalFamilyData X ka wL wF).TiedZ S T Gc ∧
      ∀ la, InContainZ ({ G0 with rz := rz, alz := alz, th0 := th0, zc := zc } : GlobalFamilyData X ka wL wF) la S T := by
  obtain ⟨Sh, hSh, hspan, hshort⟩ := hS4
  obtain ⟨rz, alz, th0, zc, hal, hth, hzc, hdet, hin⟩ := exists_zChoice X ka wL wF T hwt G0.w Sh
  refine ⟨rz, alz, th0, zc, ⟨fun k => ⟨hSh (hth k), hM (hSh (hth k)), hshort _ (hth k), hal k⟩, hzc, hdet⟩, fun la => ?_⟩
  refine le_trans (Submodule.span_mono ?_) (hin la)
  rintro v ⟨al, θ, h1, -, h3⟩
  exact ⟨al, θ, h1, by rw [hspan]; trivial, h3⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
