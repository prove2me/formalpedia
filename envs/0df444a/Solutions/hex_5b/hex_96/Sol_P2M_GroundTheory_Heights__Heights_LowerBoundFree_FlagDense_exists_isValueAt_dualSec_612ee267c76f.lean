-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_isValueAt_dualSec_612ee267c76f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:17.587434+00:00
-- url     : https://prove2.me/submissions/41028ab2-5d5e-446f-a21f-d3a579d1c174

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
import Theorems.hex_94.hex_66.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_exists_pow_smul_mem_93c7fd585005
import Theorems.hex_90.hex_00.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_isValueAt_of_pow_mul_mem_aa197e5832ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
theorem _root_.solution {c : (k : K) → ι k} {W : ChartBundle ℤ (segreCoord y) N E} {bt : K → ℤ}
    {r : ℕ} {φ : E [⋀^Fin r]→ₗ[Ω] Ω} (hφ : IndefiniteRowSideFullHecke.LowerBoundFree.IsDualSectionOver y W c bt φ) {f : Ω}
    {b : Fin N → E} (hfr : IsFrameOver y W c f b) (hzP : z ∈ mcPts (mCoordIdeal y))
    (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) (hf : IsUnitAt y f z) (q : Fin r → Fin N) :
    ∃ v, IsValueAt y (φ (b ∘ q) * IndefiniteRowSideFullHecke.LowerBoundFree.twistFactor y c bt) z v := by
  choose n hn using exists_pow_smul_mem hfr
  have hmem := hφ (fun a => f ^ n (q a) • b (q a)) (fun a => hn (q a))
  have e : φ (fun a => f ^ n (q a) • b (q a)) = f ^ (∑ a, n (q a)) * φ (b ∘ q) := by
    rw [show (fun a => f ^ n (q a) • b (q a)) = fun a => f ^ n (q a) • (b ∘ q) a from rfl,
      AlternatingMap.map_smul_univ, smul_eq_mul, Finset.prod_pow_eq_pow_sum]
  rw [e, mul_assoc] at hmem
  exact exists_isValueAt_of_pow_mul_mem hzP hfr.1 hz hf hmem
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
