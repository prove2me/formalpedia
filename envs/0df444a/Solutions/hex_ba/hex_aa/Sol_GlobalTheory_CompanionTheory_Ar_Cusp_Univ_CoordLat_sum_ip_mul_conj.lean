-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Univ.CoordLat.sum_ip_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:35:40.743245+00:00
-- url     : https://prove2.me/submissions/2b9d89c9-aa9d-4798-b99a-08751febd36f

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_68.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsNormalizedRiemannLattice
import Theorems.hex_d4.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_CoordLat_ip_eq_ipLin
import Theorems.hex_35.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_CoordLat_conj_ip
import Theorems.hex_10.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_CoordLat_sum_ip_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.CoordLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : RiemLat E g Λ) (e : ι ≃ Fin g) (c : ι → Fin g → ℂ)
include e
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.CoordLat
theorem _root_.solution (hc : ∀ i i', R.ip (c i) (c i') = if i = i' then 1 else 0) (u v : Fin g → ℂ) :
    ∑ i, R.ip (c i) u * starRingEnd ℂ (R.ip (c i) v) = R.ip v u := by
  conv_rhs => rw [← sum_ip_smul R e c hc u]
  rw [ip_eq_ipLin, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← ip_eq_ipLin, conj_ip, smul_eq_mul]
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.CoordLat
