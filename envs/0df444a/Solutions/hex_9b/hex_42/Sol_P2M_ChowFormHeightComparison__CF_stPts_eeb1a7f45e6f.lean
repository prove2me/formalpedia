-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_stPts_eeb1a7f45e6f
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:27.05597+00:00
-- url     : https://prove2.me/submissions/ba26f278-fbd0-499c-b858-9e0a8bb3cb68

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_f1.hex_ec.Thm_P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560
import Theorems.hex_e8.hex_3b.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_one_69b45adf29f3
import Theorems.hex_9d.hex_8d.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_ptIdeal_eq_92d561661b6c
import Theorems.hex_5a.hex_28.Thm_P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
import Theorems.hex_57.hex_80.Thm_P2M_ChowFormHeightComparison__CF_P_isProjPrime_e59e8bbdc149
import Theorems.hex_c1.hex_f6.Thm_P2M_ChowFormHeightComparison__CF_P_mem_iff_5ed921903b85
import Theorems.hex_e4.hex_07.Thm_P2M_ChowFormHeightComparison__CF_P_mem_iff_X_3e376ee72ee1
import Theorems.hex_5d.hex_f9.Thm_P2M_ChowFormHeightComparison__CF_P_qOf_generic_ce7f8ca6a9d7
import Theorems.hex_2c.hex_1e.Thm_P2M_ChowFormHeightComparison__CF_P_specializes_iff_ab303775f4b6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
namespace ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
variable [IsIntegral Z]
theorem exists_pt (hE : Emb p s) (W : Ideal (MvPolynomial (Fin m) R)) (hW : IsProjPrime W)
    (hle : ptIdeal p s (genericPoint Z) ≤ W) : ∃ z, ptIdeal p s z = W := by
  obtain ⟨k, hk⟩ := hW.isRelevant
  obtain ⟨t, h⟩ := exists_ch hE k
  have h1 := h.one hE.isLB
  have hη : genericPoint Z ∈ nonzeroLocus (s k) := (mem_iff_X hE k _).mpr fun hx => hk (hle hx)
  rw [h.ptIdeal_eq hE.isLB hη, qOf_generic] at hle
  obtain ⟨q, hq, hqW⟩ := ChowFormHeightComparison₂.CF.A.exists_eq_pr h.surj h1 hW.isPrime hW.isHomog hk hle
  let P : PrimeSpectrum Γ(Z, nonzeroLocus (s k)) := ⟨q, hq⟩
  have hmem : h.aff.fromSpec P ∈ nonzeroLocus (s k) := by
    rw [← SetLike.mem_coe, ← h.aff.range_fromSpec]
    exact ⟨P, rfl⟩
  refine ⟨h.aff.fromSpec P, ?_⟩
  rw [h.ptIdeal_eq hE.isLB hmem, ← hqW]
  congr 1
  have hinj : h.aff.primeIdealOf ⟨_, hmem⟩ = P :=
    h.aff.fromSpec.isOpenEmbedding.injective (h.aff.fromSpec_primeIdealOf ⟨_, hmem⟩)
  show (h.aff.primeIdealOf ⟨_, hmem⟩).asIdeal = q
  rw [hinj]
end ChowFormHeightComparison₂.CF.P
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
theorem solution : StPts := by
  exact fun _ _ _ _ _ _ _ _ hE =>
  ⟨P.isProjPrime hE, P.specializes_iff hE, P.exists_pt hE, fun _ _ hu => P.mem_iff hE hu⟩
