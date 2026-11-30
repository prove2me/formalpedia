-- Prove2me | solution 1 for PositivityTheory.Xgn.A_fam_good2.gens_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:02.837879+00:00
-- url     : https://prove2.me/submissions/78063e0b-4309-4b9e-b583-a58e329219aa

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_de.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelBundlesStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_49.hex_62.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamConstr
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_c2.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
import Theorems.hex_38.hex_ae.Thm_PositivityTheory_Xgn_A_fam_good2_gens
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_fam_good2
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
variable {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
  (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (hR : IsNoetherianRing R) (p : ℕ) (w : Ω)
  (χ : Sg → F → Ω) (hχ : CharData R p w χ) (hB : D.Base R p w)
include hR hχ hB
namespace PositivityTheory.Xgn.A_fam_good2
theorem _root_.solution (τ : Sg) (hst : ∀ a ∈ R, ∀ v ∈ D.imH R p τ (χ τ), a • v ∈ D.imH R p τ (χ τ)) :
    ∃ S : Finset (Fin (s τ) → Ω), D.imH R p τ (χ τ) = spanOver R (S : Set (Fin (s τ) → Ω)) ∧
      Submodule.span Ω (S : Set (Fin (s τ) → Ω)) = ⊤ := by
  have hw : w ≠ 0 := by
    obtain ⟨hp, -, ⟨c, -, hc⟩, -⟩ := hχ
    rintro rfl
    exact hp (by simpa using hc)
  refine gens R hR (hB.free τ).2.2.2 (w⁻¹ • LinearMap.id) (fun v => ⟨w • v, inv_smul_smul₀ hw v⟩) _ hst
    ?_ hw fun e he => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨w • v.2, ((hB.del τ).2.1 _).1 ⟨v.1, hv.1⟩, inv_smul_smul₀ hw _⟩
  · exact ⟨(0, e), ⟨((hB.del τ).2.2.1 e).2 he, zero_mem _, trivial⟩, (smul_inv_smul₀ hw e).symm⟩
end PositivityTheory.Xgn.A_fam_good2
