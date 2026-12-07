-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:55:59.219675+00:00
-- url     : https://prove2.me/submissions/1b1d7a23-13d0-402a-a04a-5ed83d6414b9

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_6a.hex_41.Thm_GlobalTheory_TrueGeo_SmallSec_valuation_lt_one_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_TrueGeo_ExtConj_valuation_lt_one_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_69.hex_6a.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_over
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.SmallSec
theorem _root_.solution (K : Type) [Field K] [Algebra F K] [Module.Finite F K] (O : ValuationSubring K)
    (v : HeightOneSpectrum (𝓞 F)) (e : Ext v)
    (h : ∀ x : 𝓞 F, O.valuation (algebraMap F K (x : F)) < 1 ↔ x ∈ v.asIdeal) :
    ∃ ψ : K →ₐ[F] AlgebraicClosure F, (∀ x ∈ O, e.w (ψ x) ≤ 1) ∧
      ∀ x, O.valuation x < 1 → e.w (ψ x) < 1 := by
  let ι : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing ((ι : K →+* AlgebraicClosure F).comp O.subtype)
  have hOF : ∀ x : 𝓞 F, algebraMap F K (x : F) ∈ O := fun x =>
    ReciprocityTheory.Gal.mem_of_isIntegral_int O (x.isIntegral_coe.map (algebraMap F K).toIntAlgHom)
  have key : ∀ x : O, A.valuation (ι x) < 1 ↔ O.valuation x < 1 := fun x => by
    rw [← O.valuation_lt_one_iff]
    refine (A.valuation_lt_one_iff ⟨_, hA x⟩).symm.trans ?_
    exact not_congr (isUnit_map_iff (((ι : K →+* AlgebraicClosure F).comp O.subtype).codRestrict A.toSubring hA) x)
  obtain ⟨g, hg⟩ := ReciprocityTheory.Gal.exists_smul_eq_of_over (F := F) (A := A) (A' := e.O) (v := v)
    (fun x => by rw [← h, ← key ⟨_, hOF x⟩, ι.commutes])
    (fun x => by
      rw [valuation_lt_one_iff, e.w_alg]
      exact v.adicAbv_coe_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) x)
  have hm : ∀ x, g x ∈ e.O ↔ x ∈ A := fun x => by
    rw [← hg]; exact ValuationSubring.smul_mem_pointwise_smul_iff
  refine ⟨(g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι, fun x hx => (e.mem_O _).1 ((hm _).2 (hA ⟨x, hx⟩)), fun x hx => ?_⟩
  have hxO : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have := (key ⟨x, hxO⟩).2 hx
  rw [← valuation_lt_one_iff]
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
  refine this.imp (fun h0 => ?_) fun h1 h2 => h1 ((hm _).1 ?_)
  · change g (ι x) = 0
    rw [h0, map_zero]
  · rw [map_inv₀]; exact h2
end GlobalTheory.TrueGeo.SmallSec
