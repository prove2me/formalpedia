-- Prove2me | solution 1 for GlobalTheory.StdFrames.exists_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:00:31.374777+00:00
-- url     : https://prove2.me/submissions/5e97847d-c25b-4d38-a033-32e8049184cd

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_43.hex_ab.Thm_GlobalTheory_StdFrames_exists_pow_mul_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_87.Thm_GlobalTheory_ExtendLineBundle_exists_pow_mul_mem
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_43.hex_21.Thm_GlobalTheory_NormSum_AdLattice_smul_mem_lat
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution {n N : ℕ} {b a : GL (Fin n) (Ef D)}
    (h : ∀ Q : Pl D.host.E, (N : 𝓞 D.host.E) ∉ Q.asIdeal → LeAt Q b a) :
    ∃ k : ℕ, ∀ l, k ≤ l → ∀ x ∈ GlobalTheory.NormSum.AdLattice.lat b,
      ((N ^ l : ℕ) : D.host.E) • x ∈ GlobalTheory.NormSum.AdLattice.lat a := by
  have h1 : ∀ p : Fin n × Fin n, ∃ k : ℕ, ∀ l, k ≤ l → ((N ^ l : ℕ) : Ef D) * (a⁻¹ * b).val p.1 p.2 ∈ OA D :=
    fun p => exists_pow_mul_mem _ fun Q hQ => h Q hQ p.1 p.2
  choose k hk using h1
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  refine ⟨K, fun l hl x hx => ?_⟩
  have h2 : ∀ i j, ((N ^ l : ℕ) : Ef D) * (a⁻¹ * b).val i j ∈ OA D :=
    fun i j => hk (i, j) l ((hK (Set.mem_range_self (i, j))).trans hl)
  exact GlobalTheory.NormSum.AdLattice.smul_mem_lat (g := b) (g' := a) (N ^ l) h2 hx
end GlobalTheory.StdFrames
