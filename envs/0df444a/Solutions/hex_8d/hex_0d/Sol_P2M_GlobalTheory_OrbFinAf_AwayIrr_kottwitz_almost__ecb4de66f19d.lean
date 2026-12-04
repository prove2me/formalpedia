-- Prove2me | solution 1 for P2M_GlobalTheory_OrbFinAf_AwayIrr_kottwitz_almost__ecb4de66f19d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:54:30.079612+00:00
-- url     : https://prove2.me/submissions/5a38804b-ac02-4e08-8ff4-4b4634e7cc3d

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_c2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrbitCentralizerAlmostAll
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMeanValueNonnegative
import Definitions.hex_19.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactCentralizerTranslate
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFinIrr
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointOfEventuallyIntegralLocaStatement
import Definitions.hex_e3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPointExtOfComponentsStatement
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompactsStatement
import Definitions.hex_9f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegralStatement
import Definitions.hex_68.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryAdelicComponentAtPlaceExplicitStatement
import Definitions.hex_56.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryPointsAtPlaceMulMemStatement
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlaceStatement
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExpStatement
import Definitions.hex_f4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarPreservesIntegrality
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsLocallyCompactStatement
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryPointsAtPlaceFstMemCompactStatement
import Definitions.hex_8f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRingStatement
import Definitions.hex_24.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHomStatement
import Definitions.hex_33.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrderCentralizerStable
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocalStatement
import Definitions.hex_3a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtFixedNearOneCommutativeCentralizerStatement
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
import Theorems.hex_73.hex_cf.Thm_P2M_GlobalTheory_OrbFinAf_AwayIrr_lattice__eed428162167
import Theorems.hex_27.hex_d6.Thm_P2M_GlobalTheory_OrbFinAf_AwayIrr_norm__611015858a34
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_31.hex_1b.Thm_GlobalTheory_OrbFinAf_KottAlmost_starT_starT
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_OrbFinAf_KottAlmost_step
import Theorems.hex_71.hex_a5.Thm_GlobalTheory_T_eventually_isIntegralInCompletedTensorBasis_mul_explicit
import Theorems.hex_49.hex_b9.Thm_GlobalTheory_T_star_preserves_integrality
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.AwayIrr
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.OrbFinAf.AwayIrr
theorem _root_.solution (G : HTGroup p) (y : G.Cˣ) (hdeg : (minpoly G.F (y : G.C)).natDegree = G.n)
    (hsep : (minpoly G.F (y : G.C)).Separable) (x : (AfP p ⊗[ℚ] G.C)ˣ) (g0 : ∀ v : AwayP p, Gv G v)
    (hg0 : ∀ v, ((g0 v : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 : (Qv v ⊗[ℚ] G.C)ˣ) = xV G x v * yV G y v * (xV G x v)⁻¹) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ g : Gv G v, g⁻¹ * g0 v * g ∈ IntV G v →
      ∃ c ∈ GlobalTheory.BCT.twCent (MonoidHom.id (Gv G v)) (g0 v), ∃ d ∈ IntV G v, g = c * d := by
  filter_upwards [GlobalTheory.T.eventually_isIntegralInCompletedTensorBasis_mul_explicit p G, GlobalTheory.T.star_preserves_integrality p G, lattice' G y hdeg hsep x, norm' G y hdeg hsep x g0 hg0]
    with v h1 h2 h3 h4
  intro g hg
  have h3' : ∀ g : (Qv v ⊗[ℚ] G.C)ˣ,
      IsIntV G v ((g⁻¹ * (g0 v : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 * g : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) →
      IsIntV G v ((g⁻¹ * ((g0 v : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1)⁻¹ * g : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) →
      ∃ e : (Qv v ⊗[ℚ] G.C)ˣ, e * (g0 v : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 = (g0 v : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 * e ∧
        IsIntV G v ((e⁻¹ * g : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) ∧
        IsIntV G v ((g⁻¹ * e : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) := by
    rw [hg0]; exact h3
  obtain ⟨c, hc, d, hd, hgd⟩ := GlobalTheory.OrbFinAf.KottAlmost.step (K := Qv v) (A := Qv v ⊗[ℚ] G.C)
    (starT G.star (Qv v)) (GlobalTheory.OrbFinAf.KottAlmost.starT_starT G (Qv v)) (IsIntV G v)
    (fun z => z ∈ v.1.adicCompletionIntegers ℚ) (one_mem _) h1 h2 (g0 v) h3' h4 g ⟨hg.1, hg.2.1⟩
  exact ⟨c, hc, d, hd, hgd⟩
end GlobalTheory.OrbFinAf.AwayIrr
