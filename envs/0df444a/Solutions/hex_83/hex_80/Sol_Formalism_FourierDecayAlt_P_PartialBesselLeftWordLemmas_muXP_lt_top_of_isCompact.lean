-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.muXP_lt_top_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:04.880977+00:00
-- url     : https://prove2.me/submissions/c01580f4-b752-46b9-b251-4fb377aa2e3e

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_41.hex_c3.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_fmc_RC
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) {K : Set (PBQ.XP k p ρ)} (hK : IsCompact K) :
    PBQ.muXP Bj K < ⊤ := by
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarW
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bj.haarN
  have := Formalism.FourierDecayAlt.P.Dx2.SplitF.sf_RC (k := k) p ρ
  have := fmc_RC k p ρ
  have hK1 : IsCompact ((fun x : PBQ.XP k p ρ => x.1.1) '' K) := hK.image (continuous_fst.comp continuous_fst)
  have hK2 : IsCompact ((fun x : PBQ.XP k p ρ => x.1.2) '' K) := hK.image (continuous_snd.comp continuous_fst)
  have hK3 : IsCompact ((fun x : PBQ.XP k p ρ => x.2) '' K) := hK.image continuous_snd
  have hbox : K ⊆ (((fun x : PBQ.XP k p ρ => x.1.1) '' K) ×ˢ ((fun x : PBQ.XP k p ρ => x.1.2) '' K)) ×ˢ
      ((fun x : PBQ.XP k p ρ => x.2) '' K) :=
    fun x hx => ⟨⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, ⟨x, hx, rfl⟩⟩
  refine (measure_mono hbox).trans_lt ?_
  rw [PBQ.muXP, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (Bj.haarW.finite_compact _ hK1) (Bj.haarN.finite_compact _ hK2))
    hK3.measure_lt_top
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
