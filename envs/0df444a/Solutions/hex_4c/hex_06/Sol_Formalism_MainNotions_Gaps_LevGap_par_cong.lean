-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.par_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:17.141464+00:00
-- url     : https://prove2.me/submissions/1afad0da-bc60-4892-9ccd-d8916e7d2d36

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_8a.hex_e6.Thm_Formalism_MainNotions_Gaps_LevGap_exists_nat_smul_mem
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_6c.hex_62.Thm_Formalism_MainNotions_Gaps_LevGap_cong_levelVL
import Theorems.hex_06.hex_64.Thm_Formalism_MainNotions_Gaps_LevGap_lb_int
import Theorems.hex_5d.hex_46.Thm_Formalism_MainNotions_Gaps_LevGap_cong_stabFun
import Theorems.hex_7d.hex_d0.Thm_Formalism_MainNotions_Gaps_LevGap_cong_iw
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {d : ℕ} (hL : P.LbOK d) (hT : P.T ≠ 0) (hg : ∀ i, P.gp i ≠ 0) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (S : P.Splits) (v : HeightOneSpectrum (𝓞 F)),
      ∀ g ∈ UPts P.σ P.J (v.adicCompletion F), CongAt v c g → CongAt v c g⁻¹ → g ∈ P.Uloc S v := by
  obtain ⟨N, hN0, hN⟩ := exists_nat_smul_mem P.Lb hL.span
  refine ⟨N * P.T * (P.gp 0 * P.gp 1),
    mul_ne_zero (mul_ne_zero hN0 hT) (mul_ne_zero (hg 0) (hg 1)), fun S v g hU h h' => ?_⟩
  have d1 : N ∣ N * P.T * (P.gp 0 * P.gp 1) := Dvd.dvd.mul_right (Dvd.intro _ rfl) _
  have d2 : N * P.T ∣ N * P.T * (P.gp 0 * P.gp 1) := Dvd.intro _ rfl
  have d3 : P.gp 0 ∣ N * P.T * (P.gp 0 * P.gp 1) := Dvd.dvd.mul_left (Dvd.intro _ rfl) _
  have d4 : P.gp 1 ∣ N * P.T * (P.gp 0 * P.gp 1) := Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _
  have hlev : g ∈ levelVL P.σ P.J v P.Lb :=
    cong_levelVL v P.σ P.J P.Lb N hN (lb_int P) g hU (CongAt.mono v d1 h) (CongAt.mono v d1 h')
  unfold Par.Uloc
  split_ifs with hTv h0 h1
  · exact ⟨hlev, cong_stabFun P v hL hT N hN g (CongAt.mono v d2 h) (CongAt.mono v d2 h')⟩
  · exact cong_iw P v _ h0 g hU (CongAt.mono v d3 h) (CongAt.mono v d3 h')
  · exact cong_iw P v _ h1 g hU (CongAt.mono v d4 h) (CongAt.mono v d4 h')
  · exact hlev
end Formalism.MainNotions.Gaps.LevGap
