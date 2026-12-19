-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.WeilSphericalRecords.sphOfWit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:53:01.839403+00:00
-- url     : https://prove2.me/submissions/a496576f-bedd-4552-96e9-140285d1a8a6

import Definitions.hex_1d.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWit
import Definitions.hex_30.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_PowEqOneOfKills
import Definitions.hex_0c.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWitAlt
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_28.hex_85.Thm_GlobalTheory_Ord2_SrcForm_cont_of_kills
import Theorems.hex_2a.hex_3b.Thm_GlobalTheory_Ord2_SrcForm_isInv_tw
import Theorems.hex_1e.hex_5c.Thm_GlobalTheory_Ord2_TwDet_dt_tw
import Theorems.hex_db.hex_3f.Thm_GlobalTheory_Ord2_TwDet_killsMu_dvd
import Theorems.hex_9d.hex_db.Thm_GlobalTheory_Ord2_TwDet_killsMu_mul
import Theorems.hex_9a.hex_08.Thm_GlobalTheory_Ord2_TwDet_tw_cont
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_c3.hex_18.Thm_UpperTheory_GalN_V_AwV_tw
import Theorems.hex_c1.hex_e2.Thm_UpperTheory_GalN_V_Wit_tw
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.Win UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.WeilSphericalRecords UpperTheory.Zero.LLC
namespace UpperTheory.V.Z.Kato.WeilSphericalRecords
theorem _root_.solution :
    TwWit → LocQ → SphOfWit := by
  intro hT hL l _ hl2 Ω _ _ _ ι e he W hWc hWi hWd hwit M φ hM hφ A w κ hA hlw hfl hk π hreg hatt
  obtain ⟨N, hN, hWk⟩ := hWd
  have hMN : 0 < N * M := Nat.mul_pos hN hM
  have hVc : Continuous (tw W φ) := GlobalTheory.Ord2.TwDet.tw_cont hWc (GlobalTheory.Ord2.SrcForm.cont_of_kills hM hφ)
  have hVi : IsIrr (tw W φ) :=
    ⟨hWi.1, fun _ _ _ => trivial, fun U hU hi =>
      hWi.2.2 U hU fun g v hv => (GlobalTheory.Ord2.SrcForm.isInv_tw W φ U).1 hi g v hv⟩
  have hVd : ∃ K : ℕ, 1 ≤ K ∧ KillsMu K (GlobalTheory.Ord2.dt (tw W φ)) := by
    refine ⟨N * M, hMN, ?_⟩
    rw [GlobalTheory.Ord2.TwDet.dt_tw, pow_two]
    exact GlobalTheory.Ord2.TwDet.killsMu_mul
      (GlobalTheory.Ord2.TwDet.killsMu_mul (GlobalTheory.Ord2.TwDet.killsMu_dvd hφ (dvd_mul_left M N)) (GlobalTheory.Ord2.TwDet.killsMu_dvd hφ (dvd_mul_left M N)))
      (GlobalTheory.Ord2.TwDet.killsMu_dvd hWk (dvd_mul_right N M))
  exact (hL l hl2 Ω ι e he (tw W φ) π hVc hVi hVd hreg hatt w A κ hlw hA ⟨hfl, hk⟩
    (Or.inl (hT l Ω ι 2 W M φ hM hφ hwit))).1
end UpperTheory.V.Z.Kato.WeilSphericalRecords
