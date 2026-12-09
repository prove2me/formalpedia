-- Prove2me | solution 3 for PPSLattice.corollary_4_30
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T03:21:14.268055+00:00
-- url     : https://prove2.me/submissions/ec3cc800-910c-4a6e-b6a2-cd3a281128f4

import Theorems.hex_4e.hex_09.Thm_PPSLattice_corollary_4_30_of_native_and_primitives
import Theorems.hex_08.hex_60.Thm_PPSLattice_seprf_exists_from_lwe
import Theorems.hex_04.hex_28.Thm_PPSLattice_fixed_expansion_of_lwe
import Theorems.hex_24.hex_29.Thm_PPSLattice_UniformPRF_prfExists_of_expansion
import Theorems.hex_a7.hex_f7.Thm_PPSLattice_pointAndPermuteGarb_game_of_uniformPRF
import Theorems.hex_0d.hex_0b.Thm_PPSLattice_pointAndPermuteGarb_uniform_runtime
import Theorems.hex_4b.hex_1d.Thm_PPSLattice_pointAndPermuteGarb_isBlind_of_security
import Theorems.hex_23.hex_49.Thm_PPSLattice_blind_garb_exists_of_public_parameters
import Theorems.hex_7a.hex_01.Thm_PPSLattice_pps_seprf_endpoint_negligible
import Theorems.hex_ae.hex_e1.Thm_PPSLattice_FiniteCoins_pps_hybrid34_negligible
import Theorems.hex_ef.hex_df.Thm_PPSLattice_pps_hybrid5_hybrid6_negligible

open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem solution (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hreg : LWERegime ε q χ) (hLWE : LWEHard q χ) :
    ∃ E : PPS, E.Efficient ∧ E.Correct ∧ E.FullyCompact ∧ E.ModeInd ∧ E.PayloadHiding ∧
      E.PkUniform := by
  apply corollary_4_30_of_native_and_primitives ε q χ hε hε2 hreg hLWE
  · obtain ⟨F, hFe, hFs, _⟩ := seprf_exists_from_lwe hε hreg hLWE
    obtain ⟨g, hgTime, hgSecure⟩ := fixed_expansion_of_lwe hε hreg hLWE
    obtain ⟨J, hJTime, hJSecure⟩ := UniformPRF.prfExists_of_expansion g hgTime hgSecure
    have hPublicTime := pointAndPermuteGarb_uniform_runtime J hJTime
    have hPublicBlind := pointAndPermuteGarb_isBlind_of_security J
      (pointAndPermuteGarb_game_of_uniformPRF J hJTime hJSecure)
    obtain ⟨G, hGe, hGb⟩ := blind_garb_exists_of_public_parameters
      ⟨GarbRows.publicScheme J, hPublicTime, hPublicBlind⟩
    exact ⟨F, hFe, hFs, G, hGe, hGb⟩
  · intro P c hP _ hPLWE K sC hK H hHe _ F hFe hF G hGe hG
    refine ⟨?_, ?_, ?_⟩
    · intro payload secret A hA
      exact pps_seprf_endpoint_negligible P c hP K sC hK H hHe F hFe hF G hGe hG payload secret A hA
    · intro payload A hA
      exact FiniteCoins.pps_hybrid34_negligible P c hP K sC hK H hHe F hFe G hGe hG payload A hA
    · intro payload A hA
      exact pps_hybrid5_hybrid6_negligible P c hP hPLWE K sC hK H hHe F G hFe hGe hG payload A hA
