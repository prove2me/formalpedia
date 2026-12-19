-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShell.red_cusp_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:50:48.737587+00:00
-- url     : https://prove2.me/submissions/72bfb7e0-6414-4b28-a836-f7a4e1089058

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_1e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulusStatement
import Definitions.hex_e0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMirabolicInvariantPairingScalarStatement
import Definitions.hex_49.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivativeStatement
import Definitions.hex_32.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateUnipotentPairingSchwartzStatement
import Definitions.hex_93.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingIteratedDerivativeStatement
import Definitions.hex_75.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProductStatement
import Definitions.hex_6b.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacterStatement
import Definitions.hex_07.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FalseOfOpenParts
import Theorems.hex_b5.hex_70.Thm_GlobalTheory_CompanionTheory_BZShell_false_of_open_dual
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_1b.hex_f5.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_gcast
import Theorems.hex_36.hex_7d.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_iterN
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_prod
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_gres
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_LocalThetaGL_isIrreducible_twist
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_07.hex_a8.Thm_GlobalTheory_T_cuspidal_contragredient_central_character
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_T_invariant_pairing_iterated_derivative
import Theorems.hex_e2.hex_41.Thm_GlobalTheory_T_invariant_pairing_segment_product
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_T_schwartz_functions_embed_cuspidal_derivative
import Theorems.hex_c0.hex_9a.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_prod
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell
namespace GlobalTheory.CompanionTheory.BZShell
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (d : ℕ), 0 < d →
    ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
      ¬ (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)).IsIrreducible := by
  intro k _ _ _ _ d hd σ hc hirr
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨ψ, hψc, hψ1⟩ := GlobalTheory.LocGL.exists_continuous_addChar_ne_one k
  have hψc' : Continuous (ψ⁻¹ : AddChar k Circle) := by
    have : (⇑(ψ⁻¹ : AddChar k Circle)) = fun a => ψ (-a) := funext fun a => AddChar.inv_apply ψ a
    rw [this]
    exact hψc.comp continuous_neg
  have hψ1' : ψ⁻¹ ≠ 1 := inv_ne_one.2 hψ1
  obtain ⟨hci, hcc, -⟩ := GlobalTheory.T.cuspidal_contragredient_central_character m σ hc
  have hsm : ∀ s : ℝ, IsSmoothChar (absPow k (s : ℂ)) := fun s => GlobalTheory.LocGL.isSmoothChar_absPow _
  have hsA : IsSmooth ((gOf σ).tw 1).ρ := isSmooth_twist σ.smooth (hsm 1).detChar
  have hsB : IsSmooth (gOf σ).ρ := σ.smooth
  have hsA' : IsSmooth (gDual σ).ρ := isSmooth_contra _
  have hsB' : IsSmooth ((gDual σ).tw (-1)).ρ := isSmooth_twist (isSmooth_contra _) (hsm (-1)).detChar
  obtain ⟨B₀, hB₀, hn₀⟩ := GlobalTheory.T.invariant_pairing_segment_product m σ hc hirr
  obtain ⟨B, hB, hn⟩ := GlobalTheory.T.invariant_pairing_iterated_derivative ψ hψc hψ1 m _ _ (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_gcast _ (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_prod _ _))
    (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_gcast _ (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_prod _ _)) B₀ hB₀ hn₀
  obtain ⟨ι, hι, hιs, hιg, -⟩ := GlobalTheory.T.schwartz_functions_embed_cuspidal_derivative ψ hψc hψ1 m ((gOf σ).tw 1) (gOf σ) hsA hsB
    (GlobalTheory.LocGL.isIrreducible_twist σ.irr _) (GlobalTheory.LocGL.isCuspidal_twist hc (hsm 1))
  obtain ⟨ι', -, hιs', hιg', hr⟩ := GlobalTheory.T.schwartz_functions_embed_cuspidal_derivative ψ⁻¹ hψc' hψ1' m (gDual σ) ((gDual σ).tw (-1)) hsA' hsB' hci hcc
  exact false_of_open_dual m σ hc _ _ (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_iterN ψ⁻¹ m
    (isSmooth_gres (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_gcast _ (GlobalTheory.CompanionTheory.LeibOrd.Main.isSmooth_prod _ _))))
    B hB hn ι hι hιs hιg ι' hιs' hιg' hr
end GlobalTheory.CompanionTheory.BZShell
