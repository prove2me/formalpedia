-- Prove2me | solution 1 for PositivityTheory.RgUd.CellE.expLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:29.482044+00:00
-- url     : https://prove2.me/submissions/102bfc01-ed78-4fa2-9b37-20d096142d63

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Theorems.hex_b5.hex_a4.Thm_PositivityTheory_RgUd_CellE_isGenericFor_factors
import Theorems.hex_6c.hex_ef.Thm_PositivityTheory_RgUd_CellE_quad_re
import Theorems.hex_63.hex_f4.Thm_PositivityTheory_RgUd_CellE_term_eq
import Theorems.hex_b8.hex_3c.Thm_PositivityTheory_RgUd_CellE_geom_bound
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_65.hex_ba.Thm_GlobalTheory_CentralExponent_exists_nabs_lt_one
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8b.hex_15.Thm_P2M_GlobalTheory_SmGL_isSmooth_prod__6cb49fe9213d
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GroundTheory.Automorphic.Whittaker
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellE
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellE
theorem _root_.solution : PositivityTheory.RgUd.BesselSum k → PositivityTheory.RgUd.OpenCell k → PositivityTheory.RgUd.ExpLow k := by
  intro hB hO r m V W _ _ _ _ A x ω s hr hm hAs hxs hgen hunit hω hωn
  obtain ⟨ψ, hc, h1, hψ⟩ := hgen
  obtain ⟨hA, hx⟩ := isGenericFor_factors k A x hAs hxs ψ hc h1 hψ
  obtain ⟨z, -, hz1⟩ := GlobalTheory.CentralExponent.exists_nabs_lt_one k
  have hz0 : 0 < nabs k z := GlobalTheory.SmGL.nabs_pos' k z
  obtain ⟨f, f₀, hf₀, i₀, hi⟩ := hO ψ hc h1 r m V W A x ω hAs hxs hA hx hω z hz1
  obtain ⟨Q, hh, hp, hker, hsum⟩ := hB ψ hc h1 (r + m) _ (prod₂ A x) (isSmooth_prod₂ A x) hunit
  have hq0 : 0 < (Q f₀ f₀).re := by
    have hne : Q f₀ f₀ ≠ 0 := fun e => hf₀ ((hker f₀).1 e)
    have him : (Q f₀ f₀).im = 0 := by
      have := congrArg Complex.im (hh f₀ f₀)
      rw [Complex.conj_im] at this
      linarith
    rcases (hp f₀).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm him) hne
  refine geom_bound (nabs k z) s m hm hz0 hz1 _ (hsum m hm (by omega) z hz1 f) _ hq0 i₀ fun i hi' => ?_
  rw [quad_re Q hh hp _ ((hker _).2 (hi i hi'))]
  exact term_eq (nabs k z) s hz0 r m i hr (ω z : ℂ) (hωn z) _
end PositivityTheory.RgUd.CellE
