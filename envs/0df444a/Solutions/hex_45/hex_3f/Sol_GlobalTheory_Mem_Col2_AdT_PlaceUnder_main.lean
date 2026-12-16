-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.PlaceUnder.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:31:13.443482+00:00
-- url     : https://prove2.me/submissions/39a79ee7-a9e7-4a16-831d-e9051d92786f

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedGLEqOneOfLqPrinc
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_64.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarNe
import Theorems.hex_ad.hex_56.Thm_GlobalTheory_Mem_Col2_AdT_PlaceUnder_exists_star_ne
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_ef.hex_fa.Thm_GlobalTheory_Mem_Col2_under_eq_iff
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_71.hex_e4.Thm_GlobalTheory_TopStepPrimes_primes_top_ok
import Theorems.hex_cb.hex_70.Thm_GlobalTheory_TwU_mem_seamP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.PlaceUnder
namespace GlobalTheory.Mem.Col2.AdT.PlaceUnder
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (a : I.ι) (P : SBof I a), P.1 ∈ I.Q a → ∃ v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F), Formalism.L2.Col.IsOver v (GlobalTheory.TwU.seamP (sm I l Z) P.1) ∧ ∀ P' : SBof I a, P' ≠ P → ¬ Formalism.L2.Col.IsOver v (GlobalTheory.TwU.seamP (sm I l Z) P'.1) := by
  classical
  intro B X I hI _ l Z a P _
  have hseam : ∀ Q : HeightOneSpectrum (𝓞 B.fields.E), GlobalTheory.TwU.seamP (sm I l Z) Q = Q := by
    intro Q
    ext x
    exact GlobalTheory.TwU.mem_seamP (sm I l Z) Q x
  obtain ⟨hX, -, -⟩ := base_fields_primes_ok B X
  have hc := (GlobalTheory.TopStepPrimes.primes_top_ok hI B.u₀ a).2.1
  refine ⟨HeightOneSpectrum.under (𝓞 (I.rec7 l Z).host.F) (GlobalTheory.TwU.seamP (sm I l Z) P.1), rfl, fun P' hne hov => ?_⟩
  rw [hseam, hseam] at hov
  have hu : P'.1.under (𝓞 B.fields.F) = P.1.under (𝓞 B.fields.F) := HeightOneSpectrum.ext (Eq.symm hov)
  rcases (GlobalTheory.NormOneUnit.under_eq_iff hX.star_F hX.rankE (exists_star_ne hX) P.1 P'.1).1 hu with h | h
  · exact hne (Subtype.ext h)
  · exact hc P.1 (Finset.mem_union_right _ P.2) (h ▸ Finset.mem_union_right _ P'.2)
end GlobalTheory.Mem.Col2.AdT.PlaceUnder
