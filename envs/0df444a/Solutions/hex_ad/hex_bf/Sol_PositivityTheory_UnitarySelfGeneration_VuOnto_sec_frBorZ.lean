-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.VuOnto.sec_frBorZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:52.778747+00:00
-- url     : https://prove2.me/submissions/67843ba0-a33c-407e-9809-fec4fa71533b

import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Definitions.hex_e1.hex_0a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
import Theorems.hex_08.hex_ce.Thm_PositivityTheory_UnitarySelfGeneration_VuOnto_isSec_mul
import Theorems.hex_f9.hex_e8.Thm_DifferentiableLines_chr_add
import Theorems.hex_6c.hex_e5.Thm_DifferentiableLines_chr_ne_zero
import Theorems.hex_10.hex_ae.Thm_DifferentiableLines_evR_frBor
import Theorems.hex_dc.hex_f9.Thm_DifferentiableLines_rdU_eq
import Theorems.hex_fc.hex_67.Thm_DifferentiableLines_sec_frBor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_FlagTan_evR_frBor
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_FrameEval_evR_frBor
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_3e.hex_41.Thm_GlobalTheory_SS_WtRat_chr_add
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt DifferentiableLines
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.VuOnto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology
namespace PositivityTheory.UnitarySelfGeneration.VuOnto
theorem _root_.solution {V : Unf Xo c σ r} (hU : IsUnf V) {e : Ix D → ℤ} {k : V.Comp}
    {la : ReciprocityTheory.ChartRestriction.G.FD.Wt (V.X k).Ψ r} (hT : Tw V e k la) {P : Frame (V.X k).Ψ r → ℂ} (hP : (V.X k).IsSec la P)
    {x x' : (V.X k).dom} {t : Ix D → (CAt σ)ˣ} (ht : FrBor t (V.un k x) (V.un k x')) :
    P x'.1 = chr e t * P x.1 := by
  obtain ⟨a, a₀, n, n₀, g, hD, hN, hD₀, hg, he, hl, hg0⟩ := hT (V.un k x)
  have hPg := isSec_mul hP (hU.2.2.2.2.1 a₀ n₀ hD₀ g hg k)
  rw [← hl] at hPg
  have h1 : P x'.1 * rdU V g k x'.1 = chr (fun i => (ex D a n i : ℤ)) t * (P x.1 * rdU V g k x.1) :=
    sec_frBor hU hD hN hPg ht
  rw [rdU_eq, rdU_eq, DifferentiableLines.evR_frBor hg ht, he, chr_add] at h1
  refine mul_right_cancel₀ (mul_ne_zero (chr_ne_zero (fun i => (ex D a₀ n₀ i : ℤ)) t)
    (show toC (evR Xo c g (V.un k x)) ≠ 0 from hg0)) ?_
  rw [h1]
  ring
end PositivityTheory.UnitarySelfGeneration.VuOnto
