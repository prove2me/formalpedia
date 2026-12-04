-- Prove2me | solution 1 for GlobalTheory.TopStep.TopEquiv.cp2Equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:51:34.70448+00:00
-- url     : https://prove2.me/submissions/90c12839-8db8-45a1-af3b-9342bd649ae9

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Theorems.hex_f1.hex_71.Thm_GlobalTheory_TopStep_k2top_tilTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
  (P : LevFam X.E X.K R.r Pr.vGs) (c : TopDepth R cst.M)
variable {W Ch sel mu cst L T b hY P c}
namespace GlobalTheory.TopStep
namespace TopEquiv
theorem _root_.solution (h : TopEquiv W Ch sel mu cst L T b hY P c) (hX : X.Ok) (hPr : Pr.Ok) (hm : R.m = m2 + 2) (hc : cst.Ok)
    (H : TilOk Pr sel mu u) (hT : TameFr T.top) : Cp2Equiv W Ch sel mu cst L T b hY P := by
  intro g g₁ p Y d
  have h1 := h g (tilEl H c.pos g₁ d) p Y (tilTop H d)
  rw [tilEl_rho] at h1
  have e1 := k2top_tilTop (Ch := Ch) hX hPr hm hc H hT p Y d
  have e2 := k2top_tilTop (Ch := Ch) hX hPr hm hc H hT (g • p) ((fun v => g.1.1 v) '' Y) (g₁ • d)
  rw [← tilEl_smul H c.pos g₁ d] at e2
  refine e2.symm.trans (h1.trans ?_)
  rw [e1]
  rfl
end TopEquiv
end GlobalTheory.TopStep
