-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.ptool_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:34.693473+00:00
-- url     : https://prove2.me/submissions/f98978bb-310e-414f-8206-f9f29da221d5

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_4c.hex_6a.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_rep
import Theorems.hex_e5.hex_74.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_int_lat
import Theorems.hex_02.hex_5d.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_exists
import Theorems.hex_54.hex_d1.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_selfadj
import Theorems.hex_ff.hex_2d.Thm_P2M_Formalism_MainNotions_G_CountingStatementReduction_mem_bbSpec_one_iff__97a11cafc267
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (N r n : ℕ) (hn : 0 < n) (LL : ChainLetters N) (S : Set (Fin N))
    (φ : Fin n → Fin r) (hφ : Function.Injective φ) (e1 : ℕ)
    (he1 : N0 n * Nat.log p (2 * degIn LL.deg S + n - 1) ≤ e1) :
    PTool O p LL (subOps (KK O) (⟨LL.vec⟩ : Letters (Fin N)) S φ) e1 := by
  have hp : p.Prime := hG.1
  have : CharZero (KK O) := dvr_fraction_field_char_zero hp S0
  have hRep := subOps_rep (K := KK O) (⟨LL.vec⟩ : Letters (Fin N)) S φ hφ
  intro T
  refine ⟨subOps_exists D _ S φ hRep T, fun e he => ⟨fun F _ G _ => subOps_selfadj D _ S φ hRep T e he F G, ?_, ?_⟩⟩
  · intro F hF hFI
    exact ((subOps_int_lat D p n' O S0 hG N r n hn _ S φ hφ (fun lam => subOps_exists D _ S φ hRep {lam})
      LL.deg T e he e1 he1) F hF).1 hFI
  · intro F hF hFB
    rw [mem_bbSpec_one_iff' hp S0] at hFB ⊢
    exact ((subOps_int_lat D p n' O S0 hG N r n hn _ S φ hφ (fun lam => subOps_exists D _ S φ hRep {lam})
      LL.deg T e he e1 he1) F hF).2 hFB
end Formalism.MainNotions.G.CountingStatementReduction
