-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.lat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:09.439964+00:00
-- url     : https://prove2.me/submissions/be12223c-4576-4646-bd8b-57aa4325cb41

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_66.hex_96.Thm_Formalism_MainNotions_G_CountingStatementReduction_mem_bbSpec_one_iff
import Theorems.hex_e3.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_formula_lattice_holds
import Theorems.hex_3c.hex_67.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_properties_hold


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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (S0 : UniformizedDVR p O)
    (hG : AdmissibleDVR p n' O) :
    CharZero (KK O) ∧ ∀ (N r : ℕ) (Lt : Letters (Fin N)),
      (∀ S : Set (Fin N), ∀ u ∈ UZgens (glOps (KK O) r Lt S),
        (∀ F ∈ IntPol O (Fin N × Fin r), u F ∈ IntPol O (Fin N × Fin r)) ∧
        ∀ F ∈ bbSpec O p (Fin N × Fin r) 1, u F ∈ bbSpec O p (Fin N × Fin r) 1) ∧
      ∀ d : Fin N → ℕ, (latticeMultidegreePart (IntPol O (Fin N × Fin r)) d).FG ∧
        MQ (K := KK O) (latticeMultidegreePart (IntPol O (Fin N × Fin r)) d) = ⊤ ∧
        (latticeMultidegreePart (bbSpec O p (Fin N × Fin r) 1) d).FG ∧
        MQ (K := KK O) (latticeMultidegreePart (bbSpec O p (Fin N × Fin r) 1) d) = ⊤ := by
  obtain ⟨hc, h⟩ := integral_formula_lattice_holds p n' O S0 hG
  refine ⟨hc, fun N r Lt => ?_⟩
  obtain ⟨-, h2, BBs, hBB, h3⟩ := h r (Fin N) Lt
  have hV := valuation_properties_hold hG.1 S0
  have hEq : bbSpec O p (Fin N × Fin r) 1 = BBs := by
    ext F
    rw [mem_bbSpec_one_iff hV, hBB]
  refine ⟨fun S u hu => ⟨(h2 S u hu).1, fun F hF => ?_⟩, fun d => ?_⟩
  · rw [mem_bbSpec_one_iff hV] at hF ⊢
    exact (h2 S u hu).2 F hF
  · rw [hEq]
    exact h3 d
end Formalism.MainNotions.G.CountingStatementReduction
