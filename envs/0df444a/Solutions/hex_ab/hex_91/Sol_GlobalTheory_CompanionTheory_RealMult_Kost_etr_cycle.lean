-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.Kost.etr_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:40:16.291417+00:00
-- url     : https://prove2.me/submissions/bade4194-9622-45f2-a340-f0710b990bb1

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
import Definitions.hex_20.hex_d0.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantCompactSpan
import Definitions.hex_9c.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPowEqZero
import Definitions.hex_3e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsDetermineMultiset
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfMapEq
import Theorems.hex_7d.hex_ed.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_trHC
import Theorems.hex_82.hex_18.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_evK_etr
import Theorems.hex_82.hex_ec.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_glRel_of_k
import Theorems.hex_c7.hex_57.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_k_of_glRel
import Theorems.hex_4c.hex_7d.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_evd_wt
import Theorems.hex_fc.hex_17.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_ref_all
import Theorems.hex_60.hex_17.Thm_CompanionTheory_D_LK_hGenCO
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1a.hex_9f.Thm_Formalism_REAL_etrCentral
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Kost
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open CompanionTheory.D.LK (Pos Cn Sup Wt bd lift allT Ft InN ev evK evd Ref wt cpt om)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open Formalism.REAL (GlRel KHighest IsWeight etr)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RealMult.Kost
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (m j : ℕ) (τ : Fin n → ℝ) (z : Cn n V)
    (hz : Sup (allT n) ∅ j z) (hw : Wt (allT n) E τ z) (hb : bd (allT n) E z = 0) :
    ∃ w : Cn n V, Sup (allT n) ∅ (j + 1) w ∧
      lift n (etr E m) z - GlobalTheory.Dec.gelfVal (chiOf τ) m • z = bd (allT n) E w := by
  obtain ⟨b, hN, hv⟩ := trHC n m
  obtain ⟨w, hw1, hw2⟩ := CompanionTheory.D.LK.hGenCO n (allT n) (allT n) (etr (xl n) m) b (fun _ _ _ => rfl)
    (fun V _ _ E hK => by
      have hG := glRel_of_k hK
      refine ⟨fun i _ => ?_, fun x => ?_⟩
      · rw [evK_etr]
        exact (Formalism.REAL.etrCentral _ n E hG m _ _).symm
      · rw [evK_etr]
        exact hN V E hG x) V E (k_of_glRel hE) ∅ j z hz (ref_all z) hb
  refine ⟨w, hw1, ?_⟩
  rw [evK_etr, evd_wt E τ z hw b, hv τ] at hw2
  exact hw2
end GlobalTheory.CompanionTheory.RealMult.Kost
