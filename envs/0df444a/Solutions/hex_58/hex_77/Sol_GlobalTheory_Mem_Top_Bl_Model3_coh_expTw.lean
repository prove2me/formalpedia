-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model3.coh_expTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:01:12.094872+00:00
-- url     : https://prove2.me/submissions/ae1a39d0-0d17-44bd-929b-1ea61359e8e4

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_Mem_Top_Bl_Model3_resChar_eq_of_same
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
namespace GlobalTheory.Mem.Top.Bl.Model3
theorem _root_.solution (pl : Finset ℕ) (n : ℕ) (hc) (hr : ∀ p ∈ pl, ∃ z : B.LL, IsPrimitiveRoot z (p ^ n)) : Coh B (expTw B pl n hc) := by
  refine ⟨fun v v' h => ⟨rfl, ?_, rfl⟩, fun v => ?_⟩
  · show (if _ then n else 0) = if _ then n else 0
    rw [resChar_eq_of_same B v v' h]
  · show ∃ z : B.LL, IsPrimitiveRoot z (_ ^ (if B.places.resChar v ∈ pl then n else 0))
    split_ifs with h
    · exact hr _ h
    · exact ⟨1, by rw [pow_zero]; exact IsPrimitiveRoot.one⟩
end GlobalTheory.Mem.Top.Bl.Model3
