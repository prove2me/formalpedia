-- Prove2me | solution 1 for P2M_GlobalTheory_NL_CrystallineBase_res__one_iff_988df5ed9b12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:18:38.774486+00:00
-- url     : https://prove2.me/submissions/ed85ebf7-78b0-4212-b420-0828de48d44e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.NL.CrystallineBase
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) (n : ℕ)
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n) (g : ↥(GK K)) :
    W.resΓ g = 1 ↔ P.χQ (g : GQ l) = 1 := by
  have hres := W.χΓ_res g
  rw [P.PD_χ] at hres
  constructor
  · intro h1
    rw [h1, map_one, Units.val_one, map_one, eq_comm] at hres
    have : (P.χQ (g : GQ l) : ℚ_[l]) = 1 :=
      (algebraMap ℚ_[l] ↥LL.1).injective (by rw [hres, map_one])
    exact Units.ext this
  · intro h1
    rw [h1, Units.val_one, map_one] at hres
    have h2 : ((W.χΓ (W.resΓ g) : ↥(OL LL))) = 1 :=
      Subtype.val_injective (by change algebraMap ↥(OL LL) ↥LL.1 _ = algebraMap ↥(OL LL) ↥LL.1 1; rw [hres, map_one])
    exact W.χΓ_inj (by rw [map_one]; exact Units.ext h2)
end GlobalTheory.NL.CrystallineBase
