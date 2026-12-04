-- Prove2me | solution 1 for GlobalTheory.NL.CrystallineBase.pull_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:38:04.962678+00:00
-- url     : https://prove2.me/submissions/cc084dce-0b69-442a-952b-e2260b603376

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
import Theorems.hex_53.hex_0e.Thm_GlobalTheory_NL_CrystallineBase_eMap_cont
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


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
theorem _root_.solution {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL) (H : Subgroup ↥(GK K))
    (H' : Subgroup ↥(GK K')) (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ H)
    (c : ↥(latticeCocycles (resLat T H))) : ∃ c' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')),
      ∀ g, (c' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) g = (c : ↥H → T.V) (eMap hle H H' hm g) :=
  ⟨⟨fun g => (c : ↥H → T.V) (eMap hle H H' hm g),
    ⟨⟨c.2.1.1.comp (eMap_cont hle H H' hm), fun g g' => c.2.1.2 (eMap hle H H' hm g) (eMap hle H H' hm g')⟩, fun g _ => c.2.2 _ trivial⟩⟩,
    fun _ => rfl⟩
end GlobalTheory.NL.CrystallineBase
