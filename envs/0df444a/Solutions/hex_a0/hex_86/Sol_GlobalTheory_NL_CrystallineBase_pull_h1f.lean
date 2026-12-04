-- Prove2me | solution 1 for GlobalTheory.NL.CrystallineBase.pull_h1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:54:37.816791+00:00
-- url     : https://prove2.me/submissions/743801e5-fa84-4590-a17a-4a42fd8cc0d4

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
import Theorems.hex_93.hex_90.Thm_GlobalTheory_NL_CrystallineBase_pull_cocycle
import Theorems.hex_c7.hex_22.Thm_GlobalTheory_NL_CrystallineBase_pull_f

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
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.CrystallineBase
theorem _root_.solution (P : LocPrime l) {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL)
    (H : Subgroup ↥(GK K)) (H' : Subgroup ↥(GK K'))
    (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ H)
    (κ : LatticeCohomology (resLat T H)) (hκ : κ ∈ H1fSubmodule (P.PD K) H T) :
    ∃ (c : ↥(latticeCocycles (resLat T H))) (c' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H'))),
      (Submodule.Quotient.mk c : LatticeCohomology (resLat T H)) = κ ∧
      (Submodule.Quotient.mk c' : LatticeCohomology (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')) ∈ H1fSubmodule (P.PD K') H' (resLt (K := K) (K' := K') (LL := LL) hle T) ∧
      ∀ g, (c' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) g = (c : ↥H → T.V) (eMap hle H H' hm g) :=
  hκ.elim fun c hc => hc.1.2.2.elim fun x hx => (pull_cocycle hle T H H' hm c).elim fun c' hc' =>
    ⟨c, c', hc.2, ⟨c', ⟨c'.2, c'.2.1, x, pull_f P hle T H H' hm _ _ hc' x hx⟩, rfl⟩, hc'⟩
end GlobalTheory.NL.CrystallineBase
