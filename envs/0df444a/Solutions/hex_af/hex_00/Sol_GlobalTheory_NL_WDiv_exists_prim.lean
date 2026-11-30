-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:44:00.286614+00:00
-- url     : https://prove2.me/submissions/f603112a-fb1e-40f6-a27d-4fde9251c974

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_ab.hex_25.Thm_GlobalTheory_NL_WDiv_root_integral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
namespace GlobalTheory.NL.WDiv
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) :
    ∃ μ : ↥(OL LL), IsPrimitiveRoot μ (l ^ s) := by
  have hp : l.Prime := Fact.out
  haveI : NeZero ((l ^ s : ℕ) : Om l) := ⟨by exact_mod_cast (pow_pos hp.pos s).ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) (l ^ s)
  have h1 : z ∈ Ks K s :=
    (le_sup_right : _ ≤ Ks K s) (IntermediateField.subset_adjoin _ _ hz.pow_eq_one)
  have h2 : z ∈ LL.1 := h.2.2.2 (Ks K s).val ⟨z, h1⟩
  have h3 : IsPrimitiveRoot (⟨z, h2⟩ : ↥LL.1) (l ^ s) :=
    IsPrimitiveRoot.of_map_of_injective (f := LL.1.val) hz Subtype.val_injective
  obtain ⟨μ, hμ⟩ := root_integral LL (pow_pos hp.pos s) h3.pow_eq_one
  exact ⟨μ, IsPrimitiveRoot.of_map_of_injective (f := algebraMap ↥(OL LL) ↥LL.1) (hμ ▸ h3)
    Subtype.val_injective⟩
end GlobalTheory.NL.WDiv
