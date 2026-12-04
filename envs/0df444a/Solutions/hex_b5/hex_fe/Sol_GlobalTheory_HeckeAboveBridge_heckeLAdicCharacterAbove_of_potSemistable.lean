-- Prove2me | solution 1 for GlobalTheory.HeckeAboveBridge.heckeLAdicCharacterAbove_of_potSemistable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:06.802929+00:00
-- url     : https://prove2.me/submissions/be09fa3d-2feb-4982-a732-9052296f12c9

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_88.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterCrystalline_5325d36d0d7c123f
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_25.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfIsNilpotentOfFinrankEqOne
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeLAdicCharacterAboveOfPublished
import Theorems.hex_81.hex_72.Thm_GlobalTheory_PotCrysRankOne_isPotCrystalline_of_deRham_character
import Theorems.hex_5c.hex_9a.Thm_GlobalTheory_Published_heckeLAdicCharacterAbove_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published
open GlobalTheory GlobalTheory.HeckeAboveBridge
namespace GlobalTheory.HeckeAboveBridge
theorem _root_.solution :
    HeckeLAdicCharacterDeRham → HeckeLAdicCharacterCrystalline → DeRhamPotSemistable →
      HeckeLAdicCharacterAbove := by
  intro hdR hcr hpst
  rw [heckeLAdicCharacterAbove_iff]
  intro E Ω _ _ _ _ _ l _ P AI hT ι art hart χ n μ hχ hμ hl w A hA O _ _ _ Bw hB
  have h1 := hdR E Ω l P AI hT ι art hart χ n μ hχ hμ hl w A hA O Bw hB
  exact ⟨h1.1, GlobalTheory.PotCrysRankOne.isPotCrystalline_of_deRham_character hpst E Ω l P AI hT μ hμ A O Bw hB h1.1,
    hcr E Ω l P AI hT ι art hart χ n μ hχ hμ hl w A hA O Bw hB, h1.2⟩
end GlobalTheory.HeckeAboveBridge
