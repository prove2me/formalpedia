-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.heckeSet_base_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:14:36.950155+00:00
-- url     : https://prove2.me/submissions/8e53c2f7-dc92-4381-b2c7-c9ec7d2b13fe

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_54.hex_00.Thm_Formalism_L2_Col_DecoSet_heckeSet_nonempty_of_surj
import Theorems.hex_f3.hex_23.Thm_Formalism_L2_Col_redMap_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution [NeZero n] (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P)
    (hST : ∀ Q : ST, Q.1 ≠ P ∧ Q.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P) {i : ℕ}
    (hi : i ≤ n) : ((DecoSet.base E n ST SG).heckeSet P.asIdeal i).Nonempty :=
  DecoSet.heckeSet_nonempty_of_surj (DecoSet.base E n ST SG) P hne hST hSG (redMap (conjPrime₂ P) hi)
    (redMap_surjective (conjPrime₂ P) hi)
end DecoSet
end Formalism.L2.Col
