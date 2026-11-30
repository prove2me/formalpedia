-- Prove2me | solution 1 for QEC.Coding.BDL26PairedDecoderPhase.coupling_protected_selected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:13:03.739023+00:00
-- url     : https://prove2.me/submissions/4c4980df-57c4-4ffc-956a-0c06b7dc9300

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
import Theorems.hex_1a.hex_c2.Thm_QEC_Coding_BDL26PairedDecoderPhase_protected_selected

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderPhase
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_27
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_28
namespace QEC.Coding.BDL26PairedDecoderPhase
theorem _root_.solution (A : Finset (Visible S n)) (q : Physical S (n + 2))
    (axis : CSSDaviesLocality.Axis) (logical : Binary (Physical S (n + 2)))
    (hlogical : (code S n).InBinaryNormalizer logical)
    (hx : ∀ s ∈ A, ∃ a, wordLinearMapTranspose (xSyndrome S (n + 2)) a =
      (residual S n s (CSSDaviesLocality.singlePauli q axis)).vector.xPart)
    (hz : ∀ s ∈ A, ∃ b, wordLinearMapTranspose (zSyndrome S (n + 2)) b =
      (residual S n s (CSSDaviesLocality.singlePauli q axis)).vector.zPart) :
    (BDL26CSSDaviesLocality.coupling S (n + 2) q axis * dressed S n logical -
      dressed S n logical * BDL26CSSDaviesLocality.coupling S (n + 2) q axis) *
        BDL26TwoSectorBadProjector.selected S (n + 2) A = 0 :=
  protected_selected S n A (CSSDaviesLocality.singlePauli q axis) logical hlogical hx hz
end QEC.Coding.BDL26PairedDecoderPhase
