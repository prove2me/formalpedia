-- Prove2me | solution 1 for QseriesFormalization.Ch10.BCoeff_eq_atom_sums
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:13.242224+00:00
-- url     : https://prove2.me/submissions/7c8beaa9-f8f0-4879-8120-031d862f989d

import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (N : Nat) :
    BCoeff N =
      (AAtoms N).sum AAtomWeight + (DAtoms N).sum DAtomWeight := by
  unfold BCoeff ACoeff DCoeff AAtoms DAtoms AAtomWeight DAtomWeight
  ring
end QseriesFormalization.Ch10
