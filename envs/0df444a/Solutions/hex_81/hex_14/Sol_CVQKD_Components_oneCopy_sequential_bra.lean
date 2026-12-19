-- Prove2me | solution 1 for CVQKD.Components.oneCopy_sequential_bra
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:30.5995+00:00
-- url     : https://prove2.me/submissions/e094ab48-0599-490d-acf5-3d9052cf56d9

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section

section
/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

private theorem oneCopyBobSplit_optical_product (α β : Amplitudes (Fin 1)) (e : CanonicalCopy 1) :
    oneCopyBobSplit (eveProduct (opticalCoherent (packOneCopyAB α β)) e) =
      eveProduct (opticalCoherent β) (eveProduct (opticalCoherent α) e) := by
  apply lp.ext
  funext b
  apply lp.ext
  funext a
  apply lp.ext
  funext d
  simp only [oneCopyBobSplit_apply, eveProduct_apply, opticalCoherent_apply,
    opticalCoeff_packOneCopyAB, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring
end CVQKD.Components
end

/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (α β : Amplitudes (Fin 1))
    (ψ : EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1)) :
    eveBra (opticalCoherent α) (eveBra (opticalCoherent β) (oneCopyBobSplit ψ)) =
      eveBra (opticalCoherent (packOneCopyAB α β)) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← oneCopyBobSplit_optical_product, oneCopyBobSplit.inner_map_map]
