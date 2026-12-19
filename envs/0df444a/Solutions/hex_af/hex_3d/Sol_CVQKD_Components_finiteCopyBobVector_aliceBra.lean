-- Prove2me | solution 1 for CVQKD.Components.finiteCopyBobVector_aliceBra
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:15.223854+00:00
-- url     : https://prove2.me/submissions/41f16615-198f-4480-9fc5-789d224ca317

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
/-! The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

private theorem finiteCopyBobSplit_optical_product (α β : Amplitudes (Fin n)) (e : CanonicalCopy n) :
    finiteCopyBobSplit n (eveProduct (opticalCoherent (packFiniteCopyAB n α β)) e) =
      eveProduct (opticalCoherent β) (eveProduct (opticalCoherent α) e) := by
  apply lp.ext
  funext b
  apply lp.ext
  funext a
  apply lp.ext
  funext d
  simp only [finiteCopyBobSplit_apply, eveProduct_apply, opticalCoherent_apply,
    opticalCoeff_packFiniteCopyAB n, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem finiteCopy_sequential_bra (α β : Amplitudes (Fin n))
    (ψ : EveSpace (Occupation (ABModes n)) (CanonicalCopy n)) :
    eveBra (opticalCoherent α) (eveBra (opticalCoherent β) (finiteCopyBobSplit n ψ)) =
      eveBra (opticalCoherent (packFiniteCopyAB n α β)) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← finiteCopyBobSplit_optical_product n, (finiteCopyBobSplit n).inner_map_map]
end CVQKD.Components
end

/-! The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (Λ : ParameterMatrix) (x y : Outcome n) :
    eveBra (opticalCoherent x) (finiteCopyBobVector n Λ y) = retainedVector n Λ (x,y) := by
  rw [finiteCopyBobVector, finiteCopy_sequential_bra n, ← recordAmplitude_eq_pack n]
  rfl
