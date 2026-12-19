-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.photonCompression_include
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:56.62768+00:00
-- url     : https://prove2.me/submissions/85ab9d88-19bd-498f-ae6e-3ae0906fc973

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression

noncomputable section

section
/-! Fixed isometric-copy compression. The discarded complement is sent to a
fixed state, on all trace-class inputs and with every finite retained register. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Operator ContinuousLinearMap

variable {Q H : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem crossMap_zero_left {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (B : H →L[ℂ] G) (T : TC H) :
    crossMap 0 B T = 0 := by
  apply Subtype.ext
  ext x
  simp [crossMap_val]

/-- Compression is the identity on every operator included from the fixed copy. -/
private theorem compression_include (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC Q) :
    compression i ζ (crossMap i.toContinuousLinearMap i.toContinuousLinearMap T) = T := by
  rw [compression_apply, crossMap_comp, crossMap_comp, i.adjoint_comp_self,
    crossMap_one, copyResidual_comp_inclusion, crossMap_zero_left, map_zero,
    zero_smul, add_zero]

section Retained
variable {L : Type*} [Fintype L]

end Retained

section Hermitian
open CVQKD.TraceClass.HermitianTC

variable {L : Type*} [Fintype L] [DecidableEq L]

end Hermitian

section Photon
open CVQKD.Fock CVQKD.Purification
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)
end Photon
end CVQKD.VirtualSymmetry
end

/-! Fixed isometric-copy compression. The discarded complement is sent to a
fixed state, on all trace-class inputs and with every finite retained register. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Operator ContinuousLinearMap
variable {Q H : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Fock CVQKD.Purification
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

theorem solution (T : TC (EuclideanSpace ℂ (CutoffIndex M K))) :
    photonCompression M K
      (crossMap (cutoffInclude M K).toContinuousLinearMap
        (cutoffInclude M K).toContinuousLinearMap T) = T :=
  compression_include _ _ T
