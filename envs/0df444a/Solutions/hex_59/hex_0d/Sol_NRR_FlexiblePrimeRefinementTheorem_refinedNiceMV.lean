-- Prove2me | solution 1 for NRR.FlexiblePrimeRefinementTheorem.refinedNiceMV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:52:38.691856+00:00
-- url     : https://prove2.me/submissions/1e26b1df-038d-4c6a-ad65-2a81cb08c6bc

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_61.hex_af.Def_NRR_PrimeRefinement_FlexibleCore
import Theorems.hex_cc.hex_d4.Thm_NRR_PrimeRefinementSeparator_zero_lifts_to_partition_witness


set_option autoImplicit true
open NRR
open Geometry
variable {p : Nat}
variable {K : Geometry.ConvexBody Plane} {A : Real}
open NRR.FlexiblePrimeRefinementTheorem
namespace NRR.FlexiblePrimeRefinementTheorem
theorem _root_.solution
    (H : FlexiblePrimeRefinementTheorem)
    (p : Nat) (hp : Nat.Prime p)
    (K : Geometry.ConvexBody Plane) (A : Real) (hA : 0 < A)
    [Nonempty (BodySpace K A)]
    (phi : NiceMV (BodySpace K (A / (p : Real)))) :
    ∃ psi : NiceMV (BodySpace K A),
      ∀ C : BodySpace K A, ∀ y : SignedInterval,
        psi.Zero C y →
          ∃ (M : PrimeConfigurationModel hp) (x : M.Point),
            ∃ W : EMP.VariableBody.Witness M.sites hA hp.pos (C, x),
              ∀ i : Fin p, phi.Zero (W.child i) y := by
  let S := Classical.choice (H p hp K A hA phi)
  refine ⟨S.certificate.toNiceMV, ?_⟩
  intro C y hy
  obtain ⟨x, W, hW⟩ := S.certificate.zero_lifts_to_partition_witness hy
  exact ⟨S.model, x, W, hW⟩
end NRR.FlexiblePrimeRefinementTheorem
