-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.gaussSum_pow_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:05.553819+00:00
-- url     : https://prove2.me/submissions/6e4fdd10-78d8-4ddb-9b52-61cf57b8a125

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
import Theorems.hex_14.hex_1f.Thm_DiscreteGroups_sglob_Stick_psi_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution (χ : MulChar k A) : gaussSum (χ ^ p) D.ψ = gaussSum χ D.ψ := by
  have : CharP k p := (Algebra.charP_iff (ZMod p) k p).1 inferInstance
  unfold gaussSum
  refine Fintype.sum_bijective (fun x : k => x ^ p) (frobeniusEquiv k p).bijective _ _ ?_
  intro x
  rw [MulChar.pow_apply' χ (Fact.out : p.Prime).ne_zero, map_pow]
  congr 1
  exact (psi_pow p k D.ζ D.prim.pow_eq_one x).symm
end DiscreteGroups.sglob.Stick.GSDatum
