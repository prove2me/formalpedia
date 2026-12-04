-- Prove2me | solution 1 for GroundTheory.Global.Artin.dedekindZeta_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:02.632016+00:00
-- url     : https://prove2.me/submissions/f7efd577-b685-4ca5-82bb-134dd0465d37

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
namespace GroundTheory.Global.Artin
theorem _root_.solution {F F' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']
    (e : F ≃+* F') : dedekindZeta F = dedekindZeta F' := by
  set f := RingOfIntegers.mapRingEquiv e
  funext s
  unfold dedekindZeta
  congr 1
  funext n
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Ideal.relIsoOfBijective f.symm.toRingHom f.symm.bijective).toEquiv fun I ↦ ?_)
  change Ideal.absNorm I = n ↔ Ideal.absNorm (I.comap f.symm.toRingHom) = n
  have h : Ideal.absNorm (I.comap f.symm.toRingHom) = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (I.comap f.symm.toRingHom) f
      (by rw [Ideal.map_comap_of_equiv]; rfl)).toEquiv.symm
  rw [h]
end GroundTheory.Global.Artin
