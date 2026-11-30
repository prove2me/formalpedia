-- Prove2me | solution 1 for GlobalTheory.EtC.TrGal.along_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:03:28.290196+00:00
-- url     : https://prove2.me/submissions/7c09ce1f-d8af-4aaa-84ec-57a0a28503e9

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFiniteEtaleGaloisCoverLadic
import Theorems.hex_15.hex_40.Thm_GlobalTheory_EtC_TrDeg_along_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TrGal
open GlobalTheory.EtC.Tr GlobalTheory.EtC.TrDeg
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.TrGal
theorem _root_.solution {X Y : Scheme.{0}} (F : Shv R) (n : ℤ) {ι : Type} (s : Finset ι) (t : ι → (freeSch R X ⟶ freeSch R Y))
    (x : H R (sch.obj Y) F n) : along R F n (∑ j ∈ s, t j) x = ∑ j ∈ s, along R F n (t j) x :=
  map_sum (AddMonoidHom.mk' (fun u : freeSch R X ⟶ freeSch R Y => along R F n u x) (fun u v => along_add R F n u v x)) t s
end GlobalTheory.EtC.TrGal
