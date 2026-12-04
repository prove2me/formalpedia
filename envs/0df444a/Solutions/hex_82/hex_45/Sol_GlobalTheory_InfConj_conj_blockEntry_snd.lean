-- Prove2me | solution 1 for GlobalTheory.InfConj.conj_blockEntry_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:30.37459+00:00
-- url     : https://prove2.me/submissions/f791aff4-5daa-4347-9880-b3c48c001274

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_d9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjArchUnipotentMemNhdsOne
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology Filter
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.InfConj
namespace GlobalTheory.InfConj
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a r : ℕ) (x : GA E a)
    (P : BlockIx a r → Ad E) (hP : ∀ p, (P p).2 = 0) (i j : Fin a) :
    ((((x⁻¹ : GA E a) : Matrix (Fin a) (Fin a) (Ad E)) *
        GroundTheory.Automorphic.AutomorphicForm.blockEntry P * (x : Matrix (Fin a) (Fin a) (Ad E))) i j).2 = 0 := by
  let f : Matrix (Fin a) (Fin a) (Ad E) →+* Matrix (Fin a) (Fin a) (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E) :=
    (RingHom.snd (InfiniteAdeleRing E) (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E)).mapMatrix
  have hB : f (GroundTheory.Automorphic.AutomorphicForm.blockEntry P) = 0 := by
    refine Matrix.ext fun k l => ?_
    change (GroundTheory.Automorphic.AutomorphicForm.blockEntry P k l).2 = 0
    unfold GroundTheory.Automorphic.AutomorphicForm.blockEntry
    rw [Matrix.of_apply]
    split_ifs with h
    · exact hP _
    · rfl
  change f (((x⁻¹ : GA E a) : Matrix (Fin a) (Fin a) (Ad E)) *
        GroundTheory.Automorphic.AutomorphicForm.blockEntry P * (x : Matrix (Fin a) (Fin a) (Ad E))) i j = 0
  rw [map_mul, map_mul, hB, mul_zero, zero_mul]
  rfl
end GlobalTheory.InfConj
