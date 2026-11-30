-- Prove2me | solution 1 for GlobalTheory.SUFrame.mem_intA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:27:59.902936+00:00
-- url     : https://prove2.me/submissions/8c573a6d-0a22-4911-b307-d7f3284f8ca4

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_bd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfieldStatement
import Definitions.hex_91.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.SUFrame
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v ⊗[F] E) :
    y ∈ intA (E := E) v ↔ y ∈ GlobalTheory.AdelicU.intLoc F E v := by
  constructor
  · intro hy
    exact (Subring.closure_le (t := GlobalTheory.AdelicU.intLoc F E v)).2 (fun z hz => AddSubgroup.subset_closure hz) hy
  · intro hy
    exact GlobalTheory.AdelicU.intLoc_induction (p := fun y => y ∈ intA (E := E) v)
      (fun a ha x => Subring.subset_closure ⟨a, ha, x, rfl⟩) (zero_mem _) (fun _ _ h h' => add_mem h h')
      (fun _ h => neg_mem h) hy
end GlobalTheory.SUFrame
