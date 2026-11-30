-- Prove2me | solution 1 for GlobalTheory.TamOne.IdealLoc.incl_smul_mem_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:04:01.194535+00:00
-- url     : https://prove2.me/submissions/a001348d-f8aa-468d-b23c-e6093b6bf576

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
import Theorems.hex_39.hex_71.Thm_GlobalTheory_TamOne_IdealLoc_incl_smul_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IdealLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.TamOne.IdealLoc
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (𝔞 : Ideal (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    {s : 𝓞 E} (hs : s ∈ 𝔞) {w : Fin n → Fv F v ⊗[F] E} (hw : w ∈ latLoc F L v) :
    intLocIncl (E := E) v s • w ∈ latLoc F (𝔞 • L) v := by
  refine latLoc_induction (p := fun w => intLocIncl (E := E) v s • w ∈ latLoc F (𝔞 • L) v)
    (fun a ha x hx => ?_) (by rw [smul_zero]; exact zero_mem _)
    (fun y z hy hz => by rw [smul_add]; exact add_mem hy hz)
    (fun y hy => by rw [smul_neg]; exact neg_mem hy) hw
  rw [incl_smul_tmul]
  exact tmul_mem_latLoc ha (Submodule.smul_mem_smul hs hx)
end GlobalTheory.TamOne.IdealLoc
