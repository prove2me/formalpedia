-- Prove2me | solution 1 for GlobalTheory.InertFrameLoc.self_mem_spanT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:22:20.562231+00:00
-- url     : https://prove2.me/submissions/f33a3839-76e3-46a3-a1cc-ce865e8c9381

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_e4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanRhoTEqTop
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.InertFrameLoc
open Formalism.UG (IsInertAt)
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
variable {hw : IsInertAt D.host.F D.host.E v w} {h : w.under (𝓞 D.host.F) = v} {S T : HSp D}
  {k : w.adicCompletion D.host.E} {aS : GL (Fin S.rank) (w.adicCompletion D.host.E)}
  {aT : GL (Fin T.rank) (w.adicCompletion D.host.E)}
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} {X : Type} (u : X → WO S T) (f : WO S T → ℂ)
variable {ψ u f}
namespace GlobalTheory.InertFrameLoc
theorem _root_.solution [Zero X] (hu : u 0 = 0) : f ∈ spanT ψ u f :=
  Submodule.subset_span ⟨0, by
    show heisO ψ S T (u 0) f = f
    rw [hu, GlobalTheory.SplitScalar.heisO_zero]⟩
end GlobalTheory.InertFrameLoc
