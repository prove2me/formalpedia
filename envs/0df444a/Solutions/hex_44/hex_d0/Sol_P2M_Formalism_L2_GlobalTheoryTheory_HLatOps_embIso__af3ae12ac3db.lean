-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_embIso__af3ae12ac3db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:29:11.236908+00:00
-- url     : https://prove2.me/submissions/2e78ef87-fafa-4d05-89af-3180baa843f2

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_a8.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_pull_spec1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution (A B : HLat K) (ψ : A.V →ₗ[K] B.V) (U : Submodule K B.V) (hB : FrameOK B)
    (hψ : Function.Injective ψ) (hU : LinearMap.range ψ = U)
    (hn : ∀ v x, normAt A.b A.X v x = normAt B.b B.X v (ψ x))
    (hL : A.L = B.L.comap (ψ.restrictScalars (𝓞 K))) :
    ∃ I : Iso A (sub B U), ∀ x : A.V, U.subtype (I.e x) = ψ x := by
  let e : A.V ≃ₗ[K] U := (LinearEquiv.ofInjective ψ hψ).trans (LinearEquiv.ofEq _ _ hU)
  have he : ∀ a, ((e a : U) : B.V) = ψ a := fun a => rfl
  have hps := pull_spec1 B (sub B U).b U.subtype hB Subtype.val_injective
  refine ⟨⟨e, ?_, fun v x => ?_⟩, fun x => rfl⟩
  · ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hL] at ha
      exact ha
    · intro hy
      obtain ⟨a, ha⟩ := e.surjective y
      refine ⟨a, ?_, ha⟩
      rw [hL]
      show ψ a ∈ B.L
      rw [← he a, ha]
      exact hy
  · rw [hn]
    exact hps.2.2 v (e x)
end Formalism.L2.GlobalTheoryTheory.HLatOps
