-- Prove2me | solution 1 for GlobalTheory.HodgeTateEigenRank.finrank_span_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:38.409596+00:00
-- url     : https://prove2.me/submissions/639913c8-0b0a-45a8-89a4-2e8074b207b2

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFreeFiniteBijectiveOfSmooth
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFinrankOfCokernel
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HodgeTateEigenRank
variable {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C] [IsFractionRing O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.HodgeTateEigenRank
theorem _root_.solution {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M]
    [Module.Finite O M] (B : M →ₗ[O] V) (hB : Function.Injective B) :
    Module.finrank C (Submodule.span C (Set.range B)) = Module.finrank O M := by
  let b := Module.finBasis O M
  have h1 : LinearIndependent O (B ∘ b) :=
    b.linearIndependent.map' B (LinearMap.ker_eq_bot.2 hB)
  have h2 : LinearIndependent C (B ∘ b) := (LinearIndependent.iff_fractionRing O C).1 h1
  have h3 : Submodule.span C (Set.range B) = Submodule.span C (Set.range (B ∘ b)) := by
    rw [← Submodule.span_span_of_tower O C (Set.range (B ∘ b)), Set.range_comp,
      Submodule.span_image, b.span_eq, Submodule.map_top, LinearMap.coe_range]
  rw [h3, finrank_span_eq_card h2, Fintype.card_fin]
end GlobalTheory.HodgeTateEigenRank
