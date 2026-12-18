-- Prove2me | solution 1 for GlobalTheory.ChainPts.Forget.kills_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:37:49.828486+00:00
-- url     : https://prove2.me/submissions/6260c616-0006-42dd-a638-5a31e080b94f

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Forget
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime]
  {B : Vert.Model O} {Λ : Type} [CommRing Λ]
namespace GlobalTheory.ChainPts.Forget
theorem _root_.solution {g : Γ(B.X, ⊤)} {F G : B.X.Modules} (h : Kills g F) (e : F ≅ G) : Kills g G := by
  unfold Kills at h ⊢
  rw [← cancel_epi e.hom, ← smulHom_comp, h, zero_comp, comp_zero]
end GlobalTheory.ChainPts.Forget
