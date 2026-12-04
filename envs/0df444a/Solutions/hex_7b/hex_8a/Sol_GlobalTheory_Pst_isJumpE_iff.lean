-- Prove2me | solution 1 for GlobalTheory.Pst.isJumpE_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:35:51.107503+00:00
-- url     : https://prove2.me/submissions/35f819a2-8c3c-4f80-b305-45caf609525e

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_e2.hex_79.Thm_GlobalTheory_Pst_isJumpV_iff
import Theorems.hex_19.hex_85.Thm_GlobalTheory_Pst_finiteDimensional_DdR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
variable {Bw} {r : ↥Gw →* GL (Fin m) (Om l)}
variable {L : FinExt l} {r' : ↥Gw →* GL (Fin m) ↥L.1}
namespace GlobalTheory.Pst
theorem _root_.solution (hd : Bw.IsdRE P L r') (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L.1) (a : ℤ) :
    Bw.IsJumpE P L r' τ' a ↔ Bw.multE P L r' τ' a ≠ 0 :=
  haveI := finiteDimensional_DdR _ _ hd
  isJumpV_iff _ _ τ' a
end GlobalTheory.Pst
