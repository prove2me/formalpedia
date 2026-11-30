-- Prove2me | solution 1 for GlobalTheory.T.lattice_image_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:52:20.439055+00:00
-- url     : https://prove2.me/submissions/77021f8d-535e-4bc4-bd96-011d8c316d51

import Mathlib
import Definitions.hex_92.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeImageBaseChange
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_f8.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeImageBaseChangeStatement
import Theorems.hex_ae.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeImageBaseChange_imH_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → (∀ τ, mulLat w (stdLat R _) ≤ D.af R p (χ τ)) → ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ τ, (D.bc RC).imH RC p τ (fun a => algebraMap Ω C (χ τ a)) = spanOver RC (bcMap Ω C _ '' D.imH R p τ (χ τ)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.LatticeImageBaseChange.imH_bc | exact GlobalTheory.CompanionTheory.Ar.Num.LatticeImageBaseChange.imH_bc | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.LatticeImageBaseChange.imH_bc <;> assumption)
end _root_.GlobalTheory.T
