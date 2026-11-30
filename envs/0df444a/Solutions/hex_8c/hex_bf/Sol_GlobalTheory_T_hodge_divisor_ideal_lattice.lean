-- Prove2me | solution 1 for GlobalTheory.T.hodge_divisor_ideal_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:48:43.116132+00:00
-- url     : https://prove2.me/submissions/10591540-596f-482b-a269-e4e287f0a503

import Mathlib
import Definitions.hex_5e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLattice
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_66.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLatticeStatement
import Theorems.hex_60.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_GraphRestrict_main
import Theorems.hex_8b.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Num_HaLattice_main
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Num_HaSteps_main
import Theorems.hex_67.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodBaseChange_main
import Theorems.hex_45.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_main
import Theorems.hex_7f.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerFree_main
import Theorems.hex_b8.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_StepIdeal_main
import Theorems.hex_ea.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_main
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main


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
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → p.Prime → IsNoetherianRing R → IsFractionRing R Ω → IsIntegrallyClosedIn R Ω → ∀ φ : Equiv.Perm Sg, D.TestFacts R p w χ φ → D.Good₁ R p χ → D.Good₂ R p χ → (∀ τ i, D.dId R p (χ τ) i = D.xId (χ τ) i) ∧ (∀ τ (i : Fin n), (D.stepGraph τ (χ τ) i).map (AddMonoidHom.snd _ _) = D.kk τ i) ∧ ∀ τ i, (D.stepGraph (φ τ) (χ (φ τ)) i).comap (AddMonoidHom.inl _ _) = powSpan R p (D.xId (χ τ) i) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.HaSteps.main | exact GlobalTheory.CompanionTheory.Ar.Num.HaSteps.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.HaSteps.main <;> assumption)
end _root_.GlobalTheory.T
