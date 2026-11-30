-- Prove2me | solution 1 for GlobalTheory.T.exists_dual_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:38:11.982191+00:00
-- url     : https://prove2.me/submissions/59a5d21d-b86c-46a5-94fb-09cb38255417

import Mathlib
import Definitions.hex_04.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLattices
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Theorems.hex_11.hex_9d.Thm_GlobalTheory_CompanionTheory_LocDual_Lat_dual_lattices_exist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), cycIntCore ((D.loc l).PD K) ∧ ∀ (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDual1 ((D.loc l).PD K) A.ρ A'.ρ P → ∃ (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ), IsDualLat1 ((D.loc l).PD K) LA LA' P ∧ IsDualLat1 ((D.loc l).PD K) LA' LA P.flip := by
  first | exact @GlobalTheory.CompanionTheory.LocDual.Lat.dual_lattices_exist | exact GlobalTheory.CompanionTheory.LocDual.Lat.dual_lattices_exist | (intros; apply GlobalTheory.CompanionTheory.LocDual.Lat.dual_lattices_exist <;> assumption)
end _root_.GlobalTheory.T
