-- Prove2me | solution 1 for GlobalTheory.ResRecip.vanish_NS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:33:37.570169+00:00
-- url     : https://prove2.me/submissions/bca8e04c-5c10-4b7c-97f5-fe1509d0f1f6

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_16.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TamePairingStatement
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvCupPairingOfInvCupCharactersStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocycleStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernelStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActsTriviallyResidualOfComplexConjugateStatement
import Definitions.hex_da.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCupPairingReducedCocyclesStatement
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalf
import Theorems.hex_9a.hex_c6.Thm_GlobalTheory_ResRecip_red_T_of_resTriv
import Theorems.hex_f7.hex_06.Thm_GlobalTheory_ResRecip_red_dual_of_resTriv
import Theorems.hex_4c.hex_85.Thm_GlobalTheory_ResRecip_resTriv_of_inertia
import Theorems.hex_ac.hex_3f.Thm_GlobalTheory_ResRecip_mem_unrAt
import Theorems.hex_45.hex_6e.Thm_GlobalTheory_T_cocycle_unramified_outside_vanish_on_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.Published.PoitouTate GlobalTheory.ResSel GlobalTheory.PrimeToInertia GlobalTheory.TwistDet GlobalTheory.AntiRamConj
open GlobalTheory GlobalTheory.ResRecip
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {i : X.Tw} {s : X.Sig i}
  {K : Type} [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
  {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)}
namespace GlobalTheory.ResRecip
theorem _root_.solution {bkP : BKPh X} (h : GalHyp bkP i s) (hK : IsRes i K) (hρ : ρ = Tgl i s ∨ IsDual i s ρ)
    {Q : Finset (PlE D.host)} {x : Z1 (red i K ρ)} (hx : cl x ∈ selOn bkP i ρ (1 : GE N →* Kˣ) K Q)
    {S : Set (PlE D.host)} (hS : ∀ v ∉ S, v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i ∧ v ∉ Q) :
    ∀ n ∈ NS N.Om S, x.1 n = 0 ∧ ∀ m, red i K ρ n m = m := by
  refine GlobalTheory.T.cocycle_unramified_outside_vanish_on_kernel D.host.E N.Om K _ _ (contAction_red hK hρ) N.plOm S (fun v hv B hB σ hσ m => ?_) x
    fun v hv => mem_unrAt hx (hS v hv).1 (hS v hv).2.1 (hS v hv).2.2
  have := resTriv_of_inertia h (hS v hv).1 (hS v hv).2.1 hB hσ
  rcases hρ with rfl | hρ
  · exact red_T_of_resTriv hK this m
  · exact red_dual_of_resTriv hK hρ this m
end GlobalTheory.ResRecip
